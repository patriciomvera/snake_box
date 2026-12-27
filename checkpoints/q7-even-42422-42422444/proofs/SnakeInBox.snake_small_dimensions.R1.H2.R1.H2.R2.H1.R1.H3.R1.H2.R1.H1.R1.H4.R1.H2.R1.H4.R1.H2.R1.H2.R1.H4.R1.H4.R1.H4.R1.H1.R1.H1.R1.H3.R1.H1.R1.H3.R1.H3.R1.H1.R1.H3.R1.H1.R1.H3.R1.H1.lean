import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645113813434392) (lf 57349) (lf 57349)) (node (lf 87046201075363972785569808) (lf 125358016593996) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 46734143692867) (lf 882806691161735176) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504023779) (lf 7674728331454972461094) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205138888510980100) (lf 15301640203) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515685) (lf 1103503963624030216) (lf 1515685) (lf 1515685)) (node (lf 1712329) (lf 936849886958714892) (lf 1712329) (lf 1712329)) (lf 62129856929895)) (node (node (lf 3288604689) (lf 98966515908636) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 1103489671985922086) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412361) (lf 909809593067192342) (lf 53331750412361) (lf 53331750412361)) (lf 16577781943)) (node (node (lf 12282175639) (lf 1026919679543509044) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 675614712641273864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005383) (lf 936857579513495578) (lf 14967005383) (lf 14967005383)) (lf 3326241))) (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 126458065109076) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 7453376393276635529224) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 7453376415266868084784) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 1138814) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 134700106776596) (lf 1417261) (lf 1417261)) (node (lf 981896882577490058) (lf 936830091722440724) (lf 981896882577490058) (lf 981896882577490058)) (lf 1080995317645164718)) (node (node (lf 3422740499) (lf 1008892085552283676) (lf 3422740499) (lf 3422740499)) (node (lf 12953460881) (lf 134703329247300) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573321) (lf 7674584207470803320854) (lf 123709085573321) (lf 123709085573321)) (lf 3162371)) (node (node (lf 12416393353) (lf 123157516910646) (lf 12416393353) (lf 12416393353)) (node (lf 1556658) (lf 882780298318921736) (lf 1556658) (lf 1556658)) (node (lf 50033349713947) (lf 101166881308704) (lf 50033349713947) (lf 50033349713947)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 125359358771296) (lf 15369347237) (lf 15369347237)) (node (lf 12027628456416746422278) (lf 828743704692031500) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911047) (lf 1071971072872398928) (lf 16040911047) (lf 16040911047))) (node (node (lf 139275) (lf 8412580072309605793816) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 1103489670912180246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 7231871355800711905300) (lf 130305886871693) (lf 130305886871693)) (lf 132507057660081)) (node (node (lf 46732801122309) (lf 123156845821996) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 1103503967784779846) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 891813891356016662) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 1286284) (lf 1008911876761583680) (lf 1286284) (lf 1286284)) (node (lf 106115691372703) (lf 1071931485487104008) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451407) (lf 1071964470836232224) (lf 69825364451407) (lf 69825364451407)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 981901273039798283) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 16107159664) (lf 15503515811) (lf 15503515811)) (node (lf 43985364615176) (lf 738667307118886924) (lf 43985364615176) (lf 43985364615176)) (lf 131956832239816)) (node (node (lf 1695883) (lf 119856968712216) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 134704133701664) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 7305793440084505690132) (lf 7449731147) (lf 7449731147)) (lf 2007219)) (node (node (lf 117110136348821) (lf 8265096207105371308084) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 7674476113383164837896) (lf 1499191) (lf 1499191)) (node (lf 5704925204) (lf 108856349032474) (lf 5704925204) (lf 5704925204)) (lf 3293461)) (node (node (lf 14966841503) (lf 119860189937736) (lf 14966841503) (lf 14966841503)) (node (lf 140750441922736) (lf 7674593206973476683784) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510329888) (lf 8191237164420267802660) (lf 6510329888) (lf 6510329888)) (lf 3162467)))) (node (node (node (node (lf 548869) (lf 954846692946640920) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 13691240524) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 999900281473581064) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 7305703380186586021930) (lf 15504007331) (lf 15504007331))) (node (node (lf 7379382255801213173892) (lf 15435874315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450121) (lf 134699569905676) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 8781587004781436207116) (lf 1663051) (lf 1663051)) (lf 62129856897071)) (node (node (lf 11879456909) (lf 864776897476165660) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1103512761730449446) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 101165136347158) (lf 62127843418185) (lf 62127843418185)) (lf 2007277)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 6493929528659879837704) (lf 12416639157) (lf 12416639157)) (node (lf 1843413) (lf 792723697592205344) (lf 1843413) (lf 1843413)) (lf 3260709))) (node (node (node (lf 1597575) (lf 1008900883591462956) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 131955623329876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 7674755336560062316552) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365607) (lf 936853188446388286) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293082253) (lf 702645111867277336) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 134702523645972) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 101165002129428) (lf 44535388921869) (lf 44535388921869)) (lf 1974385)) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 134705074077790) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085556881) (lf 7305658333195195957270) (lf 123709085556881) (lf 123709085556881)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 12214681654) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 999873890375385096) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 104465953177632) (lf 50033282596890) (lf 50033282596890)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 131956428636256) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 7453151215494289850380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 8781587032269226901566) (lf 15503777959) (lf 15503777959))) (node (node (lf 385031) (lf 7527172385566955733016) (lf 385031) (lf 385031)) (node (lf 1062946280693858444) (lf 1103512760656707606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 7453250299084138692628) (lf 130305886822541) (lf 130305886822541)) (lf 141303419117745)) (node (node (lf 83418980840616371656237060) (lf 131952938975276) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 1103512764146368586) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 7674728322658879438870) (lf 6107586579) (lf 6107586579)) (lf 3293453)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 7010501413119470108680) (lf 1581121) (lf 1581121)) (node (lf 12913288357932668928030) (lf 936859778536783904) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342667))) (node (node (node (lf 188423) (lf 116556688949259) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 134699301421064) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 882782497342226444) (lf 110514274869385) (lf 110514274869385)) (lf 60480320978986)) (node (node (lf 1433759) (lf 8855446045267516456984) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1103478676735262756) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 7674737328758622568468) (lf 14027448523) (lf 14027448523)) (lf 1859763)) (node (node (lf 7822230220957885309074) (lf 8855392017465150701620) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 531458844581576726) (lf 666607513386516488) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14295916693) (lf 130849265942554) (lf 14295916693) (lf 14295916693)) (lf 3277079)) (node (node (lf 53328528793629) (lf 125357748158536) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 7231889363602151653384) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 8191291207615796346916) (lf 17248821471) (lf 17248821471)) (lf 3162487)))) (node (node (node (node (lf 286739) (lf 1080947482513244184) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 8412724220483030745172) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 7674701293364533772296) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778798116) (lf 7453376411968333201450) (lf 6778798116) (lf 6778798116))) (node (node (lf 614411) (lf 868363) (lf 614411) (lf 614411)) (node (lf 25841543503907) (lf 134702523580428) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291179273090748661770) (lf 6493929535256949604372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826438324303)) (node (node (lf 14027202705) (lf 112160655638556) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 134702523875376) (lf 16174686383) (lf 16174686383)) (node (lf 62127843385361) (lf 909809593067241494) (lf 62127843385361) (lf 62127843385361)) (lf 69826908110942)) (node (node (lf 18143619751945) (lf 112162400469046) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 7674521149379438624776) (lf 12416639129) (lf 12416639129)) (node (lf 1843353) (lf 936838887815544864) (lf 1843353) (lf 1843353)) (lf 3227943))) (node (node (node (lf 1335443) (lf 954862086109429812) (lf 1335443) (lf 1335443)) (node (lf 10773348927599370608644) (lf 8855464095949909688410) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7822338331541218279556) (lf 8781650052977196253192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 531485236082262086) (lf 999906881764573252) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 112710479093893) (lf 94568200896536) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299260428) (lf 1103496267847827476) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099788) (lf 999880487445200916) (lf 43985633099788) (lf 43985633099788)) (lf 62129789599792)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 1103496270666399806) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353681) (lf 828759098526138390) (lf 132506252353681) (lf 132506252353681)) (lf 3326211)) (node (node (lf 18143888236557) (lf 109964048269376) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 792708304429383688) (lf 69823216672815) (lf 69823216672815)) (node (lf 14899962058) (lf 114361557975072) (lf 14899962058) (lf 14899962058)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 13422362631) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 131956697071716) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 828744804203675660) (lf 15503843527) (lf 15503843527)) (lf 15504023753)) (node (node (lf 81605370723245044590002182) (lf 109961363914776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 134701180551200) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027648652) (lf 7453277320681902964756) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 974899)) (node (node (lf 117108525670547) (lf 8412580087702768582708) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 630578716367486984) (lf 3557064724) (lf 3557064724)) (node (lf 14295916691) (lf 8191246163922941165590) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 2080595991) (lf 105561572851776) (lf 2080595991) (lf 2080595991)) (node (lf 4362469408) (lf 8191093033839028895752) (lf 4362469408) (lf 4362469408)) (node (lf 15101321423) (lf 828753601907441700) (lf 15101321423) (lf 15101321423)) (lf 3260753))) (node (node (node (lf 1237127) (lf 14630469643) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 1103475376321282056) (lf 11879637129) (lf 11879637129)) (node (lf 13490512009) (lf 999876089398689804) (lf 13490512009) (lf 13490512009)) (lf 16175177957)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1103490771363348516) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 8191291198819703324692) (lf 13893198023) (lf 13893198023)) (lf 2007253)) (node (node (lf 1237015) (lf 981883681927544884) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 6493920521460625080328) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 1071947978161569818) (lf 1728711) (lf 1728711)) (lf 3195163)) (node (node (lf 53328528777241) (lf 13422805064) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 828759097586614280) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 855785095410728998) (lf 1859683) (lf 1859683)) (lf 83571943604235)))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 8855464092651374805076) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 7453367386077380771848) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789637) (lf 936849889374634032) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 16107233392) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 1103496267310956556) (lf 11745468587) (lf 11745468587)) (node (lf 120410416439491) (lf 7674521155976508391444) (lf 120410416439491) (lf 120410416439491)) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 1103496269726875696) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 6493992586751244533782) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17248952545)) (node (node (lf 10268893321) (lf 119858981978166) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 738665108095582216) (lf 12953526425) (lf 12953526425)) (node (lf 15101141145) (lf 882796790993436704) (lf 15101141145) (lf 15101141145)) (lf 3162411))) (node (node (node (lf 1089541) (lf 1080962874132037643) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 131956025983066) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 6051198665889813790732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911075) (lf 999907981276201030) (lf 16040911075) (lf 16040911075))) (node (node (lf 7526974222789667537028) (lf 7527091320773662916632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 1103472078725873686) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 7453223277486374420500) (lf 130306155323595) (lf 130306155323595)) (lf 16175194321)) (node (node (lf 46731190542357) (lf 112161729380396) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 1103503967650562116) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 7674638250666331865110) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227913)) (node (node (lf 15944663597068) (lf 8412697187890150195264) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575607) (lf 891787497707929608) (lf 12953575607) (lf 12953575607)) (node (lf 53332690034767) (lf 891820483057057824) (lf 53332690034767) (lf 53332690034767)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1026932874287022156) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 131956831289446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 101164465209356) (lf 40136939708425) (lf 40136939708425)) (lf 1892553)) (node (node (lf 1433745) (lf 112160387203096) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 16443179040) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 936849887495585812) (lf 6376005711) (lf 6376005711)) (lf 64877763379250)) (node (node (lf 117108525703317) (lf 109963242962996) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296319140) (lf 828739306377019400) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569923) (lf 90162369658906) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 6375596055) (lf 8265096218100487585864) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 828753600028393480) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708908190) (lf 891813892295540772) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244383))) (node (node (node (lf 40133852209157) (lf 15033171975) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589989) (lf 1103489669972656136) (lf 12416589989) (lf 12416589989)) (node (lf 114912455598217) (lf 7453232280287582666764) (lf 114912455598217) (lf 114912455598217)) (lf 15906676909)) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 1103512761596231716) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 792716001010728982) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 10256632915856673923078) (lf 123157382692916) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 7453151213295266594824) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826967) (lf 108863999754266) (lf 1826967) (lf 1826967)) (lf 3178785)) (node (node (lf 87045020344130017658339344) (lf 8412724216084984234060) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 7674638242969750470664) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 936849888703545382) (lf 7181492323) (lf 7181492323)) (lf 116557292929035))))) (node (node (node (node (node (lf 90117) (lf 774702707851493400) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 126457528238156) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 891813890416492552) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 7674737338654227218470) (lf 15369789635) (lf 15369789635))) (node (node (lf 9740205143287027277830) (lf 15301959780) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351817) (lf 1103512759717183496) (lf 1351817) (lf 1351817)) (node (lf 14027399305) (lf 7305793435686459179020) (lf 14027399305) (lf 14027399305)) (lf 69826572574827)) (node (node (lf 5436088337) (lf 100066027552796) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 1103490771497566246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434569) (lf 936831191234068502) (lf 62127843434569) (lf 62127843434569)) (lf 2023607)) (node (node (lf 12282159251) (lf 126455917625396) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 675614713043927048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161600663) (lf 936859778536783898) (lf 14161600663) (lf 14161600663)) (lf 3178789))) (node (node (node (lf 1138823) (lf 10470121500) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 1035944470984310868) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342661) (lf 7674737322161552801800) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 7674737344151785357360) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 6715317487938654404632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1103472078591655956) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982089117834) (lf 738671705165398036) (lf 981897982089117834) (lf 981897982089117834)) (lf 131957436039342)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (node (lf 16174817457) (lf 134703463465030) (lf 16174817457) (lf 16174817457)) (node (lf 123709085556937) (lf 6494001593950499291158) (lf 123709085556937) (lf 123709085556937)) (lf 3187075)) (node (node (lf 828746454143238280) (lf 125356540198966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1556650) (lf 891787497707880456) (lf 1556650) (lf 1556650)) (node (lf 51683154083914) (lf 882802288551657504) (lf 51683154083914) (lf 51683154083914)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 1026943868799320160) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 7010429357724455305228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7305793463174249873470) (lf 16040911015) (lf 16040911015))) (node (node (lf 385041) (lf 864774698452910104) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 1103490770423824406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323589) (lf 7305658332095684329492) (lf 130306155323589) (lf 130306155323589)) (lf 17248952529)) (node (node (lf 83417800140907063963435012) (lf 125355869110316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 1103512763877933126) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 936849887629803542) (lf 5704933443) (lf 5704933443)) (lf 3195149)) (node (node (lf 10537304204) (lf 123158187999296) (lf 10537304204) (lf 10537304204)) (node (lf 12819292335) (lf 6125057697579801018376) (lf 12819292335) (lf 12819292335)) (node (lf 69825364451359) (lf 909835981346619424) (lf 69825364451359) (lf 69825364451359)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 1026937272333533268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 1103458883646619656) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 747674506507845644) (lf 114912455614661) (lf 114912455614661)) (lf 61030076801099)) (node (node (lf 1302663) (lf 8412724187497681911832) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 134705073340448) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 7674728321559367811092) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 117110136283269) (lf 8412670159695316156468) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 8190984947447971807240) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734747664404) (lf 111055640723482) (lf 46734747664404) (lf 46734747664404)) (lf 3162391)) (node (node (lf 122058542669974) (lf 1008916274808094792) (lf 122058542669974) (lf 122058542669974)) (node (lf 140750441873584) (lf 8191102041038283653128) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332622835744) (lf 7453376408669798318116) (lf 53332622835744) (lf 53332622835744)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 981868290710913048) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 8412697198885266473044) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1071957875511640072) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 8191147095726255112234) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 106507) (lf 15436177510) (lf 106507) (lf 106507)) (node (lf 1515657) (lf 1103472078054785036) (lf 1515657) (lf 1515657)) (node (lf 58829174317131) (lf 675621310113693716) (lf 58829174317131) (lf 58829174317131)) (lf 69826572574767)) (node (node (lf 14026940557) (lf 105563585773596) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 1103490771766001706) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 855766396733489174) (lf 62128917192781) (lf 62128917192781)) (lf 17181868268)) (node (node (lf 18143619768341) (lf 12080627764) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107974297) (lf 828744803935240200) (lf 101717107974297) (lf 101717107974297)) (node (lf 1745097) (lf 101166075904032) (lf 1745097) (lf 1745097)) (lf 3309861))) (node (node (node (lf 1204363) (lf 1026915282100977708) (lf 1204363) (lf 1204363)) (node (lf 10773348927599370608674) (lf 14228111444) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840311429) (lf 8191264170624869285896) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 891820490707484740) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309604) (lf 1103486372243030036) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 882786895388737556) (lf 42336231399437) (lf 42336231399437)) (lf 62129856716849)) (node (node (lf 12013723795) (lf 10469851164) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 134706147819630) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 7674593214670058078230) (lf 132505178579089) (lf 132505178579089)) (lf 3260675)) (node (node (lf 10404368998033136959498) (lf 131953610063926) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211759) (lf 1071931485487054856) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 107764488110112) (lf 122610245066955) (lf 122610245066955)) (lf 3326257))) (node (node (node (lf 4630683653) (lf 918844284206678088) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 15033417824) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794375) (lf 7674512144379207122956) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 8191246189211708604484) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 8043681219631762702360) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 134703328296986) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 828759098391920660) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9445818464107209818288)) (node (node (lf 86321931657363) (lf 11543756844) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557179428) (lf 1103512765488545886) (lf 3557179428) (lf 3557179428)) (node (lf 1745107) (lf 8191237156723686408214) (lf 1745107) (lf 1745107)) (lf 3326221)) (node (node (lf 2214846487) (lf 1026926276613275712) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 7231862342004387381256) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 999913472794427424) (lf 15101321435) (lf 15101321435)) (lf 3178833))) (node (node (node (lf 319495) (lf 119853881704459) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 134699301470216) (lf 11208532105) (lf 11208532105)) (node (lf 14027399367) (lf 891789696731185164) (lf 14027399367) (lf 14027399367)) (lf 60480320782378)) (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 134702523777060) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 8191246162823429537812) (lf 14027448519) (lf 14027448519)) (lf 1728691)) (node (node (lf 7822230218758660702340) (lf 116560312827956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 531454995955236886) (lf 666607513789169672) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14295802005) (lf 792724797103849498) (lf 14295802005) (lf 14295802005)) (lf 3293463)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 7305676339897124077576) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 828755801064947750) (lf 141302345490641) (lf 141302345490641)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 10201653272) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1008922871877861460) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 8191210127429340741640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531914428452) (lf 8191291210914331230250) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1155211) (lf 1138794) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 1103486371706159116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 828744804740546580) (lf 113813212455107) (lf 113813212455107)) (lf 69826438324271)) (node (node (lf 936845489248239752) (lf 8043735265026314502172) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132504104607919) (lf 1103486374122078256) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192721) (lf 936831191234117654) (lf 62128917192721) (lf 62128917192721)) (lf 69826908110910)) (node (node (lf 17593863929864) (lf 8412670160794827784246) (lf 17593863929864) (lf 17593863929864)) (node (lf 12953526453) (lf 8191029983444245594120) (lf 12953526453) (lf 12953526453)) (node (lf 1646745) (lf 792724797103849504) (lf 1646745) (lf 1646745)) (lf 3260711))) (node (node (node (lf 1597587) (lf 981883680853491723) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 125358956118106) (lf 11611185315) (lf 11611185315)) (node (lf 8412634141899923931268) (lf 5534689831825006821388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 531485236082262054) (lf 1071964475802632260) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 112711552835717) (lf 8043591147639215128600) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1103503964429336596) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336164282380) (lf 6125057704176870785044) (lf 42336164282380) (lf 42336164282380)) (lf 7583957040)) (node (node (lf 29139004465171) (lf 100067101294636) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405347) (lf 1103490773510832196) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609906966728) (lf 7231916392896497319958) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3350935)) (node (node (lf 15944730714125) (lf 112163071557696) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672799) (lf 101164196823048) (lf 69823216672799) (lf 69823216672799)) (node (lf 14698561738) (lf 122058139484192) (lf 14698561738) (lf 14698561738)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 1080989263351119972) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 7231799293808627335180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892581)) (node (node (lf 1187979) (lf 900803496814116888) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 134701314785312) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 7674638249566820237332) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 117110136283283) (lf 864790091615698996) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 630578716770140168) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794259) (lf 7674755344256643710998) (lf 1794259) (lf 1794259)) (lf 3260687)) (node (node (lf 4228112411) (lf 131954281152576) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 8781388844198808289288) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 7305658340891777351716) (lf 15101321375) (lf 15101321375)) (lf 3293521))) (node (node (node (lf 1368199) (lf 119855223881739) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 1103478674856214536) (lf 1450151) (lf 1450151)) (node (lf 13490512009) (lf 7305649320498383061004) (lf 13490512009) (lf 13490512009)) (lf 16175177933)) (node (node (lf 1140957193) (lf 10201415704) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1103492970386636836) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 8781587009179482718228) (lf 14966972619) (lf 14966972619)) (lf 2007221)) (node (node (lf 30238650343447) (lf 119858847760436) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 828743704423596040) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 891809487940616218) (lf 1728663) (lf 1728663)) (lf 3244315)) (node (node (lf 53328528777233) (lf 8265096220299510841420) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 7010555456314998652936) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 882806693175001126) (lf 6913040483) (lf 6913040483)) (lf 105562176487435)))) (node (node (node (node (lf 1138821) (lf 954848888546885643) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 7674728314962298044424) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 1071957878195994672) (lf 15369789605) (lf 15369789605))) (node (node (lf 42334217707533) (lf 16107266160) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234467) (lf 1103503963892465676) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 8191029990041315360788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 110621361578709332299202606)) (node (node (lf 3422724115) (lf 119857237147676) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766673) (lf 1103503966308384816) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 828752501456273430) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952513)) (node (node (lf 12416393367) (lf 8412724203990356328502) (lf 12416393367) (lf 12416393367)) (node (lf 864792845495992472) (lf 747672307484540936) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159531028632) (lf 891803990382395424) (lf 123159531028632) (lf 123159531028632)) (lf 3195179))) (node (node (node (lf 872488965) (lf 12080701492) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 14630764634) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 6124985642184786214924) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 1071965575314260038) (lf 15504007367) (lf 15504007367))) (node (node (lf 7527046280383705464964) (lf 8264961083723387158552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1103473178237517846) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7674584206371291693076) (lf 114912724082829) (lf 114912724082829)) (lf 16175194289)) (node (node (lf 46732801155093) (lf 116559775957036) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 1103512763743715396) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 8781442895090918227990) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260681)) (node (node (lf 17594132365324) (lf 981890278997311552) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953575599) (lf 909801896485847048) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701915) (lf 909834881834975264) (lf 69825498701915) (lf 69825498701915)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1080976069815566412) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 15436071014) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 882782497342177292) (lf 44535120453641) (lf 44535120453641)) (lf 1974501)) (node (node (lf 1695889) (lf 8043735262827291246616) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 134703328296992) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 999900282278887444) (lf 7449747535) (lf 7449747535)) (lf 2023669)) (node (node (lf 117108257235077) (lf 7822338320538517733428) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319124) (lf 7231754255613330292744) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569875) (lf 91262015504410) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 6375858207) (lf 8412670170690432434248) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 7010510420318724866056) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 936849888569327652) (lf 1843297) (lf 1843297)) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 15033491552) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879620745) (lf 1103490769484300296) (lf 11879620745) (lf 11879620745)) (node (lf 1646789) (lf 882806691430170636) (lf 1646789) (lf 1646789)) (lf 15906480301)) (node (node (lf 2214731785) (lf 8043591149838238384156) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 1103478676869480486) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 101165136298006) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 10256632915856606773254) (lf 8486529193584326639668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 7674512142180183867400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 111063023042586) (lf 2023623) (lf 2023623)) (lf 3211553)) (node (node (lf 87046200935750735069642768) (lf 1008918473831350348) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 8191147077034557440008) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 999900283486847014) (lf 7181459523) (lf 7181459523)) (lf 123154362793995))))) (node (node (node (node (node (lf 155653) (lf 810731504870522904) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 13691076684) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 909828288926007304) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 8781587019075087368230) (lf 15369789603) (lf 15369789603))) (node (node (lf 10268778629) (lf 1080990363466727526) (lf 10268778629) (lf 10268778629)) (node (lf 12416589961) (lf 1103463281961631756) (lf 12416589961) (lf 12416589961)) (node (lf 14027399305) (lf 8191237151226128269324) (lf 14027399305) (lf 14027399305)) (lf 62129856929839)) (node (node (lf 5436219409) (lf 8412580074508629049372) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1103496269055787046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 1071939182068449302) (lf 62128917192783) (lf 62128917192783)) (lf 2105589)) (node (node (lf 12282224791) (lf 12080463924) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 6051207670890045292552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966907031) (lf 1071971067906097178) (lf 14966907031) (lf 14966907031)) (lf 3195173))) (node (node (node (lf 1204359) (lf 918828891043889196) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 14227947604) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 8191246156226359771144) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 882809992917844030) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 8412417942723020161048) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 1103473178103300116) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 747678904554356756) (lf 1679437) (lf 1679437)) (lf 1080995317645164718)) (node (node (lf 10134659219) (lf 1008892086894460956) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 134703731900490) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 828753600967917590) (lf 132505178579145) (lf 132505178579145)) (lf 3195139)) (node (node (lf 50029859676187) (lf 126456051843126) (lf 50029859676187) (lf 50029859676187)) (node (lf 1458346) (lf 909801896485797896) (lf 1458346) (lf 1458346)) (node (lf 51683154083866) (lf 891809487940616224) (lf 51683154083866) (lf 51683154083866)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 12214255627) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 126458870415456) (lf 15369412773) (lf 15369412773)) (node (lf 12027736542807803314182) (lf 7231790286609372577804) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 7674728344649111994430) (lf 16577781959) (lf 16577781959))) (node (node (lf 647185) (lf 105563317338136) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 1103496267982045206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 7674593213570546450452) (lf 114912724033677) (lf 114912724033677)) (lf 17248952497)) (node (node (lf 83418980732527781374738436) (lf 126455380754476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 1103496271471706186) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 1071957876451164182) (lf 5704933395) (lf 5704933395)) (lf 3244301)) (node (node (lf 10537304204) (lf 1008911878103760960) (lf 10537304204) (lf 10537304204)) (node (lf 12819292319) (lf 6493992579054663139336) (lf 12819292319) (lf 12819292319)) (node (lf 12913153249393756454942) (lf 936857579513495584) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162443))) (node (node (node (lf 1105927) (lf 116555346771979) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 1103463281693196296) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 792710503452639244) (lf 13490512069) (lf 13490512069)) (lf 61030076604459)) (node (node (lf 1433735) (lf 8486511163792654336024) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 134706147213344) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 8191237155624174780436) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 6641530511650192507012) (lf 8486457135990288580660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 279253416822489110) (lf 8781280757807751200776) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 5704810516) (lf 114354578259994) (lf 5704810516) (lf 5704810516)) (lf 3211543)) (node (node (lf 18144022470681) (lf 123158724870216) (lf 18144022470681) (lf 18144022470681)) (node (lf 1597507) (lf 8781397851398063046664) (lf 1597507) (lf 1597507)) (node (lf 6510215200) (lf 7674737337554715590692) (lf 6510215200) (lf 6510215200)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 1008889888475185176) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 981901274113589332) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 7231979435594699227144) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 891813892698193962) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 868359) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 1103473177566429196) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 6051207677487115059220) (lf 58829979623499) (lf 58829979623499)) (lf 69826438324327)) (node (node (lf 11879456905) (lf 864776898818342940) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 1103496269324222506) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 882787994900365334) (lf 62128917192777) (lf 62128917192777)) (lf 69826975227999)) (node (node (lf 13745439023113) (lf 105565330604086) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 7231799291609604079624) (lf 12953526455) (lf 12953526455)) (node (lf 1745049) (lf 882795691481792544) (lf 1745049) (lf 1745049)) (lf 3162407))) (node (node (node (lf 1335435) (lf 11543830572) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 123159932829786) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 8191291192222633558024) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 909834889216999492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 702645113209454616) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309580) (lf 1103489670777962516) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388872717) (lf 891794094777696276) (lf 44535388872717) (lf 44535388872717)) (lf 7584202832)) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1103489673596534846) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 8781397859094644441110) (lf 132506252353737) (lf 132506252353737)) (lf 3293443)) (node (node (lf 1286173) (lf 12214845494) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 738665108095631368) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489244874) (lf 108863999754272) (lf 122060489244874) (lf 122060489244874)) (lf 3162431))) (node (node (node (lf 4630814725) (lf 918844284475113544) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 126459138850916) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486173379) (lf 8191020978444014092300) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 8191291225207982391364) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 8265042148516679974936) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 134703462531098) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697804) (lf 7231916391796985692180) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 974947)) (node (node (lf 117108257235091) (lf 819754095341912116) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557179412) (lf 5460866824533992112136) (lf 3557179412) (lf 3557179412)) (node (lf 14698586323) (lf 8781532967083465801750) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 4228128799) (lf 126456722931776) (lf 4228128799) (lf 4228128799)) (node (lf 4362584112) (lf 7305649318299359805448) (lf 4362584112) (lf 4362584112)) (node (lf 123710025195727) (lf 1071971067906097184) (lf 123710025195727) (lf 123710025195727)) (lf 3211601))) (node (node (node (lf 581639) (lf 14630469639) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 1103472077786349576) (lf 1368229) (lf 1368229)) (node (lf 14027399367) (lf 909804095509102604) (lf 14027399367) (lf 14027399367)) (lf 58830449360938)) (node (node (lf 1695919) (lf 1008889887871205400) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1103486373316771876) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 8781541973183208931348) (lf 14966989007) (lf 14966989007)) (lf 1108019663920054450)) (node (node (lf 7822230220957683957892) (lf 954862085505450036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 531458844581478422) (lf 6051198663690790535176) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 1098995421161226388) (lf 101166210138138) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326231)) (node (node (lf 53330676293663) (lf 13422641224) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 7674611221371986198536) (lf 13356277955) (lf 13356277955)) (node (lf 17248821457) (lf 828759099599880230) (lf 17248821457) (lf 17248821457)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 83571944439832) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 123159530176596) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8781505937789120135176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778552356) (lf 882806693846089776) (lf 6778552356) (lf 6778552356))) (node (node (lf 1400971) (lf 8456585227) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 1103489670241091596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 7231799298206673846292) (lf 120410416455883) (lf 120410416455883)) (lf 69826438291535)) (node (node (lf 1204243) (lf 8412670146501176623132) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 1103489672657010736) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 999881586956828694) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826907979838)) (node (node (lf 101715094462613) (lf 954863183674900534) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 8781325793804024987656) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101239497) (lf 101166210138144) (lf 15101239497) (lf 15101239497)) (lf 3309863))) (node (node (node (lf 1597603) (lf 1008905279020367883) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 126458467762266) (lf 15369281699) (lf 15369281699)) (node (lf 8412670170696942895236) (lf 666609712409772044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 495452590436827174) (lf 909835988728627270) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1103512760522489876) (lf 97318390292621) (lf 97318390292621)) (node (lf 43985633050636) (lf 6493992585651732906004) (lf 43985633050636) (lf 43985633050636)) (lf 16175194349)) (node (node (lf 46732801122323) (lf 105564659515436) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 1103492972534120516) (lf 3691405331) (lf 3691405331)) (node (lf 8265082710607389065360) (lf 7305703369191469744150) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3178761)) (node (node (lf 18143888187405) (lf 954868681233039424) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 855758700152094728) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244874) (lf 130854232637472) (lf 122060489244874) (lf 122060489244874)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 13422911560) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 15301853284) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 7305586270103599759372) (lf 1646665) (lf 1646665)) (lf 16175128777)) (node (node (lf 1187975) (lf 8265060162915189489688) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 134701583253536) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 855785094202769428) (lf 5436465227) (lf 5436465227)) (lf 811059)) (node (node (lf 86321931657349) (lf 105565196386356) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 6124949611188743929864) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 8191291199919214952470) (lf 1728707) (lf 1728707)) (lf 3293455)) (node (node (lf 6375596059) (lf 12885934144) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744825) (lf 6272640657369000624136) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070927) (lf 7305676355290286866468) (lf 14967070927) (lf 14967070927)) (lf 3342673))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 1515687) (lf 134702523547656) (lf 1515687) (lf 1515687)) (node (lf 14027399365) (lf 828753600296828940) (lf 14027399365) (lf 14027399365)) (lf 16175177901)) (node (node (lf 2214731789) (lf 131951596797976) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1103496268921569316) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 82465519779862) (lf 16040714443) (lf 16040714443)) (lf 2023543)) (node (node (lf 84022336846697872777953286) (lf 8412724202890844700724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 7231790284410349322248) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 1071953475719790618) (lf 1827015) (lf 1827015)) (lf 3277083)) (node (node (lf 53330676293661) (lf 116561923440716) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 7231916385199915925512) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 891813892429758502) (lf 7181475939) (lf 7181475939)) (lf 109960223064075)))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1026937271729553492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 8191237149027105013768) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 7305793455477668479024) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217805837) (lf 1032199) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452195) (lf 1103512759985618956) (lf 11745452195) (lf 11745452195)) (node (lf 927853687049044106) (lf 101165002080276) (lf 927853687049044106) (lf 927853687049044106)) (lf 131957436235982)) (node (node (lf 5570207763) (lf 8412724189696705167388) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607917) (lf 1103512762401538096) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573325) (lf 7231862349700968775702) (lf 123709085573325) (lf 123709085573325)) (lf 17248821441)) (node (node (lf 10268876937) (lf 1008906379203444790) (lf 10268876937) (lf 10268876937)) (node (lf 12819259563) (lf 101164196773896) (lf 12819259563) (lf 12819259563)) (node (lf 1794139) (lf 936839987327189024) (lf 1794139) (lf 1794139)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 12080734260) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 1026943867457142880) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 6272559594774731063308) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007335) (lf 936859785516154954) (lf 15504007335) (lf 15504007335))) (node (node (lf 7527046286980976582794) (lf 100065759117336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 1103478675795738646) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 6494001592850987663380) (lf 130305886871749) (lf 130305886871749)) (lf 16175177937)) (node (node (lf 29139004465157) (lf 119858310889516) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 1103492972668338246) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 855785094336987158) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3293449)) (node (node (lf 10537304204) (lf 119859653066816) (lf 10537304204) (lf 10537304204)) (node (lf 12953575583) (lf 936823494652723208) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701903) (lf 936856480001851424) (lf 69825498701903) (lf 69825498701903)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 13691314252) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 16107044970) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 891789696731136012) (lf 44535120437257) (lf 44535120437257)) (lf 1876169)) (node (node (lf 1302667) (lf 8412670144302153367576) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 134703462531104) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 1071957876316946452) (lf 5302214727) (lf 5302214727)) (lf 2007267)) (node (node (lf 99516339626117) (lf 112162266251316) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 7305541231908302716936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 12348293146) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 12819095703) (lf 954873079279550536) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 7231871349203642138632) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332689952801) (lf 7305793448880598712356) (lf 53332689952801) (lf 53332689952801)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 15033171979) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450149) (lf 1103492968507588616) (lf 1450149) (lf 1450149)) (node (lf 13490495625) (lf 891813890684928012) (lf 13490495625) (lf 13490495625)) (lf 1080994217999302828)) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 134702523793446) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 855766396733440022) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1684415537855905846)) (node (node (lf 100615985504407) (lf 8855464075059188760628) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 8191020976244990836744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 891820483057057818) (lf 1630359) (lf 1630359)) (lf 3244321)) (node (node (lf 87046201075363972919820304) (lf 123158993305676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 8781442887394336833544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459491) (lf 1071957877524906022) (lf 7181459491) (lf 7181459491)) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 918817895927611416) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 131955086458956) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 936849886690279432) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 828759099868315690) (lf 15504007363) (lf 15504007363))) (node (node (lf 13490135177) (lf 15436144742) (lf 13490135177) (lf 13490135177)) (node (lf 1515697) (lf 1103464381473275916) (lf 1515697) (lf 1515697)) (node (lf 1646729) (lf 7453376395475658784780) (lf 1646729) (lf 1646729)) (lf 69826572574823)) (node (node (lf 9731940489) (lf 8486367050803601473564) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 1103503965637296166) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750395977) (lf 747680004065984534) (lf 53331750395977) (lf 53331750395977)) (lf 2105581)) (node (node (lf 6715326495144419672198) (lf 98964503085108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 6124994647185017716744) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568218308758) (lf 747687700647411744) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227941))) (node (node (node (lf 1335431) (lf 954857688062918700) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 116556689129556) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 8781541966586139164680) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 891817192172601406) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 8486204919017992585240) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 1103478675661520916) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 792714901499150356) (lf 44535388921925) (lf 44535388921925)) (lf 131407076245678)) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 134704134553680) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 7231871356900223533078) (lf 132506252353741) (lf 132506252353741)) (lf 3227907)) (node (node (lf 10404098780955983101962) (lf 1035927978309894198) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752142506) (lf 936823494652674056) (lf 12752142506) (lf 12752142506)) (node (lf 51683154018330) (lf 936845484885409824) (lf 51683154018330) (lf 51683154018330)) (lf 3260721))) (node (node (node (lf 4630618117) (lf 918839886160166976) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 15033253984) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106405347334) (lf 7305577262904345001996) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16577781927) (lf 7674737351848366751806) (lf 16577781927) (lf 16577781927))) (node (node (lf 385035) (lf 864774699795087384) (lf 385035) (lf 385035)) (node (lf 1062944631225090188) (lf 1103503964563554326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 8781397857995132813332) (lf 130306155323533) (lf 130306155323533)) (lf 16174948529)) (node (node (lf 83418980840616371454885892) (lf 11543593004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 1103503968053215306) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 7305793441184017317910) (lf 6107586627) (lf 6107586627)) (lf 3260685)) (node (node (lf 1302559) (lf 1026926275271098432) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 828752500516749320) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424664121374) (lf 999907975236206624) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195211))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1103464381204840456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 101164465258508) (lf 13490512069) (lf 13490512069)) (lf 60480320979018)) (node (node (lf 1695879) (lf 1008889886529028120) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1103473179177041956) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 7453376399873705295892) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 7822122132367603810436) (lf 954862084163272756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 531458844581576742) (lf 5534689829625983565832) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14295916741) (lf 122052099178522) (lf 14295916741) (lf 14295916741)) (lf 3227927)) (node (node (lf 35736342749213) (lf 1008916276150272072) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 6494019600652427411464) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 8191246171619522560036) (lf 15101321425) (lf 15101321425)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 1026904286984699928) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 119860995244116) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 7305766411889671651336) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778798148) (lf 936849888971980842) (lf 6778798148) (lf 6778798148))) (node (node (lf 352267) (lf 1106026) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1103478675124649996) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 6124994653782087483412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030076833839)) (node (node (lf 14026940553) (lf 109961632350236) (lf 14026940553) (lf 14026940553)) (node (lf 12953460911) (lf 1103503965905731626) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 891795194289324054) (lf 53331750363153) (lf 53331750363153)) (lf 69826438225983)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 7305586267904576503816) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843401) (lf 891802890870751264) (lf 1843401) (lf 1843401)) (lf 3211559))) (node (node (node (lf 1597579) (lf 11543863340) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 1008926171754922074) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 8781587002582412951560) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427854647335) (lf 936856486981271620) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293049477) (lf 6715389545532692463640) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 1103490770289606676) (lf 24741830492172) (lf 24741830492172)) (node (lf 43985633099844) (lf 936830091722489876) (lf 43985633099844) (lf 43985633099844)) (lf 7584202800)) (node (node (lf 945853788350218387) (lf 10470015004) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3557187619) (lf 1103490773108179006) (lf 3557187619) (lf 3557187619)) (node (lf 123709085524113) (lf 7674611229068567592982) (lf 123709085524113) (lf 123709085524113)) (lf 3318163)) (node (node (lf 18143888236565) (lf 900825485704495168) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 747672307484590088) (lf 69823350956087) (lf 69823350956087)) (node (lf 14899962066) (lf 111063023042592) (lf 14899962066) (lf 14899962066)) (lf 3309887))) (node (node (node (lf 9463472261) (lf 1026930675263766600) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 15301689444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777987) (lf 8781316788803793485836) (lf 15503777987) (lf 15503777987)) (node (lf 16175128805) (lf 8781650092559614853200) (lf 16175128805) (lf 16175128805))) (node (node (lf 647215) (lf 8855337958876459368472) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 134704133701658) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 7305703368091958116372) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974931)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 5534653800828964536328) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295916739) (lf 7674737329858134196246) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 6375612447) (lf 12885770304) (lf 6375612447) (lf 6375612447)) (node (lf 4362584096) (lf 7674584199774221926408) (lf 4362584096) (lf 4362584096)) (node (lf 123710025195679) (lf 1071978764487606304) (lf 123710025195679) (lf 123710025195679)) (lf 3244369))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 1103473177297993736) (lf 12416589991) (lf 12416589991)) (node (lf 1646791) (lf 936825693675978764) (lf 1646791) (lf 1646791)) (lf 495454789460115498)) (node (node (lf 7600842271574581133446) (lf 125354526933016) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 1103489671851704356) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 7674755343157132083220) (lf 16040730831) (lf 16040730831)) (lf 2007269)) (node (node (lf 7822230220957885309060) (lf 8412697181293080428596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957911) (lf 6124985639985762959368) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 891803990382395418) (lf 1827027) (lf 1827027)) (lf 3162395)) (node (node (lf 35736342732825) (lf 131954818023496) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 8191120055436793167880) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668560) (lf 7305703377987562766374) (lf 140752589668560) (lf 140752589668560)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733703893778460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8486529211176512684116) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115941660810297348) (lf 7305793433487435923464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676963) (lf 891813893100847152) (lf 15906676963) (lf 15906676963))) (node (node (lf 1663115) (lf 16107044871) (lf 1663115) (lf 1663115)) (node (lf 10994736874783047434250) (lf 1103490769752735756) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410282221763) (lf 7305586274501646270484) (lf 120410282221763) (lf 120410282221763)) (lf 69826438291503)) (node (node (lf 1543675923) (lf 954848890023739420) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1103490772168654896) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 1071939182068498454) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 69826371108926)) (node (node (lf 10268893333) (lf 116560447045686) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 74768938385416) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 855775192826560544) (lf 15101239449) (lf 15101239449)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 98963160465419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 14630600794) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 666609712812425228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 531485236082032678) (lf 936857586492899398) (lf 531485236082032678) (lf 531485236082032678))) (node (node (lf 6346382602072256233604) (lf 98966247473176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 134700240994326) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7305649324896429572116) (lf 114912724082885) (lf 114912724082885)) (lf 17248952559)) (node (node (lf 29139004497941) (lf 109962706092076) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 1103496271069052996) (lf 12282405043) (lf 12282405043)) (node (lf 8855378520966094717072) (lf 7453277321781414592534) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211529)) (node (node (lf 17594132414476) (lf 116561118134336) (lf 17594132414476) (lf 17594132414476)) (node (lf 11732696719070564040734) (lf 882780298318970888) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1826911) (lf 999903577189629984) (lf 1826911) (lf 1826911)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 954875280248963148) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 15435907174) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 7674521151578461880332) (lf 44535120453701) (lf 44535120453701)) (lf 1974503)) (node (node (lf 1302673) (lf 8855355973274968883224) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 134701985955872) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 891813891221798932) (lf 5436465223) (lf 5436465223)) (lf 679987)) (node (node (lf 99516339658901) (lf 900818888634728500) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 6493884492663606050824) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 8781587010278994346006) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 4228112407) (lf 112163608428616) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 6494001586253917896712) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070879) (lf 855785095276511268) (lf 14967070879) (lf 14967070879)) (lf 3162463))) (node (node (node (lf 1122313) (lf 123152416636939) (lf 1122313) (lf 1122313)) (node (lf 1368201) (lf 1103486371437723656) (lf 1368201) (lf 1368201)) (node (lf 14027399365) (lf 7305658327697637818380) (lf 14027399365) (lf 14027399365)) (lf 15906676941)) (node (node (lf 3288473613) (lf 10201579544) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 1103503965503078436) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 747680004065935382) (lf 14966972615) (lf 14966972615)) (lf 8523800679)) (node (node (lf 10256524826167014998022) (lf 1008905279691817012) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642841239) (lf 7305577260705321746440) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023647) (lf 107764488110106) (lf 2023647) (lf 2023647)) (lf 3326235)) (node (node (lf 53330676293657) (lf 119860458373196) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 7305703361494888349704) (lf 15235342531) (lf 15235342531)) (node (lf 6778806339) (lf 909828290939273254) (lf 6778806339) (lf 6778806339)) (lf 112159246352395)))) (node (node (node (node (lf 1335429) (lf 1026906486007955484) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8855473099850629562452) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 8781532959386884407304) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 7674728336952530599984) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 1106046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 1103464382010146836) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 891794094777647124) (lf 981897982156300426) (lf 981897982156300426)) (lf 131957436235950)) (node (node (lf 1812127763) (lf 8486511165991677591580) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 134702926594110) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 7305649325995941199894) (lf 132505178595533) (lf 132505178595533)) (lf 141303352131776)) (node (node (lf 12416393365) (lf 8855446061760190873654) (lf 12416393365) (lf 12416393365)) (node (lf 12752142506) (lf 855758700152045576) (lf 12752142506) (lf 12752142506)) (node (lf 52232909840411) (lf 1071947978161569824) (lf 52232909840411) (lf 52232909840411)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 98964502642699) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 8855464099248444571744) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 6493920523659648335884) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 999913478834339920) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 8265006119719660945432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 134702523662358) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 828753600833699860) (lf 112713566560397) (lf 112713566560397)) (lf 16175177905)) (node (node (lf 46732801187861) (lf 1008900881645305900) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 1103496271203270726) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 882806692101259286) (lf 1728595) (lf 1728595)) (lf 3326217)) (node (node (lf 1286292) (lf 8412724209487914467392) (lf 1286292) (lf 1286292)) (node (lf 106115691372719) (lf 999873890375434248) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701855) (lf 999906875724562464) (lf 69825498701855) (lf 69825498701855)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 13691347020) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1032298) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985364631560) (lf 936825693675929612) (lf 43985364631560) (lf 43985364631560)) (lf 1974473)) (node (node (lf 1433739) (lf 116558433779736) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 134703730999328) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 7674701299961603538964) (lf 6375989323) (lf 6375989323)) (lf 2007251)) (node (node (lf 117108525670533) (lf 8043735278220454035508) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296204436) (lf 7453115184498247565320) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5704925252) (lf 104457765650458) (lf 5704925252) (lf 5704925252)) (lf 3277077)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (node (lf 140750441922744) (lf 7305658325498614562824) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510329936) (lf 7674728330355460833316) (lf 6510329936) (lf 6510329936)) (lf 3342687))) (node (node (node (lf 79791760533807327459983364) (lf 15301927012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 1103496267042521096) (lf 12416491657) (lf 12416491657)) (node (lf 13490495625) (lf 909828289194442764) (lf 13490495625) (lf 13490495625)) (lf 1957999)) (node (node (lf 5435957257) (lf 810733701947621404) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 1103486373450989606) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 891795194289274902) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 10671562903) (lf 125356405981236) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 8781316786604770230280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 909835981346619418) (lf 2023575) (lf 2023575)) (lf 3277089)) (node (node (lf 87046201075363972919787536) (lf 1008918475173527628) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 855785093397463048) (lf 1613893) (lf 1613893)) (node (lf 106993846205060452603936802) (lf 7305793449980110340134) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 1105931))))))
set_option maxRecDepth 524288 in
private def p34928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43ea47b78f621eda3edc7dd0fc91e2e3ee878a8f6b1f8c3ed477f8fc61dfa392c7ef0e491e163f787b48e631fbc3c246fd8fd21bf22ffc7e10bfd005e39880168e571cac00b47278e4e005a392c725002d1c8639080169e3b03ec0338f1c9dbf047c0348ede9e4307247bf4e9d812a3a7274cc0951d313a3e02e8e8e8937025c24d40bf812602fa05dc09301750d76379835c893b025c24e44a1812e1282133c07304cd0a7e04a829e88a701d4229418780e2061a044c06f011102e604980b8816f024c05b40bd812602f2312c6ef0c4915b6378856c86b71bcc1ad435f8de60d7a1acc6f306b106560ca8f209cfb1bcc73e4e5380e6394a7c2c2f31e153e0e37d86d89f0319dc3854f1d9e3a01f27bfc08d023206bc0d34f7d8e3e1c2a77bc0fd1ded1e8e33d82c28f371e8c3cd4f7b83a61d3478b81f89e3319ec265474d83a601ac1b18f1881a3034426c85dd0e9a1fb43bc87cb03fe0bf428c4f798bb23dde2a985b28f5f1f743d747c98f621f227bac52509951dbe3f6876e8f2b022c07b82a9008a027a396c0170e5a1e527b9c117031605d27b8c033086d398e02a8e629edf1be436c4f6d85da1a9a2d0c5a10db1096e035825a81a3041426c80d09ed701bc7b547538ea603427b5c5910b1e02227b4c1111ecf13ac0774f65822213b40774f639dce028a7b0c30f01dd3d7e18880ee8ebf1f8c3af4f5d8d56145a7adc7b90e693d663b887ba9eaf129429b4ee99dd203423e3c7ef0f8d127e04b849e8f7b019c068874d0fda1cd404080071e6d0c7e18f80ee8ea303443a687510fda1fac39a87bd00fe00242204f5381a21d343a887ed0fd61cd43de8f530881128e04b84a29eab117428a4f4f83a602347a74f53801202027a8c3631d953d3e08f83630e513d3633186d89e9700ec0514f498bb617227a3c06708b6110a7a2c7cb0a2d3d0e363853a8eaf1d5c0684f4181a21d343f6873501013cfe2b581970b353cf6033818f02ed39b62ee8e6c9e771ce43e74f398e9a034279bcebf04b53cbe0338f2e9e6b1ce43d24f33831e3cc607d808380ce020a797c03f00f93cb60c780fb059e3b2a795c6270d4d3ca60338ee29e4f0f2c1834ef38bba146a765c0671de61f743ca82590022001c7654ef380ce1cf43b58ef29dd33ba412e4f2580ce063c0bc4ed181a23b440ff4f239dd61dca76ac01701a23b54392479f8fba1e7a790c1251e113c7e23d84308f871ec43e14ee79dce03423a7c74f01a13b5e0688ed7034d39b6068851b1cda1d3278ecf0703f13c6e39c87449e33047c0ba4293811e0a4a78bceeb0ef93c563ea87b10e951d263cf87dd0e911cbe39787d48e5b1f7439647558eaa0342789c6570d4d3c46143837c9e1f149c3654f0d8b761782785c4ef01dd1cce08387329e1301c40ee8373030d1e663f687989d7b03447748ebc8f231fac3c84f078efa1ce63f587389def01ac77b4f05831e07e2394c0690e511d9e1f784d08e5303443a887290ece05ea77bc03d00f91d0e3f787429d733ae41824295811e01ac1058ef7052a1e3c781c7ef0f353ba677487909e0301ac77b4eff839206c406880a11dcf1d343f687408f1b03dc15483048e67024c02780b68e5f034439987568e471e343ca87230e5e1cd43e08ee69dfb1d440684ee79dce020277dc7eb0f793be63ca87dd0f813bde105825a9deb0fac2244ef380fa00140ba4ef1813e0c0c777c7430f471fbc3d14eed812e13a40774eeb8fd61d9a774c7eb0ea11ea639787a89dcf002422147638fda1d8a767c0691d9d3b96034803f01f6063c771c07d1d6f034475b87348eeb1f8c3ba4ee188c610ca763cec70f193b7e0e881749dbb1fb43c647718fde1dc23dcc7ed0f713b6e06887510e521ef42204ed98352034476bc7711dab1fbc3a74ed38ef207ea768ceb70ef13b3e08f8ecd81a21d44394876702ed1da63b487e30f253b2e0ba807d1d931d8c763c7ed0e691d6e3f7875a9cf3025c73c4ec58e5e1e52761c5f50ccd3b0608181f89d7f1e54068872f0ea93af610582589d770c0c75cc0d10f423ade3f6874c848b1bdc3894217848a3a2a10ac215042e1bb275ac18107013ace05584d09d5f1bcc7574eb185ea0f32757c33706b53ab610880369d5715042d24ea98df21c52753c1f7079d3a96098834c9d4707d41e7432787420e8c1a2829e86270c9c18980ee9d431ad43854e9f806200cc3054e9d84360bb414f4e9b8156070274cc2e9053d14f633b8427099514ce29980db0a793a5e37c83af06cd3a5600e803308613a4e107820d07493a461d083a5012a0834175829e8b0316142c0812e9d1f0d5409381649cd30fd47344e8d812e13c41fa84a29d171bcc1c983589d130c143c687ed0f411eb63f687ac9d0f01d437f84529d0b1efc741c7e30ed13a062298e7f8c7619143764e7d86720d6273dc0e101ce00da108c20f04221bb273cc4f3094539de27d80ee9ceb135428c47d78fda1f5a739c4ed0a7539c628a8e6f8f7239b63f687ca9cd70b9c3524e69812e13c424d45eb8bd61c2a733c71d0e15398604b83ef1cc13996275807508c60fb42294e6380de043c23c80889cc312dc274849a8477093411d80369cbf12342d14e5d891a19aa72dc6df1cb319ec385452f891a16a2290c5210a5e03ba72bc54f0aa200da72ac2fd0d65394e10982e904cd3946284850d13f9) (ReplayFast.packedGroup 6 0x1ae429d510d8a16177a885c6bd0a754426112834ea20f103c30751058ce21c2a64ecca9193a06c46205103865a440609b834ca1ff0cb41a650fd8d361f6c3aa50fb8b16022287cc48d0ccd43de09881c2a1eb025c87750f3891a19b2878c54102761582877c54d0b6543b631c86eca1d716dc75450e98c021bb2873c5f50c2143962a085bb1cbd438e29d84cca1c316ec2d250df812e3dda86ec6f30e15436e04981c098bf06d40d78c5ea1b315042b050d780b602ea86ac68d0489086610c821b0dd9434e382834521a31bb410d83a4a19f023c1668754a19b01ac10287209fe70fb47f950cb89c20fac3168448a19318b422350c7a086128a862c09109be1f7a861c2db03b63bf2860c0f702022d4a85fc205045142f602b90bb82120ad405d50b9897a1c2a029c053011121662fa8612909f42941d2484b909e212c2068858909f103c204884ea0370bf41e6436da03611021b2c3650da20db2663c2cf05a6331a85bc2a3052542d601d84a9014142ce2cf848ea16301740b550af8eea1d1c05050ad83a2047c0d350ab9f221d12854cf1b013d429e1408bcea14b025417580eea147045c08f8c34a1430b941e3509f8e4a1cda84ec03d00f93b360348ecca137082c149509980c200da84bc207054e0a4a84ac6070e021bb23cdc2cd06061e6c14950938c4a19dc33c80bea1231aac183443989e210e264dcc9b0aea325a847c669211b0ea4845c28f073d42263668710a10f16242c78430a10b0ee4841c33f073d17062e086910e2142062f98610a0ff0c541f1507d82ae0d6a0b7c23d06b105a60b7801d02d141ee3418712a0f30bac1e35077821614e221cc3f508a510be2178021087141d608580baa0e7016c25f83ef086141c6196834aa0df0ce41d2506d8a9a15b2835c33906b941a605a81c4a0cf109c2b650658e06161a831c70306fd418638c870aa0bf0cb41d78368a0bb109c312505b8e0606041bf50598d0619aa82bc3a90741169e2dd85a6a0ab0234048902aa0a71c6c19183e29f031bbc7c050518e361c2a827c1f70bc941360af856ca09718143018036a09313fc2ef504789fe1792822c54d0b59410e2a985ae863f0c3418f504182c20d720dcc13f037140fe1cc83e2a07b1bbc385503b833e06fa81cc6f10e1540de106829ea06b0244047902ca0670c541ee503183ea06da817c4ed0a6203ba816c5f50cd940ae2a085a8a05301ac3e08efb1d8a3bf4006825aa04f024427087dea04b016c05c4767893e1d9c2515023888640767ad808097e740745f982df17f940863b187408f5f06d404f43b585a20f2c3aa87af0769407e07b84ab008e028a80ec2d305a2305280dcf5b00fd406602780b8a02f17542a985aca02b19ec267501381b6036435150118796073478e500f83ae0d8c0ba500d8aa6172c2d6500b81f2011c25680a28e5b1cb412d5009816a0702803c03f01014016240853aa007182c376500185ca0ca276bc08f05ae3b5a7ffcec704b51d361b1874d0ed209627d2c4eb08a50af615e8fa49ffb0a246024ffb8a82168a7fcc2051e5e3b1c12c4ff7866e0d627fac47101113fce23384529fe313643ef4fef80e207740774fed80761174256807f1fd73c6c0504ed38ec63b4a360c6c90d821c2a7f4c0f3007601f27f3c0ed0a693f961e38fe3867e0e927f0c675058d3f7e1de80ee9fbb0b940f08f649fb7078473b4fd987ce11027c2c1dd00e23e127ebc1fb01421d0c3bd4fd587e610d27dac4fb1f690de61bc83770dd939de1798e769fa71d743a24fd18afa38d27e7cf0703f53f3624380889f9712b40504fc982ee3a0c3954fc789d614d27e2c6c30d7a1c2a7e1c2bf0e153f061ea870a9f7f0fb42184fbd806a10ca78bcf1702ed3eee3ef8ed29e8b1f7c7a24fb98062093a7dbc1ad02d93ed617986a49f6705dc79181a88e931d2404f4fb1854202ea7d7c4810b353eb6108824e9f571ce40404fa98de60e6a7d3c3e708853e9626380ba9f4707747d0c125030d3e7e0e8811f02ed3e761f6846708693e6e3e585149f333a0c0bb4f978c4610d27cac73901053e4e0038f918e7201f27c7c1c9035e00f478e4f8d8216131405d4f8b87da10d27c4c07d1f0f1cd43b187e89eff3bac0bb43f387e60fc43764f7383aa1f7a7b4c2f3078d3d8e07b804505523bc27aac40b1e9f14242574f4b8f263a0c0bd4edf831e3b7a1c1c79104b10dee1bd86e507053d1e12e8ef99df2110a79ec11f02f5034608280d09de3022c7784f3981163d8a79bc06b1e6d3ba60358ee89dff03d477f4e8180ea3a02391c06d0e453b960e58ee49e5b03fc7aa4ef389b23bca793c2d11e4d3bd616d8f4e8fdf137c77a47ed83963dca3f5c0751ed11fa60e58f3c8fcf072c79647e589ae3d1a3f1c08b1e950a5616a82948103019c040407d80ce01f203fc06700fd069e04681a684b301ac12c40a38116028a0d4c08d035106ae04681aa888b01b4222444380da110a04fc08b013d12460488490888301b4220444980da1122223c06d088d097e035825e84bb01ac12e417b80d205ea0bbc06902ed05e6034817882eb01a40ba448f8122123a050c08b0141029604580a48fc3142c2574297811e0a5a393c7eb0e4d1e1e3f587868ebb1fac3ae46fd8fda1bf22ffc7ed0bfd1f7e3f68f388e431fb439047c58fda1f123d8c7b10fcd1f763d887de8fab)) (q (ReplayFast.packedGroup 6 0x17a45bd919b23bf465438551dd80de01cc5b782cf23b70a1c5b84cc780e201bc5b381cb01ce035429d807316de01d45bb80650d8e45bc5b88b7f198e0404272862d23b2112400780131d9947663df8efb1d063bf40058176a3a3176c8e851d785523ce2317c025003243740b54123850e2fe2090c2cf00ca1d3c8b287250c5e18ac09081230db13bfe0468efea3ab063c40951d385b63d428e8c50f0bbd473e25d8c46a39b0a0465d4cdf80e6331416780fd040a01c464c80e3195e205c0e587e71e5e3d441b0873519be3b747b4825b0c5a33ca8e5c02900321bc43778435155947260e58d5aa38f00ec77151c59a7e063c6d551c3894a01d4039807100ca11640208df51a8236b470b82dd01f6072c03e87350e6e1cf481387430f5238d418384bb03ea028463e51c19c6e459e22c8e2e9f2f00a400c8f96a13b459c007844896d3039c06a853b00ea2c8c7e2450f88aa01d4038806f005200642878b69213a300c6a091992382335c2b5859b086a06246d686231bb23cbc39a87630fd2047c6bc51c1a13a01bc038813103462da40378075213a300c0388d41031a204a8dfce0d054a385a7e9c1b51fa535868df8d61036631aa8dfc1b5035e31728d9c65b08654276280845d16d2115403a8071213a46cc60991b99a8e063c6dc51b3a13a14045b480712362326e0c8818f193546c603a80711a1e0634656509d8a0211745b4850f08aa01d403880290032309c409858d213a10d48d8509da13a117403a80712363466c6a3803d022e3e246dc51a3807a045c7c4509d8c4601d403890671936343c68f8f2f0e6a1dbc7908cfea0cf419c03a91a30e6a3cbc84e8cb6a34701d43b18177022e047c64f506780ea07440e58d609d9f152c8334c27833e204a280cb690a02141c28791a310ba01bc03a8071171e01cc5ef8c2514f6039c07186730e161c6c35b85d9184e167416e8ecf1745468e28688989f6719ec05a84d096d314345b488989deb198414382810c4e2fd45e58c31840a4592609c19f0ad6166a5d5c0e501c60d841e38c12975318b44434b6988aa143c280845b08ae46c438d86b717521674039807100de2da45ee8b8d183e2e8416e8ece96d31674038806f00ca46cc2b58c3117560b745b48b8316ce2e0408c81af011a072476c4b69986201bc7678b9716d2072c08b818b23453b3e07280e300de0194046811f03a23bd4767874f0e521dc41b081a9078e07c45da4bab80e201bc5ca8bab16fe3ecc5e04c3180e601c40378b8717362dbc7d98bae9753039c071807300e201bc03280290bb22f8c5c98c3105ba2ea404681d10eae1f0c25190cb185546c622b845b01ce038c03791b1180230748dc85d900de29e42a685b30e1646f60738029234946e6037845700e2116c5c684550b36067c5db919b237216747d98ba0a3770fac24751b981ce038c2ec51b783a23b3a8dac5410abd46ce0148019236546c6014801908aa46c48d9c65b086946c622a91a7207146be416883b044a21fa8d6d1ab16d62d340d88b68a35746ac5a981b3172d46ae0da81af16a146a61128614a34f00a400c86730c3e10ca7e9c0a11fa605128d2c6730939468e766858d0fe1468616e82cf18161aec5f8519fa332300a811c015000e408a8cec04100fe10543c28736a33701d48cd845b08ba33828cdc07500de2ddc22b8b74a30701c40379182a333116c22e8e2aa32f1cd43dc8440a32b00a400c861f0869464e33c870aa32304ec2b2518f901a1434408518d9e5e1cd412b87dea3173cd418251898dee461e3438710a30745fc8c18b7300e201bc8c2c18b1715460e038917f230301bc5d9517fa2fe063c0c88c92a2ff32a40c68d089e973d2c12f510b81ce0354885517d81aa039c8bdcfc50a75304e038806f17260d8c6095179875e3aa28bbc1171d99205e0c781911931200640b8800a2eb01d4038806f1a82300c0c78daca2e701c40378d43180e063c6d851718bbe20328b7c0e701aa443a8b6c665052d45ae39d87bf08b61104004807ea2d33b240bc5167859e40a28b2c2cf1e6d1c8e391825aa2c70cfc1d05161840a457e16e825a9f5714547d587cea2bb013c0838088a2b739ec229515989f2114a8abcd9b08b636728aac0db01b21a9a8a9c4bf22a30fbc24d514f87ca0f9c24d84bf1835453616980f71df9452e2cf81aaa29302345d34f3d83a23cf28a3c06903b21d528a2c55507f61bb28a1c2e3056a084c14f5017892a405a7d9c1d1023e06bc0c58fb28f6318b434cc0910cca082c79b825b052a1e5c17f87b10d3123f629485ee91bb02d433d84cc916b07bc1e748af89ea0fec24e4831871a0f7a40cc0a9038120164028819114a04ec48a4819826e04fc46e4805916a23f409c896290032004404813f1009205e418881702762062418c139026e20c2451c8af013a228a8a0c54b227f1c0c376513d881a158c3698612a2771b541a75139881a3abe2fa860e87170e2c75751378816183a89ad12b0da6199a899c1c1037e015c05d51318be6183a897c09d096944b63418ec2a25716ec2d151298d0217e433351278cf602d41624f71803a3dc2892c3af079d448e7198c0b08b238ea890cbd91be611646fa4fff9ffe020288fc2250555447637d85f90db1446e2a084090abd44660988560a22f103c30a51158a121ab2889c0970b61444628686aca21f) (ReplayFast.packedGroup 6 0x202c40685bb1029324e03a80e701aa14d460984c5188e01bc03a8b77011601c464b80731986039c06a853b00ca166c0c48cf10d8e333a5bec4550d6a039c06a8029003237742618c93086a2df4665c5ed0e151afe2f685910d7d324e6ee845502f601d4038856b19ae324c27181d9195201cc65f8071192601bc5b980e701aa01940c781a30fe233c42c48f431995377603a806f1bba15ac5b98cd708b633626eec06f02f61154039807100ca37842718ddd180e350c6fc81d91f2e376c8b98db1007e03ec03e87350f721d8c0bc87e90016004c8c684489bbb05ec6f08455003201bc2db807500e2009422d8b731f2e2ecc2ee887b0b2237740b54de182f601d466b8e371b5a17740378075180645d471f8dac9bbb0d643758dd38dca161a6e3c0e501c61c741e34cf181fa0b3c642c7df1d9a1cd4002807c985b2cfc22e8b329857082c79b4c25844a0d425fdc2d51e01130e07380d50986469c29b4bef91320bf44244bed81fa01d40398dd318ee00fc5f1c2a921561f8a5eac1d71ea11fce16781cb00ca0d8c1e582590fe63afa5e8c0d508aa039c29b8029003246ca5d5c01920ea218e33a870a90230b3c10282a91e72028c21f87450f22096a404c07300de0b3c1668bd48d6b00a400c86f10dde10d20bdccf110221154037880902f6179c2f68c09177e01bc35a828717f51ad6038806f1726072c080806f1502039c06a86b50f633f1429b46b5833e01bc5408617183a1c2c252806f00e62f8c1678075184a03940328027101e19ec2638c2b053e2d8c26e8bef008e0a9479c46178ad61afa0bdc80919e2204422a807300e201bc0328c850c2e30b46048be31726115c26b819f183a15ac43182810c5e2f4438e820517562efc0e58103050e2fec16782590f261e447418efd001605ea30bc81119e22024642845500de17a430b84570d6a067c2cb8a7523be300235ac06f005200643d886b51c1630023d8c07300de00a400c8e0b17b91afe431862e8d6b1afc42b800309ae0354038806f0032218c5c68bb70396040c5f68be90d6a3bd433b86790c4202ec5e5804516b51ad616a806f0d691afe038806f10ae218c5c68bb70396040c26b806f00ca2fb45f4808f05aa1f7c3a08dc71dea1ad635a91bd0d7e307c60c87b117e9371e07380d500de00a400c86770cf2188405d849d17962d6c60c82a70952028a5f6c0e500de009c14f86790cea0ae477a808b16b5218e2b591948d33009400c86f30d31215e86e8025003240e40b546998de205aa30bcc85101201bc4088cf1180e1624038806f17222ef40e5819f14fe17a422a8025003205ac38583530b9615dc2b791950dda306c30b86991097212c42b840b10c51a6630b807300de2f8407380e50052009c33d86730946182c14f86a31852189c5f68c2f050e137416a869917f13216037880900ea30942b7880900de01d46018cf1184a17a4408819f14f6115401280190b1215dc0b588670e160d4c8ca86ed182e185c206887e901333c440891d1190a1624404480f81ce035435e84b90a6d202622c845d07fe115407380d500ea01c46ee85e70bda38e46a88dc71682067c0c788090e163f1420685370cee203a6eec07500e2009400c91c11a9e067c0b581671b8a0d5c0d680fb031e072c8dc8de4990b33c440891d108aa01d40148019190a179c2f48ddd033e165c6f08435232a40f271fc0290032115421a860d01f601d40398071004a116c6a08df503963e5c6ec803f040a3cbc39b873b0e621dfc11781fb06923eda6eeccf123a2204464285e90bce115403a8029003237747058de1a33238ba6eec81119e2474464285e70bd23784833858901f6115403a8071004a00640b581670de60d5c0d6870b232a377c22d8d471c7e37726efc0fb00e235246ef8e3f839646e26f0c45500ea00a400c8de71bd215ac21a8431033e37826f4cdb108b636b26f3cdb908b636f2642c45500ea00a400c8c851bce36fc6f48e0b8ad610d46f084309bd3067c6d94de78bda372a6f0c6770c5d3216833807500e2009400c80fb190a392c71c8d510ad6067c0e5816b02ce0d5c0d691b91bcd3216833845508b637a42f6858901ce039406a80250032009c71f8b391c62067c0b58fc50e160d5c29b84c70cf637846428803053e0a1c15482a71c1538fe0148019086a3e042184de981f601c401280191c9a38fc6aa856b033e072c7cb81671bd206b48dccfcf1e5d419e22a807500e200a400c90670ad610d421886ef0cee1c2c2f685e91b96063c6a8845b1aa9372e6e5845b1b8d419e03a807120ce116c8dc5067a3c2419c6a451e18bce352c0c78dbea0cf063c6de4ceb820204825bec65b0a7520464088b7d00ea01bc5bb8071192e4744675880d031e32b2675cb7d00ea4784674858d031201d40378b7701fe466c0388c9708aa3e5c833481196fa01d48f08ce923362abc67584550bd220442cb91de902301bc03a8b7700e2325c8ea8cac900f466c22a8029003210c42198597100e142432d8810a3c301d45be8ceb0bce33c68e8887a99bf152c2b64b7d96fa11648e8845519e2337c8e5917c99bf116c0388c9919b2337c406818f195d337e8e68399050e337c6694cf188aa2df422c845b239616248f08cf119ca17b48ef51e18b12472c2f38ce3232a17a43854b7da3a201bc5be806f14ca115443d85890bce))) (q (q (ReplayFast.packedGroup 6 0x19843ff86270c5e34d46d28e091c42076407d82d509be3cda317c07500e203f4167825b0f1e3b7476287430e6a01f43178d1f04aa3152317d147031e137c6e146178e0e16dc03a807100ca353c7118dc50bde07640c787f1101a33c42de881484ab0aa4051407b80f2034403a8db900ea38ac670819f00e247546a3407981a201c422c87b1238a22143d8818908b6116406886170f621164068807100f232540c78caa80f322142f686bf0f6201ec03c818908b203440bd8b6704aa1624317425588b203443d8818f00e636640bd81d909c611544078dbb01220fac14382551b452d9e252807300e201946938d0d039e215c2638c5305020a1c68e88111a6522163d8818908b61164068845500e222145b3818f0d3235225b3cdbd0d33039c06a86990a751ec622d845902f6138c068845501ce035403a807300de01943d881d916ce47046f98b6f0a7645bc36391231c2a18b407e909d19e12dbe2c8881296cf1154068845908b6204c0cf85911109185e30b8ce28d331a647e24885a39645f467148078b8a1f743b647b180e234fc6138c948d7f116c22c80d102f6115407380d500ea1ec435f819f0b2214d48e047b189c6039c06a807300e201948e58ce3192a330429b86c303b21b1c5d58cab199a31140c7808b19e11afe22d845901a2115403885111a9247546de461788b6116406880711a9238bc01280190bb616240b3816b035a0d5c6de818f1bbd144634c83d981ce03543d840d188aa00a400c85110862163400c845500521444219861f0c462df403784310ad6159c06886b502f616dc07380e501aa01d403885890b0e14d437f87030d7e0e6c1ec865b0d4a201c5bd8b7116fe185c3558884900f138c039807108b632646628cbb19a633cc0ec820501fa1ff6167862d0ffa3cda35fc17b0b6e01d403884550052006428884310ace161c372856b0866188c1ae461780e601bc5b7862d16fd144622a8b7d0a22067c2b58019005210d40bd8c1301a2185c3ff880716f21afc5b34b7980e201bc0e781d917051afe288856b16fa067c00c802908aa10d460986170ffe201c38c86bf01a2194c5b680e701ca01bc3528ba9185e040c5e04b6d80e601bc5f08103175d2d9e38c871d050e176c012801902d60d5c27180e701ca01cc037806516ce1d5c3ee85c90ca61a941c48dc7110e2db4316870f17b52db6039807100de2f945ca8bd317fa2f0460a82050fe52d9e38c8025003205ac5b383891b8d2d9e14380e701ca01bc5f986530d49201e068845b16fa1444012856b0032067c0b583570052115421a817b18260a1c35f83490c1a138c039807100ca201c07d81cf102601e40c78d2b1a72348416782051dfa1e1c117480782f6034425285110ad6009400c8b7d033e059c0d6816b06ae115460985db0d7e0a1c403845b09c601d403980711a26455c6378da703b212fc12a83eb1b91201e22d84e300ea01cc0388065011600ec07980a10e821d1c3bf88071a26455c6d38d9110170764408480780e601c403281cf03f61f7c0c78d2b059e34e2288c51107fe11845be817b01a2144440581d909c601cc143880716ce131425f8cc519a633bc04883eb04a92d9e0398065189630ec61f84b7189230dc048818f19e1201e27184a510160764143807300ca022c0798807096e0a045b68cbd194e32d45b3818f1e5e46348b44b6d81e600ec045807300ca2db40c78cf100fa32cc39b82a90e86028a5b6c07300ca32944088ca296cf01946538cd1196a063c3f78f5b1e5d201e4038cd2901712940388c99098a30cc64581cf10160a1c648480b80e201bc5b380f3007601cc647806510220a046464255859e03f40328cf11dfa01e477d81210892004412a872887b30f64385480781e600ec0398cc500ca20448e6451182f603442718b7d00de116c405880700de2de43118b6d23ba01c45b381d9094a0194288872f020a476a397c72f0a3114462888cb696f3022c0488b4d097e2de265bc06f00e62dbc10291dd00e22d9c0ec80650eae1f742e48f370d52039c072806f0c4e1a1c3528b7e9017034422d8b7d00de47740bd807116ce07640398b6f094a138c22a880b196e1aa428886610c4e0a048148b6d089208140078f36996f01bc8ee807116ce0764073806516d6040c28c87cb0fae43143ef85c516f2022c2ce91531699202e068806f08b605ec403c5dd16d503465be817b00ea202c66b8ce901a2177465640d180ea01bc5bb8e3f00e2325c0ec84d901fe01cc661845500ca00a400c80d11c163bf43ab87910faa201c21984a50a321aa433086270502096c1028cb6900f188c65b8ee51959034603a806f16ee38fc26c8071192e11540148019195a063c0688433100e188c3fd8ccf9dca32da068c07500e2325c0378b77031e38fc0ec80ff0b6e019425280d1188e12fc67385ad218a153439a8f971e5e32da068c07500e2325c0378b77031e38fc0ec84d901fe0194045803b1e7203446674e4d8eae1f742e24e4b840a096271fc07300ea330c1678ccf850e333a705c0e700ea022c0488c4722a6339a6f0c6870c61377603a80710dce1b8c2c34cd78ad60ffc2b2886699271a1c1d782449017115440586b50986332a405c45500ea2df40bd85b701ce03540388535096e304c64b8ce703b2137c64985670b5a163403a8071192e01bc5bb8cad031e) (ReplayFast.packedGroup 6 0x2dc1508b6917d62d9c15a850d0a062fdc3fd82cf0ea52da6037807500e22e3c0e58117031605dc3b28f0300e62f7c16a909a969f039c06a8b4f0a752d9e06a8019016e0a84039807500de2f7c15a8bf7059e04041824569836a15a25a7c06f00ea29ec7e24875808615a607a80a084f3010c0d9814482f706d47eb40d18dce15b203cc0d100f209e40bd856908aa01bc5b38b6b198e062442dccdf0b3515a6073827901aa11540bd853b00f201bc53a8fc482f701e4068807500de05ec6018c0108ae301a0bdc0d100f209e40bd807500de211c2b48c230bba21ea2b4c0d100f22d3c0cf845502f616dc03a807104f2166c2b485870dfe215c423807300de216c22b85dd17ba307c316887490b701cc0378be1175230ba42bc0e701ca1a9a423c07500de209e5db8bbd08ae2ee23f9c45717c1185e5fa845717f109e603c80d102f601d4037861704f21fcc5dc806f176e01bc41382871761209e41385ed10ae115440ac70b0fdf0b3c0378b7909c616dc0328699102a203c8608627177640a43f7482788ae01bc5de47f384f201e48c042798c2e01e4068817b08aa01d403781cf04f229d46018c0109c6115c1f38c070a221fcc25c8b588fe71d2c07380d500de019404580f5008e1d5c8d08537094a02840d88b9c8a2301bc03a8c0309c6039c07287c30892189c3168827181509e630b807901a205ec22a807500de215c2888b7700ea01bc60b87f316ba011c07a81cf0b6e211c2f68fc504f21c2a423c06f00ea2d7460b85ef18461c1c38e8719095a0a04268828710b6211c1648bf705fa20923f9c06f00ea01c45c785b7097217bc611871d09b2040c1408287179a2fdc10282cf0fe6303c6e38361071209645b7878f035a1dc48568ba2897317b434c870a84f3039c07280d500ea01bc03280270a6e129433d84b9053e30845f584df05aa3ce415282a717ee09e45e645118b12144234cc70701ce03542638bab0a6d14460bd85b701a201e45b487070bde01bc2888b7516fa131c34c8b4c8a23067c0bd85b701a201e45b487070bde11540378bc50a22131c34c8b5a978b11540cf807902f6185c012801902d60d4c2db8b690e0e17bc27181cf01ca035401383e716fa149c33d84c70ffe0a7c1cf8b7f10560f4c194482b80de01944158757218203d45ab482b859e20aa5bfc4e30b6e1f0c224862710292df622a80e701aa14dc338884a96d3034403c88570e1617b45b48b7b80e201bc5c68b7188ae2e425b4c17b0b6e3774068807910ae185c38585ed169e00940cf80190b1205ac1ab86250e32138c0e78b6916e2212a5b4c45500de306c143866102062da45fa86272139212e22a884a96e305ec2db8ddd01a201e442b86170e1617b45a78025033e00642c4816b06ae18940b387190e3a138c0e780e701ca035403784d10ffe132c7d9832920862da460d914f179e2fe4102804d19d52da622a845702063bd25a7c06f23362dea42bc06f004a006437986f114ca067c0b5469981ea022c06880790c2e05ec0e7880909c601bc34c8281050e2f2c5fa8205008a459421e81208d3305ec06880790c2e0a0422b80f50116073c27185b708aa039c07280d500de009c143869914e62fe45e285ed040a3f143858537102a19ec313829f1e6e20ae16a8be68d330f9c22b80f50116138c0e785b708aa039c072806f00ca0b3c3ab87c30892189c316881505921a641548bcf17a6209e35c86a4902b039c06a87070e1217bc7e285370cee1982404c45501ce0354038806f00ca299c5c68b4f08ae011c07a8b911f8a14dc1408287094a2e144088b888d3337742c48625104e1034415461780f203440bd845500ea01cc038806f17be2f645c38bdd09c6076422b8be10bda2ebc03dc06f00e629bc07380e501aa0194013870b1f8a14dc1408287094a19ec2638bc317ae0a7c5aa804d020220248eb407988aa039c06a807500e601c403c807b08ba185c6fa8cc31a52380c581819f0d3217b46cd818f0e163f1429b8281050e12942638bed1bdd185e03c80750c2e20545b485ed10ae2c8c3854b6f804a00640b6859702c9215e2f6807510ae2abc3854857833e215a5b4c81500f211545b78b6900ea2d9c6564b6980f211545b44b6f81ce205406a84550a761aa429a807b008201e40bd807500ca03ec0e78b6f22ea45bc363807d1c76470c39a84e705ba1fec3ef4b6f839e03ec07380d50a6a01d4038806516ce325c0c78e3f22de33b4273807d0e6a43143ef8ce70116473a5b3c19f0d31205630b807b08ba01e4068817b0b6e115407280e300ea01c471b8ce91a9e30b40cf81d905020a1c71188150b3615a46ee85870c4a1bfc381866120a20f1c6e28e47110b0d8c3f34815859e03f403880751a9e03940718dc50bde063c3f3871d1ea20d841e38e468f63063c35fcfcf00f918be37f85868c2f01ec22e807902f6115403a862f0d7e185c10582050f620a046f247b181ce039406a8075004e1af429b82810cf60a7c6ea46bf80ea01c464b8ce9101e38fc6738cad0122137c1408cce8c5f01ec020845d00f203440bd845501ce039406a807500e2019401391c11a821af440781d90a6e38d48ba8dad0cf6024426f80fb053e383416a8ee28c2f067c03d804108ba01e40bd845501ce039406a807500e2009c14082870c2e1af44078537094a19ec33b84c7053e)) (q (ReplayFast.packedGroup 6 0x102453c47618122022c22a80e701aa01bc5318b5f1f8a203c665853a8c2f080421e8511108e062403c861700de45240378c1b00960f9c0e58761022e01945ba8725040a429a5bac76502ed185e100843d00de1fcc30b88470202072c0c4807908ae143c5ba81fb035e2e825e9c2930f3e433a5bac1cb022e3c5a3f9c2870a211d86039806f0fe62f7221ec5110312080403c845508b21d845ba843d16de2f4c1438da297a701cc5b78d9915b6045c07380d51dee1cd43b18b771b7e2f462f3917a887b2dd43b0820108b201e401e851103121154039843d1b32318c1408bd501e6361c252828717c6364a21ec511050e2dd43b08511040201e45e8843d01e603f4632443d88aa2f5425b84a503122f4c21e4bd581ce035401480190a6a165c218443d807a045c632843d050236225e9c03d022e3bdc39a8bd318da0a0404883eb219a31825e9c1171dee1cdc3a1803d087a02840d982811ab12f465ba820108b201e401e85110312045c634843d050236325bac07903122dd25b7c6b516dd2f3e045809118f11d8610080790a2206245ba845508b2116c01e811700ea01cc6f38d9d0ec231bc140843d1b211d863b082811b211d860398d9d007a01941028761097e0a1c6e48da701220fac84f8ef6887b081404580f31e5e1cd43b18edd219a05dc21e80cb04b52dd608b8b74979b0b3c5aec1011d99144603c8131230614425acc58923291fc625284308a232d740378511180e01e40388b8b022e2ecc0e581030a1e3dfc03780711716072c3be81fb035e2e72288c06f00e22d740398bd9040201e40988b5918020f9c5e6876d1d06068c5d987f1179e179c2888c08979f01bc0388b8b039608040398bd908aa039c06a807500ca14ec8b791a10d8e448c5f884e502021d4a5e6c06f16ba01e40388b8b022e2ecc0e5817682eb010c0458117039615a407a87450e823bac39387df04a605d25accbd1094a01e40378b5d08aa29d45b78b59008601c45c5811717662f160e5856917573dfc3a24b6f8986039c06a84c50a6a2da6830853696bb2da407d80fd1b422da407d80f30402116422a80e701aa2d74363853718ce13146d54b5d80ea2da407d8de88ec303540148019086602ec5ae860d05421d843c5822c96d301e401e807d16d22dbc03c80710e6a1d8c100845b1b62350c5d4c1cb1747045c0bb4b6f80de01e409880710346115435a87370e86080422d803d01ce03542618ccb0a6a12942628ba316de16dc8b84ba39a1215a46284b6f80f21cd43b1811716de36cc5bbc1d902ed2dbe5b7807896d31cd43b1820108b201e40388d3f022e1fa46d54b5d81aa00a400c80b9086206b45bb47b18552027a3b5c1d902e91afe16780fd17a9100617e83d0840301d41008dad08020a1c6d2450383ae474a200c07900ea08046d685030802358403c8503040201d46d68401035a01c46878117026246c40398d9b1dee1cd43b1900f0e7a1ea416780fd01aa006405b82a1079e0c0a200c07500e2343c08b8131236201cc6cd8ef70e6a1cdc398875b0e8603f401e8455028a157435f8dc50ed636e42048401014231ac1408d8f219a02443fb84bb1b851dae03a8029003210c425284c5014231aa35fc07300ea366c07e845501aa00a400c84ff08ba379c7cb8431086a363c252860d040a02841168c6b054206fc05b420180f2140c01e845500ea01cc03880fb03221dac5ae87b10d7e03340e58d291a9e34d422e850f1dee351c39b873b0e7e1cc43bf87d504022da443d859710252da6038807500e634a401480191f2e10c421a8d1f094a1834102851905fa08b235fc50300f2064403a807300e21afc7018d4f1c46045c5b446bf8a0601e40c880fb007a143c35f4b778aba05123d8cb5d0a0603ec03c803d00ea01c45bb850f050e1ec46a0450f8bb6143a5bbc76b0a0601e403880751a9e045c0c88b7581f600f47c44b6f822e3e1a5aec76b00f201d40d78d8100f2140c22e8b5c96d33e1c77b4b5d835e06b40c880fb00ea0354039807100ca00646b08d6f1af233fc6be80b9039612fc6bf8287012213546b98ef7059e3ada3d8c1cb0f612d3e0e580fb0f611dae3b581cb00e201d40e78d510bce01c403a8ac3103f11548be476b8a0601e40c880fb007a115407380d50ed614d429d84a5169e2d7440f8fc496cf3c6c77b481f8262115403a80710dde1ad45618b33152e071408b81b51fa6103440f4b5d81ce035422a853b0a6a064403a807100ca12ec7e28ac3167a024436386b9162e2d0c2708cf0969f039c06a84550a7601d40398b031f891dae2818079032203ec01e876b1f221df23b5c5db0a0601e40c880fb03f601d403c85030ed606d40388c55022e01cc63b8c7d032203ec01e8455169e130c641880f0502321c03e8c730ffe0fa48668734969f01d454b8cca8ed706bc03a8455159a12e2281c07500de01e422a807114f62e3c08b8bb90316072c0bb8eeb0efa140c3b58c2316ba03d45a74b5d8bb601bc03a8071171e072c0c58a7b03f606d45a7c4b916b91dae2ed806f00ea01c45c781cb022e062c0bb8eeb0efa040c0fd81af1745140e037807500e22e3c03c8bb90396045c0c581771dd61df422a8b4f1846040c28781fb035a06d42818b5c8a1f17742874503820601bc03a8071171e072c08b818b02ee1dac3d48e8300e62f7c06a80650032) (q (ReplayFast.packedGroup 6 0x4845ac8071002e01bc0918b9108aa144410081210d6a0a1c5c48073170e0a045c282050e16041426b806f00e201cc5c387190bd22e4c5bc81470c4e1ffc8b2414780de01c40398b8701ce039435287fd1729048e22a8201002e0484038851100f204c4072807300520064013803d08b634ac689881701f6204c2cb84351f2e183469082051e5e1cdc398822d05420a1c69c82a3053e34ba090c07116f6116422d8d4880f71bc42cd401780f2005c0c68120802f005c03d80790a22080422a807300de04840c58123028e17b42f38bbf14d60a1c5d788151761051e03c80170242062c42341238262115442d412180f6204a00bc07b00f2005c0c58812802f144400b807b040201e440984550d6a039c06a807300de01940c68baf177a130c5b7828716a62ec402190c1199614d42528174802f01ec03c80290032005c0c5850f101a421c03d8079002e062c28781030396045c0988121084e188c0bb8eeb0efa07ec0d6906b1001048603c8017031601ec22a850f101a00a400c85890869005e100845b08aa01ec03c81170a2204c40378123002e2d4c143859b176215740828147094a12fc7678bbb01220fac3f7820108b601bc0398baf059e041428884d700f2045c22a8049040a433412981210f961aa40ec85010a31051e0378073175e0b3c06a8029003210cc05d80b90c1a188c15081ad175a0124102822d0f061e243c38edd0ebe1e9412c814706060d841a483c90735005e09182010a2201e40148019210e116c037801700921fba00bc06f08b62d4c25f8bbb07d613240398baf08aa1ad427f8117070614f400b443d8f1e09621c1c09100de01cc5d7828717620b3c830825380de01cc5d780650cc2189c14082531759048e100807b00f2144402181230706162422d84550052006421e84330c3e1d8221ec06f08b62eec254809909fe115426691a7050e1fcc5d8438380f20804288807b00861cb421e84a501f2116c143828100de2ec40398baf013201945d682c907051fce22d806f00e62ebc07c8065231e05d60ba87ee887b1cb421e82010a22116c3b0c01908aa00a4219809900de188c1438bad05922ec415488290a0e2092396c0e7005212f424e443d80f20804288807b0b12048a1c1c2a9100605d610282cf04aa20443a281730705048e07c80430132116c22a86b500e601bc0328029003210c4252812302ea3e5c5d78bad217217a41438bbf10162ec20bac4550b35048e22a91950052006421884ff099901ee10080790a2210f403d8175024613fc039806f0e5a2db45d7850f00de01cc5d781cb0312045c0bb8eeb0efa07ec0d78b9a8e5b164410080790a2210f403d81750246163400b86178a1e21ea00bc45509ae045c07380e500de01945dd809107d63e5c5d68049040a005c3e190cb08923cac5e04253840a1cb2091c189022e1154039806f00ca00a400c81230116010c3b08c2917c22ef426e83eb039606d407a8617094a10c42ae814522ee1d643b1872104a61fb23b0c12308aa06245ea84a5050e02640378617176243043fc80430132045c0378b750e8646ac05046178086045c5e241238312045c22a807300de048c5b78b5f16a62d5404884dd050e1d845ab412380de2ef4091806f18521374048807317c2062408b876082eb01ec22a8029003205d42c6843082eb1fcc03d84bf08aa05d421e806f0c2e022c5b08b530a1e16443fd461780f612fc252845502ea10f4288820100f201bc30b8bbd17622d4c26b81050fee1fe60e88b968fef010c0378073175e0b3c0328f3905521fba30bc07b097e129422a8175087a062403c8117040201cc037861716c22d545ab84d70ec30b3c1ec46178396062403c8117109505d625b8bd480f710f40c48079022e080422a80e701aa01bc3f986170ec201ec3fb81cb0ff214d425284bb02ea2d6c425c1b5175621d20bac45501ce035429a84bb094a072c08b806f07ce012c0ba84e516ea1d0c2b4916f16c905d607380d50a6a12ec0e5807300de05d45aa8b57059e04048bb417581ce035429a84a5039601cc037806501ea05d48bb8bd705a645bc5f2482b8dbe203e36d85868ff306243b087f7022e176c2f38597101e0f9c02587f910961bbc5be8cca8ff3072c03784a509761fe406284e302f62d8a3fcc07300de01943fc8bd702ea2d5a3fcc1cb022e01cc037810102f62d543fc8b62901f072c039806f17ba2fd460e82cf0202138c76647f788aa01bc535880f01ce0354665917a8fdf0a045d6407b887a062403c811700de01ec5dd81cb16ea1dc45d281af21590f660e58b5c80f70804288843d0c2e1d843f9818900f2115407380d50fee01ec29a910b099d01ee3b0818900de179c2f6859700f6072c0ec8bbe80f72e8438583eb09ba1154072807300de009c1ec84a5202a0a7c5db807b175e2ec43f78bbe80f7137403d83eb09ba01bc032817510562dfc5b14bb780e601bc0328bdd176e05d45ad43d988aa0f625d0c06f0e121bbc53c84cf10951fde26e811708aa01cc03787f70bce12e45408a6b14de29cc3fcc1d917991fde22a80e701aa01bc29d87f903962e843fb810114e63f125d0c07300de3f1453782cf14e51fe60378a6b1f891fde26e8ecc8ec31d84048845501ce035403787f70976131c53e870b09721b0c29d47f788aa039c06a806f0a6a1fdc2cb84b90ff2) (ReplayFast.packedGroup 6 0x372c5df499b868e0a641d083c712f7155c0c1906492a312fc5f382c900c2314a407c319101d25364bd8a46901f410c25183ef07f6203c3778625056e24567e284d0901f410c40781e3856e31b42518021043e00cc0b683ef18c20a3c244894d09a214944a8899b137640b45208489051e40b42518033004205b40f18915141628740fa85bb18e2359c0d98cb083c71224147902d012e0a64251802901de0fe474681e31fde31da0f1d163138e078a4ddc28f1375266e4d7899b1426248451e89e3027e44f24cdca251327297c49581f5027e32c44bdc5bb146d25462518c6d07de31844a88489051e2e224a8c8ff12a625dc0fa904709a1253629582830225203e24490431d1a3184251802907f20fec1f78033004205b416484bb012e0a6405680ef176e071c14784a5129a0ea41ce83c51fde203c4bd89bb205a2544508891d1852266a4a8c951141628744c98bc58b7645e24a8c6a90b0e25445e2497b939e291c4bd8ea3122d25ee35484a50b0e24ac4e889518dfe394a407c28f18e6254440786ed18ca240414781f5205a1bfc4b789811eda25ec2dd868d1b9d31ce4b888ff12a625dc4c389958b7607d42f0494d851e458c0f1894d132a26ec8168a41138e24545058a1d18e6264a4e3c9c703360e6a4ddd02d139126564e78a471376289c4ca8a0d18e6245a4ddc9bb02fe0e6a4a6cb89129925468168950929b25c447f895312ee25346398986978b249c4e8c13f03ea32c46568cab194e329465784d900da115c16781051e89271e5e2892693772f1449549af921227044e389d1136a26ec4d7813f0b7610346724c77901e3f12639c5bb03ea0ebc6db4c6d8a4e1d9a4e5d02d139631ac5089031122931ae0dc8926939726fc4e585a713712ede38c85ee92c70a3c5db871918d6258c816896f130231a44ba4c6b92ce25c44bb898718d315048704c65a05a25d2630c299012e0c7463084a300520fbc632905109a21b842958fdf0741319618e8c61012e02b40779051077a318e37083a098c3147c27a85e8944741643358681144519be2fc868d0cdd315e106862492fb40b44be866a98ab0c541644c538cbe10d2628d02d14aa41645284c2f88461342614c13f21fd309e09f856092fb2604341897c9847092c3124c2199aa33743878cda983b1b541a64c1b925a04fc5144c178d0e091260ac31d0bd12ff621584d09487087c1a84a3fa05a28fc82c8a4297e740b43368a11123a1b545f8c13f06992fb609f835097cb04fc5f28560943340b450e905914312fae206885897cf188c1644be58da619b25f1c31507b52f5e12082c8918307c44604bd5827e15925e6c01710a52f1609f81f519512f060fa89d29777197c3c44317862e0b225dbc6cb17570bb4789496392c640b44b34ba18ac22e5636b834c97270bb43514b898cda17d44bf4b879316262482c898496ff03fc7d54b7d83a63b5a5bdc0f71de12de627a90c6828f04040a34b758dee37825b7c0ff22d52db6045914c96cf102c8984b65820a42425b1c06b21851d3616d874c8d6b024c35a4279823209e212ac04504a92d86341913496bf07548a54b5d8de245025adc03f217d2d6627290c896af03e47e547af80861eba5aac0f91fd92d4e0c88f8e90eb040c779486382023c9a288c4d50a21094e08482528ad3010c2b4485b83c23da215ec10b05791fb603487ec8fc703cc3f1484b86720e7a1c5c1570715205e40588170175211e02c824e9053195c32f8452904b127c24e854d103f0fbc2b64817803e008414f80ed0939205631687228b531b4c2d448118b5e203637583a49017036406d829f006a1272404c4fb05da03ba401c091011e19b42fc86531111200609883508ffb0894157437d867e0df23fdd059107d1d463a88003001e0db23fcc7df0fef003c22047f3831e474a3f7cec900fd1ec619c83a08f1313d43c3c2ed0d411c8e81187228f0713ec0f085d88ec301740b6475f881e2162396c3a505663a4235eca21081e280a280c03b0a011ad603781071ced1a7e0cc848322b91a7610282db04b11a6608390188c2f15342d745ed8c1200da2f4c71b0d9514461f484a7091d143e32091588427084c74c450181e642a403e44c38e32218a25cc1dd078d11fe34e80ed0d3d0e0e79181aa84a70ad4100c05b016d05ee1f384d720161d140bacefb0881048e02a847f0111048619686d880f318b48af401780e201bc00b8201024601e45c1845508b205d407380d522f6116c0388d1280f3048c03880170a22080403c845500e605ec01e845908b606440ba8253094a04848be8d2b18ae0a1c2b48b671a710486129845508b205d407380d522f612940c880fb08b601c407380e300e601940908d2b097e0a1c6a98d39012213741f582cf1dee1cd43e287df091e073c2ce85d91aa9094e22a819101f6116c01e807101ce03540398029003214d40908d2b0866183431182871a4234e41028f2f0e6e1d0c3988147045a3ec462b417b80de005c038812302f6185c5c8417b80de01c4533881e828f06d43d84123802e080403c84550246051c22c8175007a179c2f685db00e2039c06a870b0972130c6868d4b18a603ec0c881cf0d7a3d5c0bd417580e21ad45604147824601c403780170a2208045338ccb0bce01c40378b9316f22e0c0398b8714ce115426186991011048e00b820108aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d225a8c32b073d1d26150848916a229043a489fc96a30a845a889530e9227da5a8ca3321ca280250bd043018225fc4c0c95d12e622262a08974834b2224060c1a501822602444c48914aa2824816828f1111260618c912692eb103c2af486b8a4e127a159c2b320862f944c242b38cb60aca402c9af148a254c51a42b3835a0acc0d28805027e410c244886b13ba2d42435d0d9146517a6520895314650ace821849f094203b427484f5006a0acc14f85e901d603b466142b3a08612841f783fb093e13d427480eb01da20142448c1519860a3c4ba886b05ea0acc312902d140231e44e48a330cd6150472f870f079925d6244871918a640b40d68a0118f228cc8728bf2900b410c2448975142e20124bac4890c9e262c4d7898292df1b6419583a4900b06b44b789810a82254c4ba8591100a1582661cfe507451d262078ec3205a1a4c3af84b3095e089c84b80f90e9133061968f82996b0f4465a82b0997b0ea47584cb5836a0d421eec32307b928364b58a0d1449325e19f8c6b8e020e02630c70321d131761128bec98b71c6c4e74c5184260df2513c213144d17a619185e8981343fc4d14b519376195489c8936944f0e341be4a1da11a1c4a192c3251ebd285e7618a130caa44e44ac4a1393161a344c14a0d9276286c4eec22521cd276e1968f6e93a3089483849cb881e40b425982a70ebd26ee4a589af128926e629f8560936b1bfc87449af8bf21a343334993844a445a4c3c70b0dbe16ba4bec33f07720e824b1c70106f92546112875e922f0c6416149158bea441a47fc13f1069225608580b891131d7c18c821f058521de1fd860a90e7087c1a5486b89d213d436548698ab616ba432c28f10c31224816483f89d2127241cc40b106520de5ca8562906b103c2b248338a0e12ba40ec5070bc9206e19f90948ff70fd4278849c8ec302bc0e041a58cb606922d4c241058506960d2830d8a4e2eda0d2c5a9034a03ac25183f901823a341d181dd1ba60e920d2c0c10b521fec74686a9091212941d183a50dc21b94374833f068e06e47b483c701da0c3417784a305860b1432683ef043e1d8404c865f05020a0c0d2881b1426439c508481b9036439c50e8a17130e276a40dca0d122e26d451389dd0b7607d46f48c08834b206c0d28a4721ce29020d2c81d21ce29544198c6b011a249c51981a513a120ce4a989b8903b264c4d7481b91fe439c4bf480f920226544b947fb8e360c7416182c51f8619be37083a48b53030440841e386320b120dcc4bb0d820b12060d009101e0a3c24480c1208606e40f1852718a219ba0dcd043101e023414784890cde06e42d4886083731224147880f0182410c377870b0e3219bc3fd808d011606e42d4881c8ff71fec41c466f811a21ac815886483c7203c147848903c6314444841e3976e03064078489094a410c74681e30c1a1bbc33784b709d212ec251803300420fec0b686250506245441980c1001e02340458c5b18ba30d45a88459233a04ec09b881a8cdf225433781e30dde3df2337c1e312d21224407904318c2078c43b828f01662544300888910d219bc82a8872906720cc41b883510722d8441f4951856e12fc8494869937621a244ac1e32086254425183fb07de325a0f1d043112a258c27484bb0632078c1644895912a258e821828f091225f244ad043196a203c046808b051e12244a884a307de134415a8963139621de43b886b112a254c4324cb5a0860a3c2448c6112f9238e0fa81ef11c525ee804897a9933054401b497b8536185c4bd8097005232f472b84270ada3a342c68c9900660494251858709d21b8c64b497b8536025c30b8029197a395c147858d0b1225ec2448c51196932f60108429016632ee25184e909a132de0f885e4996b24ac51b8a5f148e23cc659c5bb196307c42f04c99812e00dc0b2881e91832304482497b8c2e0a6414d8c61194600a4746858d12f63262651c021085202cc251851f09a132660b28c9892f73a34019834712f6128c1d080eb078d326604b856d07de00dc1a3812f12f612e41d048a983ea22a264bc625056e134264ac6f10e1632462c4871e991f10a48264c8d81d6061a645c033004205aa529c32d069d00a60148a52990704c4834480fa012203a63cd02d14a931de8168a3298e70c641644b8993122e244bc4c718df20ebc3894c6587fe3aba5f3c95312f12e1e87b856094a7039c2514a3f8dfe19322d4c5a90cd925864af896112cd203e407828f091228fc5148a2520b228aa51fcb87101e410c529828f0912319451f90590cda24bc2f886d30daa04fc5f34c6d87521c4a632ca39143224b25c3c489051e203c5c34c53827e19b42f886d30daa2f9e1a78563043e0ffc3124be5943228da529c80f20860a3c2448c51130a289451fca37146324ac50cc541184d25f64be8be7143228fc5188be512362d844974a31a05a294c4a98a3097cf28945ebca47177f297c4a98a3692fb25f44c2496192c225b25c4c97316c2262a511d0ff1351287e27a8a0ba28a128a4e3c1f5037526ee511866f143d266e19583a092d30c545eb496192d22d844b049878d1a448a407d04312a2203a4b8c037068e255e2ab86ec92a3124c28f80eb01ce0c644a849538a8244aa4a8cc6105363a3404b895109a202cc4cd803691ff25c447f895312ee261c4ab85bb03ea) (ReplayFast.packedGroup 6 0x180466281311a4e0d324cfc6ef0ce2414450489d50b1a23dc2c581f7103a27c22a4c5490cee133c0588093133e3e0438f889f193225f4767905d135a04c410f8a529aab02640e04ced8bf21a34847824498b7316c4d38ced1aaa28e451b868313ee35be28586ac9aab1524676853d09fe28dc6a88a3899db1bbc338864f20a228d451b85f90d1a43541d48ced1a55316e4d3854918b616ec6aa8d6f1a1a123450386830e221c5c3668d7d875219a414783a29adf29746b7850b140935be2dd85de9aab412429e4c5b8b761bbc338864f133e1c2c62d8d0d0bd212345014c5b8b76295c62d86f722f21c5462889a89aa712344d749a79496269c5164d2f88fe390264cc6e70c0a180c64c856c934f291c4d385491aa629244fe8683091a34bc72e4d538a7a13fc5248d518d061ab26a5cb51069534fe2469059051e0e7c1d48cc6948704c452149a7934e28b2676c669067e422a4d3c549133e291c4d3848d13f9269e3278992933f1bbc7e2853c8a93025c2a484f30bb2207e07481e1064d15261a485488c5f122489445498c5e252c317881f0c2e152449e84891a1918be0f18549103e267c30b8ced0c2e3a340f1848914c244a469f849f094203ac01983f907de15b40988159030e43fc31789a69a7f19dc213899d0c4a087c8388653134d33b62448d0d14721a0c82c8ced0cce128436a83f907de15b4098834f1a730a8c3574d0d8b7644ac36986cf0cda343438a4ced8cee109c4ce8625043e337c0988a531331267e30b897d0dde1c7c385867709420fec662481f83c6185c2a48ced12fa292c244899f065a207c1968677084e26744398624933f267c82c8d2f998e34361478ccc99db185c377871f19da1c2c1968677103f0d34250813107f2207a676c6ef09121c7c385867709420fe44c9881b1341334e36a834a998f1a0c33386cd0e25289e1dc90850e06289a661cbed1255328e17e8cb4855f0d3c1578c77813243da62bc131037d31461d4916297cf142c04e84b0977f1a1c3574549a08615245238489177e28925ebc2fd0d5d2e5684283b918a1152630b854893770aa41a84549972a0ffc0f1854913752e560f18549148e152c2b68a37026212244a38a4f14be089466b834e8a9315242138b7d87de12822a4c489148e2e5424f84a101da134c2748035146e0a7c52e8947111a281452f850b0b7644ac2d384b11c261b3c2a4809b013a2df438a4b95948e28dc5eb856d0262297c2448b9522552f5e33b8029012e1b9c2a78625094613a426880591d26395a4cec6e90c0a338a0f1c1b9130a315c0f181b9018212841f783fb07f233145f389a892f70894838899c901b16ec38a41e3837226140dc80c118ae19cc5eb8ca3101a25ec0f1856d02623f8c5114bd78cb606e406086730de21c2c2a58947149e089483889a919d21c0c869480d8052025c406829b1cad26ee52791a9128d21ae1128bd68373315c43584890372262c407c9af0cae260a386c5f9149906e662b81b9093e13d4274880f0e1a03ac076848919860a3c4dd902d18ee31e45008a4119a616ec66349bb98ae06e424f84f509d2203c38680eb094203b433a83ef07f60fe406084890c4a087c2b681312276334a407c65b0912195c67689dd137506e662b81b912f2030433986f11a1a1c2c4bd880f0d8a449a686c1b912f2315c4b9898b018212244d789831a1a14fc8954d0d99c225544bc8973131616ec3789179129e0cfc4ca8ce8901f33844aa880f131506e60dc90090182315c2a58d0c9a5726644de83af1475343667084891a1a196c68e85f51a3e34846938bd7044a24d44a58d29978a24ca693c6d7065a44ac4d64d21928227444d04d1f9332274449e4d1d9466295452089c9178a268a686c6f109120cfc674865b132a33b48168cef851e0e92676ca55135e29324cac7010c121bb20dcc0c119c219cc62b86f109122654686897b037220340f1856d09a204c47f1809919de33cc67685bb22561b3c66687149a1b12244ee8657137533ce87f89a099df43fc4cc4ced925e292c4e389d4932b03046708c570cb628cc52a8a41139226544934ceb84260e7a674c33f19c5339621484d099c70e941d082eb053d33863788cdb8ce6414266bc6d72255335666783a299a7330c667c28f0cd933361d483a2998f1b4c72f41e38ce612fc0f14cc5867e2d7262bc6170181314e1968bd7869e2f5c3094c1587de2fce02f843297cf15b409890fe97cb15b41ff885897af0ffc098856c947b087c8734a178b1a23ba4c9ca4b135e29124b7c10118610696030805d0ad9030606081a5144925b61d783cc92cb25bc14f496392da26bc4b2470d8cea30520d2c65b0e1a030451584891d861a340d2470d8182286a0d2c6571441030606090430ce6127c2748bb72086030433986710cea12244b19043018219d43388673034a195c38641a589120692060c0c1208621aa4b7c60518ad258e4c28bbf147a24fc4c989fa8183410c060848917ad030682180c110d72edc274886a900b272c4ae474980c210d2386c489100917a634686f70e21030632d80c08567098c4b140c18182410c24482b30e92285c2a085e90bea3b0c816828f0b461c344b74a17891224f44ee85e88e932f9c4b942b38912262c52a894b18f2089414790711fc626b20d2ca551296272c50440c18566410c0d28a170182)) (q (ReplayFast.packedGroup 6 0x3a2a72eca151cba25ac49d89dd1449397619c87b107523972759c9851d6327444d44ea59a3e25ca74cc7c50e813a4e87386af0546278a10bc9cf079e07dc10b88f297a70b345e94e7b820a1aac1698eb89cef27744b54e5d936e0f3c0fb821711bd33ae339870a86fb0cfc675837c9c7f00c46714bfd892e2ff46c7499b8df23aa436c83a9133538d6112832d055d38ae1a38ce29c2b01747dc4e13a11219a2705c225081621624e5c48d1395382620785650ebe04c410f835c9bdf07dc8924de58b76377e8448dde9afb16ec2fa86831af9378609d8ba09bbf16ec6becd7d0e2d374e1ff86129b8f1a0c4f14dbf8dea1c526c8c225055d362638a86d1069931868688ce297fb055405881c293ff0354422881f0b6213040e049fb844a279e1a586d50c21278e2fa86688bfb17f46714993844a0d2a4b3c48d095d202e20691b48bf704ec87f4425837e070404dc05702d500a6014809b133a109419c8e910bf619dc4b386248bf7026c19c87b1074a0bac671880b208617ec6d183c692cf10846e9480b877a44cc06d880b12c73de42d8488f81d614d210bc39720f9026e32e809a81cf13cc24f409b81360ce410b8dbf01cd21be1d487b0834f34348da848907fe132a073c42501ce2854073888f145a069c4fd911b13c5069e073809b067227f42468d3f034e264a073c42501ce28ac5078a2510de12344fa486f96c226bc510864f1451039e0738a3713da446c50240e78136259c51d833912c627844fb840901aa1bbc43780e70abe14fc67686ed0dfe28d24b3c09b12ce27c488d8a0892cf16ec4b3911b136617840fb917911b20e2c4c8496793ae12344b389af0c9e27aa4b3cb6113dd25960fb85e092c70574126835c92c3016c0e1495b8a0e413a438c68318e121161d29079074121063408bd68bfb007c0188dce89630a9c259448b85f60bdc3a943b585c20e7a17fc2fd0d061aba014c0290136196c2fe897d208616dc438899d1b12256c17f8db71412142c0e08553013216cc24484b085ff26444d688411266211428586830bc61c5c38886b1039a1b3417f83b50916199a4adca6113563aa42f486f90752296438883a3074219fc10986eb0dca193443cc7fb0b6521c65238a49134236dc525486d8d061c422fec0290136410c6d185fd2266034c06c879d878e0c9a2fec33f19c617ee2a98703134d1686279849c8a8b16dc2d845438a163542297c33f0e060e94109829387223ad20d3c64f1491050610387270f3a0a4a04dc65d0052256c4b28029084a279c0d3852f13c2266451b886d10e224f44fb8a3b0812141c196855f0aca12d42ef84af0da6150c2a281410136137c2df834b04420a9c39386690d263bf2297c9ff0a5e446c4f890e513d914be5028a091322343437c85bb065a16843318710834f10944f381ad134227f44f28a4b10fa21e46e58a2d148e14bc19684090df2397c36c848d0966371c0ea85fd0bf6010c09a81a70eea1caa4adc95b145e25ca4adc42512b6257c4b3848d12c2193c4b14965805225924cfc13b11a114be4fe8dcb145a14bc5234965884a279c19f899f1fc6338c00f8035053a10c44b286711bca28be2a09119037d27fe634902b1412123452f499f93fa27945168a47091a10244c9864f133d279e5078a15144a27d42468d0d1455227e3778c60911f28bc8da89ff0812279a073c6050c063642014c65d1b7e3a6c377867720a2361c01490430aa6405c2eb85b30a76122424b8bfd01ce0eec32980ef110e227c4d7888e805336fc2128de100520ffc0df842b82621592014c6770dde41446c3842b1d36267431280291d220a0413e86eb1b1e0f6c1dd83bd01de124c6ef4de18ca637825fec67701622ff2215c677004202c42158cba9bcb28ec51b89e114721a0c8884de1944228545078a2b144a1bdc34685bb0e21377e6ef84cf07fa02ac7b34ddf9d66132c24980ee9bab114451f4dd38aa616cc83981c081cf0e841d18023068a039a6e7c16b037d372e51685411429371e2b18a149b7f3e046dec65b0e3d368e06e881e9b0f024c04b80d301c2438a011c0231b313266013821d053a03ba073cda31b2103560168ce28053035401440c181823dd2014c0e7005214ec26542358c0a08d43124425884a05840df4425993210942a686170b6613cc6c34425884a32642138b89084a3264213864f12ba26144c589731aa6260a6ddc5f90d0219a264cc4251932153430b856d0b6e05842bb89a719c60cfc32d8989130a262c6d3cdb7129d3266212854b0ada058432d8b890cb6152c2b68161084a369c64c8cc5131226144b9898b129e36e62dd8db78d06363637c87109933152c2b6815f1b1a008c64c4da7884a152c2b6816112f132662a5856d02be05443028603193239ec07185d91bb9368e072829e971326144b9895d091a2e226ccc3a1074602546c74d93812a0e8a6c8cd8f19c5267e4cf8a2c9b1f0d141a380369b1b19dc3018c99012632ea646ce8d093e32342c34bef97de20b265dccbb099d1096212854d0b66185c2798d870ada15dc4d38ce306563a926c4ca5d221a28126c3c4271a4f0fbc24e4c5b891a34324d3c6ef068a1814376499f949227f44f2848d1e9d15262468b60884b316c4d385491476109421383ff14be28244f8848d106515262a48a3b133e297c504848d14c244a42a58a5b0ada) (q (ReplayFast.packedGroup 6 0xcd42e145c18ffa17044128157070e0cfc19586eb10d624cc49e894b0b761be44078c5b1271203e670886d12911ff61c383390b8225cc412815713161ff45c4895d091a203a3fecce11afa26222e0c82502ae0e1c19f8339068e0d14370832b0dd6185c2d985b70baa1ff40af85c1091243d4435882d006e162c24b8937107224e2435c5f510d51706244894f131617042c5895d10722562412c157070e0cac3758825069a04c4632856c904b0e1c0ab83350b1a0ce44b9887d13150cd686d833f068e0d1437586170b66175c0df879d02be039406c8037092e0cd23fec56d038612fc41243878ffa0e1c4a086f58dea055a4cac6ff0dda17b630385ec9037323c40d8995006d1a46378854d18c21c0c348484f883615b23fec38712f20e1c0ab8a4702c20d7410f85f50a961ff23c0c7d50f0120be1c68b9487bb0e3438d83dc804f154c82183a119c616cc2eb85d5004e00d424e8e9b109d1a4634890428deb152c4cd4387870e055c37a86f10a9620bc2dd83a118c20ea46df499b844a207a43ec5bb12aa259445b482f9316152c40f82251295207e1a8834b02621b543fecdd30ad91bd60ab83870dea03544b9893d146e08943fe8a2713311ff62fa854b18a51bd60ab86f10ffa1bd40ab854b0de20e944228c61051e368c37f8617146a28dc402c68d13c51ff62a5870318c11bd60df815702b20e841d48ea68d23175c422438782ae05840dcce9106b9035606a8690818319cc29280c1099616dc24485a282af00a40ab8a551482286c52781b90dd60cac19f89a30df20abc51985411a1a3d346f242af9346293c2d785b70bd236dc526865714a106e601481571436293c5208a55037227241578a330a820e1c4bf8d0d1bca198c4ed85fd92fa268a1c3c37d1dae268a157c1570052295452081b91392220c34841b9949e220c6768a4d037228cc2dd8c5b1bca0e948bc8a010cfe1a0c10989a314a20e847488ce30e020f14339801f006a086c32684511f3a32640558cba837321fc1d083a519c600d482185531b4617542d985fd2149055e0dc894102ae25e411290e7148d06e60ab838703720abc4a58931128e17d437a86eb0dc21b94374833f12661ff449e854113b51ff64a3882f129616bc2d985b7091226bc4a28ebf064e0e8c17682131b6e19344a48cdb0ff51bd64a586f5127a16ec4be83a11d7e24ca37ac82f0d230e947488ce304260e9410d803507420ef482185530baa16cc64c85fd9d361272157c1b9070e055c157833f0dc20cac37585fd132626144a785f50df21a444b986938a821b62348c9850b5e16cc2db84890b8220122fec32b1326262a17dc39920a50abe0dc838702ae0abc17d85fd146e16ec4be83a11d7e26a22fec97d05f606b42fe869319de089442c8411080e10342fa902d0cd21ff415586830d2203dc05087410e961dbc3e287d5091e145c2dd8c690bc63c841a845fd929e25cc2dd85459d7e0e8217dc98b1476089487888f720e226b484283b9071e0a3c1ed82f505550abe4be83a1074a0ea414782fb0a8a26144d48225055d15161d2828f07420ea42fe8d91205a1b4424485450e2917f61d2821319c63a4406a85fd0382205c7bb45fd92fa253c1d2821b07420ef474d8c99092a16cc2d886df0b6e170666d8db713110bee4c58e35135906e60dc82fb1296251c4178935127a16ec62d8de5127219fc3469179128a1bfc499833f07420e947488ce3078a084c10d8e9b0c9a114464c42fb83720e1c0ab82fb06560cfc2978eb31d4a15042fa86d91a1a379437c86651b22253a297c98b13a226b217dc38702ae06e417d8985146e43c44e888f30a5e26a217dc38702ae06e417d86930b820e1c0ab81b905f603541d28e9119c6084c2fe469398b61d7c11289728bfb17d41d2828f0cd219fc1d083a9043633b474d85fd078a326440f85bb0e2a1bd43688d910d26284a40fcdd514691a4e228864c8bfb0e941478ea50a8216ec0e0899b01321ff44a742fb93ba262a0dcc1570b860e940dc828f128e0bec81645c38dd60cfc1a385af0b66437c2ea85d70f3a039406c842517fa12740108335817607020dcc1570bfa0e9410981b9130a27444d482938e060a4a0dcc3a5051e0e841d4838702ae00a419a81b9208606fc2db81310b82103c38a86cf0ac517064ee895c8373055c06a83a1074a338c10d82131d223a6c0dc83c5202e32620dcc0d5108a27fc40f85b1130e06e438f433598f20bee2448f7682af0ce47458157148e17d44a08a4b06720e1c4e18e5d145a372c67682fb034e2682199c67309a10bee43e86f9075e45e463886d90b820f341e785c30d260ccc19a82fb22ca0d94766818b0ac1397619c8e911cfa0e2419c80d5108a207c8214157842e055a694c6831d25085e19c8e8a82af055c19c81a79d220e2473e41579cba055c4a5893d1a5224d20abc3871cba1bcc0ab89ad135226644e58d7d132226ac3398fc5034d055e19c815714be273c1d7821682af1ec472e83a9147a0ce41ae813102ae3a9c37c8eb5079e1c540fb8ef38b76238275ad0d913793a9e47b8ea713a9397619c80d50f620e9442283a9051e207c2d88489205a085a1c3c93b1cba3ad44b589d1144e265a157c6f9065a0abc38a828f0b6e20421bec3b9070e1c0c1be4ef18df2203276bc5bb0f623afe1d48ea89d6b0ce472e8e8b9d22) (ReplayFast.packedGroup 6 0x10fc3ef4f4f8062059204fc03b013d382e0e5818f1c153cd679a83029da30b447684cfd839a33f27a2c2db0fbd3d0e1f584dd08853d0601d807e9e57035c07585369e4f13a46934f17813a22c248fc01d123d27163b8877a8f37081c151879a923f00cc21949078c4e081412d47b78f6e1d2a453c91f114e07dc483492580a205aa486c00f118f005479b48ad915a271446381f1121922b6456892503de23b2456c1f703ea22b278ac3ef0b413c4e38382c29e0f45741464f018cea0b0a77cc5af0b6613cc1f787671b313bde07e918b01013bd6030824e9daf203c0b54ebf8dce16bc2d983fb0b413ad6279849a9bab17d46ea86109d6701845174eb1897641da753c3a10dc20e8c04a870b0cf60c9a752c29900513a2e0828f5c9cef019c7a047ab820a0c1428b87d50f5539760ec8ba29c7f025417480ee9c6b13741f584409c4704640e481a89c3f03f40404e138dd60e826a4c4e5040a3522705c0fb03f23c1c03f4e098dd21b8c1c04de997b218b46014de5a13e02026eac9e3043e0a3c1614dd38cf2034431241478086051a5b2c2d316c92ea60c58ba89b9702d480a4dbf8e3a17ba6c8c67720b91ad60f086b484ab03dc12a47af81ea1eba6bec06923b135263168ef900f1351e22e804100fd2dbe3c9873b00fa001c12d436d831e2dbc22d8e830fd2004c002836c9a7f02348db49bb93760f4218dc31b061603ba694c05f1d2a059a68fc0510111343614c83a299e303a407586a29933024c04b84ce991f025c2d94c8d88723e942654c7983060e02011c09501ba037c7f2802298d309bc1c2437f8dd21b8c1bf4c5b8ee21cda629c5410ac52ff609481c297f3017c0b5424d8aaa0ff20a7c24d029d2dce8bf8bb3230a2dca20fc41f0a9e15b24abc6ff12ad2fae04a83a4945f025c5174b958bb22e360f083a0971320e45c3c553227d223e06b888e96af011c5ab4b7f86720d6a517c3ef006d206e38a8ea91035284e1d490628d4f0bcc35349ff89ee114a4e5c6f920bd260619b913e92f7125c265497797f2387c22c8e2292a337a45d9493f8aae04ba11dc55b0b5e16842d9414f84760cf40a747018e0220e4376414f829e0d6a444c56f0aee084219ec33b067a00da41cc341107121f602d8f8c90d70dbc3764839868600da418c4ed0a6920b60358cf0904b1c0c2ab83430dd9206e37b89a48ea301b43a8480f824e04a4376479d8ba606142c3476787763f7a397c4cd0ece124c73c46919a922e3422d8d468b870a3c2e1466d8d561cba32ac9b1081626ca2e1c4890cd9170606c80d7078d14be4a28225130514a62538b7e804f009c258c58900510cd601483138e3a0ee441840278052009c37586e1068e0ce4294871919d61c2c19a84b1062626042978a05111228da297c6550b1e170a1c3c40f070d0c4e2d991bd062512c6014893b144a27d44b5858f1c16277a189d0db0b5e173c2e6842520760c4a19ac0290dc21c64675833f06720cd4258852f0b8217d432a85410d22252c4ed89328d2346d420789d11321195649e895113ed170675889468a5314a4013452f92ba261449889cb12e514a6014837d067e0ce42588529145e347a294c985131224c4694852e896324ec4b589d1132d0cd619f86eb005216bc2d985cf012e1e7406c9132804f00a4013837d096214a451b8541066914a601384b100520df4294802906fa17042e1c8891016275a294c5290b82222467686591405170649e89f70ebe089470489728963009c014893b13ea28941be8a0f091a17d42e089df081619b425888588b830df4507848d145634fc7618a290d1a1954510437d8b96410a060cf150a31009e01380c0837325241128988834f1a0c06ac28f13c503060148e3f0b221092013c02701aa00a437980c1144a28dc0dc85230b81030601386f319b6030401480d506fa1bcc66d81a70a821c7486e81b9098e2e1a0dcc0290e3a17bc2b7857718c1069e51d8a391332069c29181b8834f1c742f785b71b6d030649d86911455009e01480270b86030451b91b5081a163c4f640c18b86009c01481a70e3219cc86e880f0a82206c8da83ff081a030449b481b804e170c0d380290ce61c6486e880f0a8246d44ee83ff081a03044ac480f927a25cc112880f17d627820d3c5c3034e252c89c893719da19644a241a7804e170c0d38a2f0b86009c4b982251036203c4f0481b881a1852407c58f005106e689c89e0834f069c0dc47fd9d220d620dcc7fd0a82158409881b88ffb28ec695899914721bd637c907a8b87170c51546919a5228a22e1ca25127600a46948a290e3219cc86e8e768b83202c4f64529947622245044387881a275a19aca2512ea28120abc5290a3a03ba014c38700522904014838702ae293a157c5f90cd1055e014838702ae295419a85c10dd60cfc4d182af146616ec62d8a0119c236dc52842af870e00a41578a548b830cd41c3802914aa055c06a8a330b76316c5008ce1074a294414786831c250cd61c3802914aa27242e0833f13461be41d78335101a28ca2e0c3870052272452a81570de221fc4418e3f0d2228cc2dd8c5b140233b48bc854b149a206c4d143878b820e1c19c85c312ee24fc19f897a8b8717041c3833912f21bac0ab8941065621aa2e0c5c30b821bd44a345c38b820e1c19c898481cf039c64643138e360c4c1f143358672)))) (q (q (ReplayFast.packedGroup 6 0x39b435480eb01d246028cad0df187601ac3f78c4b231e30cc61b810309ae30d404681c703ba310c16d8efd1df6035c8ca819901120154622919b88ae3f628cac7ef1896135c8c78c33186a02340e390df187601ac61b810303ba310c16d8efd1df6077c62680eb01d2115473686a9088e2d6431386a5189d463e3f78c4b186e135c081836d22ed46367b5853a850b0a145a651818c4e1a927fcc4e3231a311a3f7d1771ff2310c0ee8c371866428c3f790a99d061fa23f7cff918860784626918b03ba30cc8518c3701f61fbc8548c47231a30d404690df187601ac0e3873b1e5e30e48c08752a31b139c26f8c4f200a31228c0d0df18760b3c8c650a99ff2310c61a808d186e03ec0f08c4d03ba30cc851918b21be30ec0e384e316ee20b47418c3f0e763cbc8ca47ef88aa11dc62280410fde2dda7fccff90e5140161fa850e9ff3463c7fc8c33186e03ec61a808d03be31340e380eb01ae0f2c8c081ff0bb6401486f8c3b05b601ac0e386a90d72218c62790a90f4146068c78ff9186630dc07d8c35011a077c62690df18760b6c03581c70ef21dfc3ef8b6f09c6189c8c08c46a31f3fe46198c3701f630d404681df189a437c61d82db09fe01ac0e38fdf188215f462384e30fbe1e841438c3f0d5a218a7fccff9031e30da7fcd0df18760d8c16d8c3701f622147fc918ea32b09f461c518f9872463613e8c3e9d933b24041518b83ba461661b818f18651fce86f8c3b038e077c0f08c3318861fcc61b518189be31248bfc46b087145f607e91769dbf077461b8edf1865442e8858c42a2ef3d245a64fdf986e31047ef917384ea30ea7efd15f031e30cc2be8c4701f6071c03381dd18860b7c61a808d1dfa1e4477d91731fbe11228b9c62d22e315f46234edf9dbe30d28b7c26f18813d2e26a83e909211f6e1398c3e8e5330fc34dc2871881097e62786ab09b6041431382cb0afa30cc03481d7001630ec1748c3d219e1f6c34d870f22ad002e0eb806906c6002c77e87290f22004412f400b801600347a5516b811e082c8b2515f89ca139c62391578aea31328a9d14d03fd43960888c4b09ae13648728c46a29f0f4c42d514d8312063c0c38c32a16f0b3485b4e6d89b239b2134cc4104d230e2874d0e91871452e008825aa293073416887dea283023c16b8efc9d8f09647638082a1330fcc84c513f98820dd4619513d859e135c036810501b613ec27a8c4d1892024461b81cf1dfa3bec71a8457188a06840915139854630f289ac01104b144ae07f8080a24730fc142c285188144661518304a22f0dd4620511189ca111a886c1991cc516ae27985aaa2170dc46204c2b811e30aa87cc579186543b687a90eca1ef005403c41a18342310287ac10505ba116c40a4f27896e3c9a14ac2a3052943b65a690e984fe3102872c58518993ffe001800d1ffd438e1348c40a1c330ec86fc2751881434e0cd8c40a1a330dc0e48c34a19701e46234f498516310279ec5851052313429d84e70e1e076c7a442bb857621f2791cf3d1e4642b2864c63f21d94176233850e993b19d418c905c98b3316464e50c78af615c437650c395ea2bbc2568a8a9e0b03ec78250c1936e242c09f8954a17f30a44d650b9a38a3002854c4e70fbd3f4e02d86ef0de23f4a0b6c05f02d93f4e1f78fd2a117422c1634f9983a23e623a6c2050e993ec602d8fb0a14f3b346be80130881427e2ec896301dd42760878d1ea13700d421a50978bf243e2849c09d027e06ea847c677211d4246246902ca11f109c64c49698cf225a27f0c093012a3f82845c01b005a0c64127496381c2037404b89629a7b36a40c78d3c87a307d41e844218cee361c2108c989fc702547f14d61a37e31f264fcd61193d42260ce8166a0fb06c40fd50798ad610d283bc3eb20cf13742245065812a41ba7accf5916bd3e9621c8fa50999034621380d11b21417e24a85cd0b59308e33c842d1845181630282391b21417611e82c286630cc4099834ca0b31bbc36e86db0cc209cc3264f1b91d6142c46c47e39e361f8a826d04d12d532f637886f3131232f4514505588b62bc2829c6ef04c61982828c64d0cc1413e26b8750a09b103c4ae504781fe03f458c503d86360f827adcf5b1c6940c635c8b3aa05712ec08584e90a6d408e0828302a0330b741678b1ca02f08147f6c2cf04b53f7e00a825a9faf0a0453a4fd3897e10da7e7c4c520493f2e0eb8ba29a8f03fc6a34fbd924604fc50a4fb78dde1bc4384801b005e024c06980e121be10d465d85349f631bbc3788f8a9f5722dc11288ee9f2f246409d8900997b04ec47a484b858632f44254f9181520b227c7c5f50241375617a8dd48b570fe42d584a29f1b0a6c1d24f89803e3ef27c3c0fd1e5d34560e881c903aa34527bfc0671efd2ef607e8bbc9f070cbc1a64bbd820204145de4f7f80d201b45c74b8383a207245c141fd8bba07f2609c47b18253de603380fd059a1d4a7b1c3cb05a23d8a79acf351e5d3dd602c90749edf1a0c3344f5f89f63d5a62ccf6f1ebe31622fbc6bb0f111016154801500121e3c3a1873104aa08b42fb84050c1d04a609485ae9edf06d462c425d85b6097240ac4e510293da607980809ecf0e341ed4c9f988e32b40d88c9e98b3319c0d78c589ebf06cc6ae4f5d807e01fa7abc2f30d451e9e3bf87a69ea31bc4733443f80da) (ReplayFast.packedGroup 6 0x30ec1678f49169a45f40d090f505d2116c26b8c4f0e46189c76f8c3d012a0bb4077807118663a8478180910fea2eec6244ea183ae3a846214443888630ca750ca8503b231347da86b71d413c0e0338f529dbf437c61d808f09ae3d245a6845b0e520b3c8be806721a23d4a76dc2cd22313b2e25b85369d7b116c8954d7da29a30da3c5c205007e44ac116878b0e792fee0c481868e4f0b4c77e469b89ae115c7d342e9988e30ec1748c3917f6313c87a917685d30b3c0368edf09a643b462784f509f63124626809107d61c9c76d8079034207646198f49169a38d43e087c31d8a1cfc04182e903121a6a5fdc2cf09ea312427d8c4d0e4e024476f84d3227a2d3401f8e7716bf073c61b493f831e44fa3c3c0f101011a6e1b0818685cf1a6c61f8c410f0e09d461d8281021e2d3461c80d9186e1ae427782e70d4224fc62346a18c821a8249fd181127d21ae0cd81870ae615fc435493f840a0b3c8be80790342096c76e87351e5e063c8a68c3306e6310c0e6872c85cf0b9c62680c521f11e1e62091730d3630fc620828b05022d3461c82cf186e45f435c84ef090214ec2f38c4d05ce1e1c619918b1dc91e1e35c84ef00d601e40d08a850336061c49f836f0ae630f48648786927f023c03c81a10af2061c626836105ce073c75e490d87da41723edc3eb08911ef60e790c48bb30f2c0ff42e789c6311c2368ff8819f04446be40c5986e2d340c780c5019a033c17380730f7a30ec61f8c410bb2310c8a783611d95176606280cd00e6474c61d42e78fb606842ec82e71ec91f6e03c802d003600bc04b8c4909ba311c320846d22b51ef60c780c5019a01e40d0807318761f9c442801706c2310c041885b0e760f243bf90a3186a454c2ed87bc8bb330dc5a68c3f05e2134c0d087db1876243449f85d9205e190c35245d986c230dc5a680cd09a606842ec859d214630d41c18f24927f310c1e58b4d031e031406790e31872190c79a8e532271243661b8b4d0bce428c3de8c348fb70bc40c780c5019a033c03c81a10fce22141b08c4310b60f248518c350f7a176c81791531f6a1dfc3138b6e8f7b03343c1859d07061fa2178c2f105e630ec4428c428f3718b4396d029121a112203cc02b004a01e4019801d1b1e24fa2c0c3c910b511ce0e58c36874f310c8528c3c85d302040038258850b45bc61d426789ee13c4626859f189101e61338079189e0bb4179812b074d01e61338079187e0b841718c3d18760ba43c782850c4e2fea142c2e90f1e099c03c8c3f05c630ec1708c3d0416432c1338079187e0b8c61d806b088630d4046828505d216043a78edf189603b4019846d08a50ba661a826700f230fc1708c3d05c630ec105844301da0a1408a80331e061dc414b81ab0cca442a03cc0791876099c1778c4305d230f423983cb186d11ce8be879b04d101e68be844304ce03b461a808d006615e462684e700f22d343de8c470e5a189c23984528e5b45f439647bda2fa18b4396cc3121d101e6221806b186a02341428efd1df61d54762872d188e18b45af80788e5b110c61a808d050a099c076812d025600cc542872d08aa3a02396c7bd1cee189c02091a0888730d40ea912284cf45c43ed8c4f005600940d0844301de03c41338c3b186a0234142862d09ca30dc0e490290e592d7e00a84488fb7110c3ed8c43025a04ac54290c90d4d231e77d8e348887110c7a48b4d01fa1ca2221d0d109a6099c61d806b186a0234142801d0ea61d5477e87751d8a3bec4638c4f16be13c42748c47189618b487b84d301b6110c3f28455169a06640444b5f986a023414284d304ce30ec03587530eea04546248b5f224715e462648c7822a13ec27a88c71899442e2ce84a31891231e5af8c488fb704ac82b472d918e11222c0c12b09ce13946268581188d099e88b812d025600c41338a850dfe18f4376428585961cb46278031050a1f6c32182668fb70a148b78c3f05a2442a396c28505a61f6a393c45b22ed0a161658025005600c40d08c3b05ba0b3c16a8c4f187e30f414280ef053e0c7c809428598760b7462784f5189213e462383eb09f6313401282cf187e03240638115006600740158d8f186a2d7c3b9872d18720814393803f05093d662db8f09186a04542be8c4708b6448c6248f591c69448e7848033224630fc5bc8c4f05ba09bc61d512385a62de46274e6d839e39b27efc4db05be3bf2785c4e50c5a110a764c515094a39a42e2c59d0b8935f61738f0a8fdf35f422041a1a2ee068422a87ef18963b7c8c78c4721be30ec075845d188a3fcc2ba86410afa31346278c331ff23f7c16e8d3f186906863f78c4b03421364626918f0fe715d462341a18fe62d340d087f3169a463c62384710fde312c76f8ec92316437c61d81c701ae014c61c8c3122451fce3f9918b811a30d23f9cc370fde312c76f8ec921be30ec0e387f30f7a313416d82cf0bba310c8c580830e761dfc1e681fe9dbf03fc8bb4ec9a2ee189c8c78c47038e03ac764919d08a610e41f68c49188a02448ca4ec9a1be30ec16d82571886462c7648edea3433fcc622519da31e11bc6235195808239da8c7d0df1876463c61981dd18860b6c3f78c4b186e040c8ca8b4d08b6135c391862d189e1fbc625918f186630dc0818c35011a071c86f8c3b00d6077462182db03be31348ca8b4d08b6)) (q (ReplayFast.packedGroup 6 0x312e341868714ad312652d8a610d02297a623cd3d17fd31166da8d45031e302a202c08b00ce03cc8e34229840a01ac154804501161e3c20287430e621c943ca83310451310e272862d1e8d31062fc868d0c6530fe2eb85ae987b02741584c3b8d0e1ab261cc56b12bd30de02f9078986b017c2b58e9502d530ce6ca8d25031e2f62615c3b9067e416a3dbc04708261edc0504bfb88fa10ba5ddc4fb0d452dbe240853296bf19645e646a789f61a9a1b6c4d706d92d660e581fa969b16446454a858b06182c74f801f02c9257e02f8c8b086924fe00f803102cd244e1ab90b0872b0e541ac48fb894e177a3f9c4590fe5225626f90b28ff33af426b91968feb070402b81be8fe7407471a47c980ce0b3c77147b59eda1a9c1cf479f8cea40e23cdc05711291dde0df90bd03811da62e785ae8ea3011c07a81b1215e06a2394c19d21391c9e33990608e4719d411f8c728bef10a42b645858cf60b222c1c03300420592239c473122604dc4af4473827204ec47d444b925a04dc4c444458e3a0f7a221c08b059a0a9475c43a78cea19ec29b42f18d021ab2174c6790c490b9e1ff84891b950b5616483ff043e2162142c67b005109a626584cf021602da12ec4d903b61f7a105c1010e4d06ae0da8f6283430d8c3f6876904b903360288ff48013136407c84a90b3e06a43bb87750f921d1c24780090141031625d9075004220fa03cc1031fe1005602d8a2e801b12fc86b4005a1c2310400282cf050e30fa002c1a11e920a14006811300f2312461b820b188e00546198b4d035630ec00287350ec63b7423684390c4e452c3f44079802a30cc7a484e109be0312002cc37035630ec00a8c331e922d340c78285001a044c06681a10416311c078807d00f200146228e650c4e42a45b741ab84d200546198f49169a063c1428c3f001a03c479787350f320b540d58c3c85ab03340d0820b188e19247294285834200340888285189503360d08361019a30ec1428015186600347a48b4d1896044461b87e7187d03361b080cd002a30cc00680f11e922d348718c39186e063c8b48f2e850b082c62384d922ad082e00a8c331e92135c27284e31896031662780c5189906ae10390b6834306ac8c580151866003461b81cb01e23d245a68067190901e67a48b4d008200340788f49169a01e40d08d7d00f906ae7a48b4d230a005600680f11e922d340338079034200540888c4b186e06ac3dc82850416453449f8c4118760dcc2be8c43188e073416d845b0ff10a1600690e50029097e2ee85c884170054142917103561ee40068015186e044462580f11e922d3422d84d716b238d42238c4f1892189c2fb8c3d05aa1d440e79122835700541428735001a005461b8111189603c47a48b4d0afa15e46238c4d08b6135c0e780830416062416d8c411eb2310a00ad171187e097c61d82cf05ce1cd43dc8edd03560ba43cd825b002a1112174cf49022600320d5c2e70e6a30fc12f8c3b059e3d245a6845b18961e6c2bc81ab18990b9e61f825f1876448c16784e316be082e00680f11e922d34033872d0f36312c22d820a84bf01e40d090d3222e061a105cf5300063af20d5c4e30f7200340788f49169a019c224800f16be1f7a006c00d05d2311c22182e922e100361738c4b05e20ba462380750e52437c61d82cf1e922d348be80790342082c61e81ab188a010422e836f1cee3ffc39a8091001a189c76e8c49087209642788361214a310c1b18c330b26061a0d5c20b187a02541738c4b05e20ba462380750e52437c61d82cf1e922d348be806703420fb40d58efd0122312427890a501de310c176825f05d2311c0488c4904cf13c47f941ab841630f404a82e718960ba462380750e5206841d381ab08a642940778c4305da097a0d5c7911e922d34033872922fa0bc486f8c3b059e0ba462384f1189202443a7877109ee313486287a105ce312c27c8c4f0d560c1c1e480ed0342112c62183c706c2096461a801104ce06aa225c72921be30ec167917d1e922d3403382e9188e13c462484f7189a43143d082e7189613e462786ab10c630da105c2e718960bc41748c470e52437c61d82cf1e922d348be8067011e082c61590cf1dfa189c3cf873906de31141f683a708724564624916d189d0e9e7a48b4d05ce312c39c836f188a0ba42328c4686df010422e912a85cf0b9c1748c4708e60dbc624809105d2311c27582f100ea1ca486f8c3b059e45f40d085831856112c1d345838e52437c61d82cf22fa0dbc62480911e922d3403382f105d2311c3138e65188a01042be91851dc5112e178872921be30ec1678f49169a45f4033807903423cdc774800706c20d8c7718bfb18650dbe1748c4722fe0ba462386270896313c2c28c4305d2311c178872922fa437c61d82cf001630cc2c183f509d63d245a68a851d020dbc5b787b51e790dbe03c81a10312061c1b78c408b0b0ba462384eb05e201d439490df187645f40d090a5187a11b421c862722d611ce2be84438aea30cc0ec8c4c85e3110c61982e9188e01d43948f49169a06848af8c4f08e6313426c84df1896312477682f1186d11ce17487f288870ba46238585189a1364273872318950ba6174844308e60ba23cdc62d0e470b9c62742e98e52437c61d82cf22fa0ba462784e50f350ba617482e718950ba621d872921be) (q (ReplayFast.packedGroup 6 0x265200ac01700292ff600b909897df005c75940cf802e033a5e6c01720791c0600b8700978f005c8254bb1802e427a5c4c0171ec10c6e00b831a96d7005c77c4a2f802e28ba5afc0171711053e00b814e8ecf005c3b3433d802e0cf20abc01702ad20e600b88389373005c6c74981802e366244cc01721490c7e00b831e910f005c7ed487f802e3f72077c01701dd148600b8520806f005c01b487b802e395a433c4c3004d21762468ec290af320c87f48539cb2009a1e8c2fd07a1212679585ee90871bcc393483b862a3772410c67b016a0b1a409cdd50d5d204670985b28fff1bac2d9438793be0e1c4f4462b868e0ce40b2451385ea0e641ed43f1851e0ab2039c29b016a01cc1f883f9202901ce00b8bfd006d01c600b88110b5e0a6c2ad406f88b2380200bc01708f62f3200bc017050e005c03989b904fa01c40378d1b178e063c6c5407380e601bc5e689b908aa01c485c851318660eb48ba4513979a01bc32c885700e23112208c3e708250eb61f38d48802f005c2408bcc802f2f3400b83ad107610441c688430c5621fc28991af0cb2221c2f987ff0b16219c883885d1f6630a441047ff90fe196444383ff226118ae32e8bcc8a272f341d6801708220e34421907110751046039806f051a197432c821f10fe420444343ad8cba196443f8887002e0e4c039806f051a087c84042578ce640e20b9c71d07c504e6870835c81cb11646e240e38e323a8203acedd0e6a387a032c4d7088100962ce849a803302440468d00802f2f342c5885313022d7c4438813002e219c098813b10760a048354017802e2f344298849102607dc6234017979a311c43385e510a621244c0801700ea01cc038806f00ca009400c88130ffe038c6cd8d07194a2ebc26b816b01fe0e2442181731ea60eac1e740e390a621244c0807500e2009400c80e31a1e32b40b5838910860d8c1e740e390a6260401280190c561044489816b0712210c12b80e309ae2f343ff81391302005c0378065050e197432f887f1132441c289885d1ea637745f78bb081c7210c429881301c621240728071075a05cc1e38d0a882304e45e68981050e197432f8281194e21fc5f7910721b904e65e68853002e212403a806f004a00642c5858f02ce21ec41081f51026219c09c8b6b195a1974240847b10fe32bc655840708221fe2870c6eb0ad9437e33c9038a08308f48204853802e164c42950dd90ba377605a8584988f163c43d4981930226e65e68593102526060128019031226044dc855d02d6460a4dccbcd0b16219a4c0d183026201c403780731866437442480e501c6219c86f887b03ee34244b285b71bba26e44c08843078e0d8c62350df8b1e2f3286ec58b1799435e0c4859aa17301c403790b892c3017c4b049a784da41424b8c6ef134e25c2869d0d3036606c465750d3800a06bc63747338d323c6439950d18e0a0f8a853ca330b7629023f7c09d0009003e853800f0fdd3e6e2ee8f9aa19f395c2b64d69881e12d26b3c6ed0ab7156c2ac80369a2b05c40e58d1503b2359a6afc4db0d56146a67ec5310d95316e7118c5b215133de0e481d11a1d33d667a81c903a2341a67ad1c919ed2e065c18b9703962e020e9c1d303a2072c0eb8d5e83a733d40e481d31a1533d667e8cf49a0b35a468b81c91a0935a60e881cb1ad1432e0c6840489eb13d424e4809812a20227b9c08d1ee53b660468ed89f37135408187bd1f353b8e07e806705a6139477150b781ae03ac29d50b383c64112858cd8f108942be7428f9ea15300f407d819100f9023e04782cd1df9428e088853a9893312c6244201899a0804265509d816a19ec65d509b84820ba283ec3a91d4541e628682f09ddf06041c890628f1b0954777878ca0bb1804174500f81f2403a82dc093058140be0158164a053060c09748b391661df27cec0610c463e7246dc233047e00da3d3c10106061e9c0ff48b39dd63e7a239c47311b604fc459500f8952135479c4f97a01e3e5c09c813712d5403e46f88ab027e22da225c44b11e93ffe07d85029ff3291452385e9149539ee48f856c9383257409b891092430b6c16b8dea91cf072473d48a99152270449081ef11cd2f065248bc112593fd60a6815b006d0c9e6c983269e9307247a44c418dee31025bcc3fb16f13c960e58f249e0b072c7824f79811e3de2745c4db1d153fc626e91ba9e97129c7a54fcf8e361e7a7d3c4d723353d0633d90dc819b06740664f0181e63d0218ec31d1e013da601d8f689d6313a47584f6589ea2e4a711c1af1c4538fe0398e3e804700bc011472989061ca27acc10b1f9d05ee22b817a9cf7136c73d40238036008a4c0c6f313011e76381879c91fb1c7447e4807900e2e8a756c05d1d593d2607a907c9e8f45742c690729e7b1f0c39f807c9e073bac3c89135201d027e152809e8eab01a40eb87549d9713a476543d787ae1c2a776c2ed206d310e16e8c429dd3076c38790fc9dc3467c71b490982be05442f648c387da3b82454c8a903e207dc48448a99152230a47dc541236a23ec2d14edf85f21a2435746d3881a157c369860e9d431bbc882426584ca087274fc67b20713a563008d909d03062461c4d7d89fe17ba69ec6ef2325321633a8e6698e71bc483045a98cf20c542d44c4f80c2426c1274c4d885e10d402d84cc9897312c52c868d14b9) (ReplayFast.packedGroup 6 0x29344d18a55127e1a3437d8712914b290447789a314aa37bc4e4480593fa244475189b286770ff41cb8281100a162419c833b19c520a6837902d115120160b783fd072e0d4c45c865f0cb60a04145906b06721bcc1d2828f19c600d442280eb1052304c7e288a520de22b445490b1100a229a858c8c51c8a242a837c8271bcf26c44f89125131d229645289e9104f209c072cde708ba039245cc65706a70d4c0b788b913a629844d58c4918e122e61a988b914b6297c83790a5851e36ea84fc9ed13ae12344f05099851e19a273ec29b20dd22e60b783531892426419c8e7d075222e41d7839f134a0a3c1574e7d82de0d4c60b8e7ca13305bc4e78353139a17e44ea898d0df21a0c19c871307520e7c1478f6ea117293c43889a28ed31da407741678ad6059a800c589085d0ed60889001076a0ca270ec9c905fa250a49fc9c913460ebc52a48b9939e0ebc4d4435387fa0a0483583fd04ea05bc1cb83530de6387431d86ff127e1b9c45c8586927f28fc67888448ffb23cc47a868311ed185e49f88aa846315e430b422b97661ff46d540078456001c118505f8cbe166a352c0d901b61a92825c021006a025c653849ea07b1ae42994e5194521a0c5154e479c8e394450d4e7d9892296c4e68c7113492166840885914ad3946204840d1401391e205840d13e923a672888e89c8b07c40f789c2927f23ac0fa88c48ffb11646d643fd927e1ff2073c0e707f92f765ee8bb29c8703a406b83289c3b3e8c1d0470d9d861c343334e03881e28a25b8cc3f16e23dda249c49307f928462378586927f08f473e484d812e024c49f884c93f3284420489f893e7102c20689f29bff19241464d4f8dc60932694c6ff0bda19323fcc0410ff1232e46588d30b762332073c0e700661282606c56b1a51002608c80088c7718ec86348d5981a235422c845d1c8d30367228c0d08b6390a2aac9570aaa00da65dc45d08b63872607c033086921260f08848971f13ac29d48e993de275c28589e491af223c3f548cf84ae10ca464c8cf1192142c46648d5981e115c60842438486025c1f7833c8c87190c146450991ae23a428488d496e31264077469199762f621adc6911a9e2dc45c7433d867a0d6a46bc5070a1a235a65dcdf508b637e25efc05f08692f7665d8db080df01bc5f08bdd08ae2f7a037c06f08ba116c6ff406f80de380a770c03d007600125facbf508ae2fda60ccbe9183e199460c4d4f88ba11646a74c019dc230048b38c06845308141148fec86b7054c1ad50338a0e281a600d19908ae300265dc45d1b55059e02f8c370066059a41ccbc710722d72302c0d1211e109c33b841f1976016400b8605016e036c08584a30a791c0684a85ed0e01053684780d11b2205340ad8bc6a02b034421386050496005a163c09501260b1a7f0c675012a024c84582c49f233f8418f8f9101dd050681a8ec3205a0b640a04325864a1b2a7ccc3ff20d93cd6213906c9b3300d418c88db0cea3662783c23b084939e673c81e29ba73ecc51788dc937f0f9c3fc49959ca60a32471c67904820ba46e982350c06057c4ca48c185860b247298f06914b229447188c1137d37961e291629abf05848344071a22601c267ec71919f9323e0828d5e813f03cc04f41d589b207520aec10302b90db607d836c909f149c199423b806608ea2a7c54f109d2dae6478b6a923b019c6f2444381ee110a3e4c0fd0f91241627c86a0823f047c7cc4833881220ca3fcc45b0ff11fce02087f2904300fc808425f8202452203cc1cf00f107560e7825e80170b6c005400983aa002240ac0fd1e6907f616e881482bb073c0fe414f829e05722e1c8210b86372a452c905114a07dc48e4ff58a1239527eec67518e50c5e33d80ad062d3f6e01080b300be32ea21bc05f086d3d860ab85ee86bf113c32642438486017c1af421d84c20a6c10e4f53862a0e4a351c4ef0d453cae2cf8c5a8e4702bc3914ef98b6616c43758b8c9dd300cc00e89809d67078c2d848b9971a21121acc5411cbd05761ac835f02ba0cf2451c8a311713ab62738ee88ffb0ce43fe435d80ba00da19dc33b06b9359e2db8d66846f1bc411b4e5782d2001271ece831745387e1c688e5862a05ca1e0c33f19d90dee33c8e6682fb0e3c1e0817d06f5229e45381ef03ea2392709c5a103c53806295851f01dd16d62ad85b487bb0ee41ee4dd58a96161a61fc553187d366e378854d0dd9366614d82c282c70f0c1e280ee82a7058c0a94d8f826e07bc6544d67891241126a4c83918f205920a9c153006d346e2e685ad20be36fc24c883e932b054401b42b387720e34159425d85a2097210bc3c101dd05be0b782168aab15544ca4d0b8732166a1c9c39902e505be19c839302dd341e33a89169a0320344f24caf862a3c1c62a4cad862a32ae38e83e098ff1a0c4094b4f8bea27b250fc03f169d15462a6899a84930e6481942378a962652097c12f0bee00da09cc56d027215442a78249046e00da2b3c6f10dda287c2b384ca927f24fc63dcc7f0952129c63d4c7f9c5a12b463f493f990238f42558e2e909321242f784c703810d7649f835c97130c845c44017802e433a404c0171011329e00b8d668ab7005c2ad4971802e25c2652c0171d59236e00b88da9907005c7fa4c47802e42c2484c01712110c9600b83248bdb005c2f64995802e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37341f5817d0f761dc4856417d9e1609cc6ce41558382074c0be818901061cd43b1874d01ca0c840498b89110e134c27b81551ac63e7c6884155862a0e6403b81a302aa0c8405d818901061cd43e287b9064636b46da84a507d63d0c248868113de166401441d38312020c39d877f073206b41e481f91e0a072467d417d83a605f246ac68f092105f60c481ad07920e64187874d064211145d884fb09ee03940be827311a91d360728399031206b41e480eb038e07840ef85750e9a020c39d877f03f236a41e480830e761dfc0fc87350f721ce4033830f06462e1468880191a26343c7ef8f432302345a5c2c3c901061cec3bf81f90e6a1dbc8568d5c82fb05f43a6c0fb01fe36c20bec0830e761ce43bf81f91b520b6c2818d111fce343a072c39903120c541908323012e13cc5c481c703c2077c22281c1001a3ac43a6827d04e605f42c980e491ab235407d80ff1b39235603380830e761ce43bf81f91b2e36746ad8ca11b3d22ce07d80ff1a250396072857511aa22cc6a18d251a8203fc16d904e916722cc6fa8d9506da37e246acdd7007e3892459c363131d039603b857501ca01bc1ad8fff11a91d3614483c9064606b41cc809709e62e240e381e103be11140e08eb104e606245c28b9117161d345cb8b9f17363b0463e877c8e9b22cc7608bb50e9a2eba5c8cbe118222e443a68ba6970b0e6404b84f31712077c1e4832303c211140e08eb104e6062460381ad04fa2f245e18b85173239145d644479fb2111c719862d1be538967138e25137e38a2779cef311ed416e0f088989fef20643b34c69a11a0aaa1fec01b07f9092e1258239006d1dae08b876a86ff1b8c3748c6906fd3b86770807c9feb27ac4f8868d13d93f9e036809109ba3bf2725c2cf1c953eae08082a90f2a07bc1814f759fee2fe2796c093012e133276bc20d02a6093a2e1ceaf21ce0ffc10f85c29d6f46244d64e718cde1c2a735c681102517ae11285ea91db1c747c046bb8d0626b22f5c153129d0afe7ba82bf0bd519162568e710d3513e622d8e2681ef03dc047446789aa129c79642519b6208140a98467121a36d416e82510c4e191412d8edd0e6a15f447642518af636c407f821f02a6019c03b846f0aea10e46d98daf09b20244128857d1a1223b40ec8eb684a3094414682dd1b6a13e435d8e6a91db03fc03b8ad906de3cbc6d5818916e630e42b5805f0c323b5a45fc04100fe351c07d8d9c917723b445d83af117d303e00e8c0e993f03647f34493a35a124c22d8c9e9b1f26c448788d11b1e256278dc06700da300a71cc4e709ca38e26a4c5831a9132860468fde943f287c55f4c799f5622c23f5c7eb0c99317e6fa84e31bf5099614d826498473c6c47a4493a1a635948698c5f19411136226849290f71b9c611887a904b186441245578e0631e21a1c3430aad259e4f5894514b23fd450140bd817a22c23f7c967146902f646c81691f2e02f43f788aaa0833804266485f9c020cca2a1c6830a861abc42f82f50cf60212432c3a510ca3dda819c92b027e2892814ca21027e24a2801c93b027e23e24a9c8dd0912254a7dcc68322290b9e75782e70ccd3eb6056811286f315cc1bc4f9191f204dc458499f933e256263cc34318f1153e2c1854e894345142504f7b928222c40f888f89e6b057c4b0856c9e070d0c092872e9d7b28242078a2a90b30ffc10f885891d323a4524903313dd346e68d803698d731ac898894498d746a489889828e5f098c63540ab8a6219cc055872e9d5b1b0426645578aae40a2042c09501260b12031c08500c539f6370906082b7006c01784351931018e059815b0852018a73dd0e7130930be04a905a816302c46174611a2761842736c14b037d39160818f7a9c073e2448f8014932b06540df45878dfe161c3738275147d021e1cc8087062a0b0c32c899480bb01747dc8164828312240a04d9b84c6182a6ccc40f0ac53476087853696e300bc5b84d1b805a366210ec609043931f61b18c7c84cb182413245679b36159a097c54f025d33f60a98fac99770b7c7564c9d820639b210ec34504392126383884880e702540394473835a11ca63ec2db1e051d460e487508ed3436c68d876893f31a1c88a466d85a619b24f9c9f313f12136600884c8b6b28bc2da4341867e3bba132c34104c915562aa80370dd6113c2c34c138ad606fa5b5c55b16d52fd608682c88fc71f8c7f447a785a20f2c3d3497b855231f24bbc19b0b0d201e0ec8806927f0fcc45648c991c2123446c48b9940228cc2468a4e915b084480148a98cea3e42302cf350c09229e520892703ea2722433c1110a69210e02d856c905325dc65d8bf4816f007c05b47f98b1e19821fec0d30111054e0a983fc870f391c1c345099c06281a1cbc54b0b1639ea1c4c50911910d4e01f8ebc86770f9c3fc41538712054a11ece45216207dc491415386a6196c1a9865f07fa0cec0a983530de6130c19c83972082166a0a9c33b047a41ac1a9867506320b2402b88b902a6210c05c915519f9054e19d823d20d60d4c33a83190592015c0b7833902a602e406b884482a7219c2c5833b1cfa08f4835906510ce054c20d816f07fa0e5c1a98c9d051e19d418c82c90de645747e28f1912f6122474688291a39219e1a983fd072e417a19dc3530cb605bc1a9833b00521bcc45c8867149e) (ReplayFast.packedGroup 6 0xb4c0878bd900ce042c63a803b0116365407880d701a62bf45b6874f0fbe1ce43a187a11e5242a40c48c3305ce3eac65f85730afe060c6e8856b04222ff41aa8bf88a5f10cc61b84a509f715a465f442b822237b4169810f17b2042c63a803b0116365407885750afa37ec61984e7039e3ca21b1cbd91bf21a4422e8ff31be50b9e6ca8bd9186606447d08cbe83bf17d417341c3831a1f8a071cc1b1311034614d803680e7077c4e680731252070c0688a4502a6260c81480e2868341f48b140d18eea03441b18a5b038601cc814892914422fc452b8c4906561b4450e87ba81c73a8c87f80e2848f16246de41c394b6077c4e680731252162452281f51d464494071c3a90b2903464a280731252034451081531306317452681df139a196c52c8c4917ad03460ef89cd128a034417e8a590f82054c4c18073125214bc43f835081a3054c4c1894503be2734039892901a229342978cb481a3038c50181531306222c33b8427046a034410f82471002005a068c0e31406054c4c1894503be27340398929029a03444788131027307bc4dd81ba81c7054c4a281df139a01cc49484a5187a14bc526865d0cb6259a039c0e303be27340398a59128a0bf409c8a4d02a6260c297911f079a0a3c1d48d4a81c701cc52c80e3148a0d0450184fb0a16295c25a87e101321c8c510842b038514e624487e08683054c4c18539068228822e1c5f50b8514e60ef80e300e61c7c74f44fb8272293450186bd0816162c4f5413981c601cc01486790dde077c7be40738f82038c52b8073140604e451080290ebe13ec147902d091212347bb8a3489f7087c683413994ae01cc50180e3005219d40ef89cd1116196c5268723205a0a3c27d884b02c2216409c44fb94b614e451a84fb21660e941d485b7067e206a29cc0e3148a333429c4723891212348778a3480e7038c014865b149a26945108d5f13060c6439191271bba01cc10f881e934b038c01487750683077c4e687bf1bc2215c1d488f106822692071c0e30ee91a0614d802681c7038c1d481df139a296c1d78595a2c62692071c1df139a165451a80e314b2406c4a281bf0fea04c4038834d0da216dc38a8a5a81c70d8c0718945149a089440081be8b2b0d243408a0316c229345218a5906c614bc1a586d50c261af4205859513d5290e3408a4314052d860718a591487295c52d87ef891a331a340c1df139a1a0452c901b128a1efe1e682f520d2290c6ee468186c61c643404539940616ec52b8e5f0d9e203227dc1df14b627341d091630dd626942d783af21d50d8e29c86751fba39f427d8363176d13ee27d87b48a730c6433a8c730e321b2c1b1c4ff0a5a149c51089eb14061024257848914ae40343f741df8f7e077c38d879f1442054c4c182fb0cbe196c47889eb149a10348c842e185320b120efc1531306077c494897d134a440c478839905c22e2c1ed42e1862a1efa0efcb8b0f7e34345c58a590f7e11fc5b080d701d60b845229009140614e42858b8b074625f472982e1148a0e8437589a514b631247028e4906c6355c0ef85af1c9e16ec51a4b6194ae2e5c5cc8a5b171629643df888b148a2d8451a83a10dd620642d785d501dd2e665c58cad0f7d2e5e5c58a590f7e25f44d2888b0912204452b8a35091a280c46e8157148a36e452d4b8b94b625f44d286f907522e2a5c8c3ff0c1d225609b81f103751efe5c88895125225f44d281531306440c3df4b918eea2254814897d21fe26925c5cc4b0e25225644a8774970b0c3c0728f60912b00a444a802912fa26942c885fb11e122ce1c6907e912b1624510487f826e1efa3e0c65b14991efe2c688f08f773074334477582a6260a3a6c3b9071a2f8a340cf81004e2932170ccab0e3a1fd40e08109195a0e8c05d82e11d4d13e6329847e89371bec37b89ac8917188c21742dd920604fc4cb429182a626120d9c1b300860464046806d09ca0b4c3a9874f0eea1d0c0d480a10b3a129424d42718e8e137c04880f50f5e1d4c0fc82210522122c155425187d212ac44a8e99014105f60ce81598ad62fe20aac01f1e9d03961cc832302aa11540be80e504fa09cc1448bdd12a2362c5d982511b290396144857502aa0e64191832108aa05f460080e521b615e444381a30d0241640ac827107ae13240e04271885e052e3298c4881cb0c8c1cc815508aa05f40c481ad0792052c26984f709f6039403380fb04e207340fc8f1d0ef2000c3ef82df0d0109c6072814b09ee0e64191815508aa05f427c8e2881cb0e645ff814b09ee0f241cc80e509f60b740818189035a073476087791e36302c6028271204d0b761cc832302aa11540be8c0684e30b7416f827317b5052e191830f06420e640aa845502fa11145d887f5037e052c06e857504e609c467886819c82302c22d8e3a84e319fc6948c4882fb13b40be8445214505561cc8321064605540be84450b2639ca0bed0db10fd05560be815507320a245d9417d82aa0e640be82890aea300a0e9c6b5038105f60aa8399061e0c8c5dd817d0512302c316827317b105f6191830f073205f45dd8155031206b41e48f430f7e1f043bf8ec503a63b040e582890af22e2a0e9cc071c8209c413d8df922c2376a0bec15501ca0e647fe41558af21d3407281ad02aa03ec07980ff1166372463780931712359427b84fb1b8a)) (q (ReplayFast.packedGroup 6 0x5d4047412980b637dc083809f1bf204a40fc8353856e188c76b41f997b20d4c6e8412987d6027c6fc84d90182465a065c1091bda027c6fc84d9018203c406587350e7e1ee43ea81290a2a323c1f284a509ea37f2065cd95039e04246f6806d013e37e426c80c101e2036c57e80cb0a2a146c64784a50d5237f41068deb011e07e477d8128841b22bc27a87890c7e412a0fcc0db07ce051e6938df28253030404f8df909b21102065cd9500da027c6fc84d901821f3c3e58efb01961fdc03c40cb821237b40838bd9013e37e406d82d31bfa032c24e83e50fca189c3da40cb820e2f6404f81291bf1018604f8df91bf613640a380611bee0fd40658c75020e04245ec8ded05a60d8c6fe87cf09ea1ce4094c4bf0885032e6fd809f1bf2136406587450e961ce43ea83631bda04340fc8bd8819737ec0a380611bee0fd406980cb17b204346f68d9505a60b346fe8deb09ea129474682550ad2374465f8129041a0d72065c0611bee032c04f8df909b2030407881f90e6a1cfc3eb87d51d9107e603b80c108d1018604f8df909b203040fc87cf0f9a1ce43e3874300c237b4084810d18ea2f64234c7751e010186060809f1bf22bf416982cd1bfa37ac25e8c75095209546e8820d0a2237cc0308f6917b211a427d8d948a2314442cf8d6c88d3036c06983ed08d200dc2298e870c96203a25ec10717b237f404f8df9121a110e1b78df283f3030404f8df901e2145425484a718ea37cc0848ded05a607e20a3c09f1bf237ec26c814718ea041c0848ded06c62f646ca809f1bf20304078877500ce1f3c3e5873900f2000c03f43638182027c6fc80f10a36323c35485311bf9051e04f8df91bf6136406080f1011615f4692806903b2051a0fcc90d1bf9051e3ef8e4d0f96167428a84a5095239a46fb40c183f2115404f8df901b6030448686410afa15d41b184391a4a37ec086810718f62f3c0348ded18ea365410d874100f20b347b68dea818307e422a809f1bf203c406d8afd1bfa12f46fd80c11be63fcc1f686270c7615f4692806903b2051c2218ded021231d46ca8c330bba159c65f805f0a5d159e0da8ed3175114be06989b88887034c2218c7500b626e2221c09f1bf237f43558dfb03b201a426d80f1011632ec6f8839d088637aa0a3c09f1bf2136c078810d020e37b463a8d9505a6022c7738146818312f46fd809f1bf2136c078845d17b204340838ded18ea365435584ad0436177406044bd8aea07e622a809f1bf203c43488df5021a041c03684d708ae37b463a8d951be6022c0a387410e8603dc6fe82d30e9e01e435e40f7821a37b4036809f1bf2135c6ca810718ea022c0a3874104be37c43a587d50f8a03c41aa80f71bf607e46fb8ff10b3a1e0c7af85db08571aa473a41f9821a37b46ca810718ea022c12f8df115fa12f46f5842b03f103de0868ded020e31d404f8df91b2a051c1aa874b0faa135c07885dd039e146435480f6897b0e742d590c922a910ae02282cd1dfe35b21aac09f1bf2036c25284a91a4e37da0a3c055043612942548df707de051c218856b197d086e12a81f98506374207bc055020e31d40458d95021a37b404f8df909ae01b407880f71bee0fbc10d8189033a066465f8d25036a045c0a387450e821d1c775825f0efe1fb45bb8df103f20d842c08dfa828f14bc0a386231ba1086e02a810718ea022c6ca810d1bda03c41418dd1008a0aa410d874101461ebc3ca84a5197e06b4606421b87de027c0788afd04be1f7c6f882cd1bd613d43c484bd073a18fc31c86530ace3f5207bc10718ea04346f6809f1bf2135c03680f101b612a41418dd1008a0aa479c82cd172637aa04fc10b021e31d45ec821b1fd20d546fe810f17b236540858c75022237b407880db01b21cdc39c874308561c8c04f8cbf100203dc35c86a081ef11545ec80670076448462f856b00be03dc6f5884b1ba21e1c3ca484b8916188c2528ed70542028a400cbd90076179c2ba912100be1ae45b784a504aa028c6e882a1054a188c76b8dea8d4b24346fa45318c821a92215c42b100237dc29887c090030d546fe842b08d64012298cd9506aa37f439180f1022237b40858c75021e2f6410d809f085611ac39d877f0e6e1d0c39a80670f7a14c40fc8787836235b2298c1111bda0b4465f821b021e2f640858c7505ee0be4280901f13de3a8c6f985650a6215ac4ec409f8e6e1d0c0da81470f5e027c6e882a11dda37aa215cdf50e6a1d8c10d83551bfa10ac62f85791a4a19fe7cf8d6c88571cd43dc84411fb238d41f28df31bee12dc27a421b821e2f64033810b18ea00ec0458d95022237b406b80d315fa0624619819105ce32fc092857d0af237d462f8dfb039e10ac3c387350e721ee412f80f71fb211046f88deb1be60f941bc821b00be00da215c10f17b236546198189032232fc2be8125224215ac0a98bf886ab043c5ec810b18ea00ec07883550cfe37ec2159121100201fc40fc579186520062158df509ca04446f682d3021e2f64033810b18ea022c6ca80f10e6a1c8c3ef47c18aea37ea33fc355022237b4169867f021e2f64033810b18ea00ec0458d9501e2139c0e78b6d1df61ce422391211e52043c3bac57d1865111e5ec8f01186615f42238df486ab36541aa8723839e1af60e58dfb0b2b15e46924355885637d427281111bda) (q (ReplayFast.packedGroup 6 0x27fc6fb8dfb1f3e167c1c1411f82a605b2016c08f00be0fb42188f8b023e00b401584210c9e456a08fc11f011e017c7c5861915fa15ec407411f811e017c7c583ed029e00dc5e3816b1ada003c0008afd019a065c5ec8d251b2a047c052820f218d029639d80fb001e3cbc6e8408f8b16023c6fc815d0b1a02920aec58d011e37e42b58df301ee15740078001119a347c5ec80411a8e1cd439b87630f0a10442098df5002615d4469857d1bf616fc0bb8d2481ef000422b845d1bea03345ec40a58ad637cc00784ad18ea45745ec845d11a1023e0078001014a023c07b858b1f8e20c46fd90450e5244842c688ca81ef029400084e90b1614d2047c477014a2bf404740c185521f8a052c4a50aba15ac6f9872917b2000457e8d9501f6030405280f7224105661f584dd232e3c0207bc4eb22f5030607d8041001e01fc39a87370ec61e1420884131bea004c2be87e91a490296020800f08aa11ac03f8df50e6e1e14208409f8cb614ca047cfc50a65003e0078d9480c304940ac405385da0a7a007c1890002003c5ec80531a4a062c65f80511f99014e0078bd9031200040308053003a3f32029c4870af237ec65f8001024637cc0258d6d035e2bf4029915d1ba231d407a82511bee0a246f68f630f2a37c43a081dd030e15f41bc8df518be2de40368f7305a637f2030c1250312003c5ec80510002054c87d8924801f01dc619857d001d01160a98168801f01dc40f8c5f1bea064465f8c33024a03ec0c4815302b237cc8908041203a3f62000c0d301ae01843728d95000231d40838bd9008a06b4007818903220b9c65f833700ae3522007c00118ea041c5ec81091bda003c6fd8d95013e37e406080f1011e02946f5408f80ce073c26c808f0e723cc2052c00118ea041c5ec8067021237b40078dfb1b2a073c04f8df90bba136403080f1073a35b46f8808d07963b42022c00118ea04246f6810717b2003c6fd8d95039e027c6fc84d9018203c4022877d0efe1ce47bc8deb014a22fc7ae807f1be6374401c8352814b01840008c75020e035c0c4833f05cd01160008c7501ee04246f68107001e37ec6ca81cf013e37e42ee806101e2035c0ae81fb079606246f8837705cd00060078dfb1b2a027c6fc85dd09b20304078808b02ea14543e687cb0fa21d0c3bf817d02ba02840008045007601e46e88bd904f637b417b80a482fb1e1c6ca4175813e37e425683551be5051e2be8d2481ef027c6fc800f1bf636542ee810701e234946198b590efa1ce407b410d9bee024412f400f821a003c023c5751be9003e0078df3020e011c63a410d801e37cc04f8df917b215d419d8df4801f027c6fc800f09b6135c3528dfc81ef2f640608f30801f027c6fc85750af234940078bd9025e3652007c1471bea0304078810d08fa37b46ca81cb001e0b4c07b414780c2207c6ca818b197e054c093817c825f15d40a38df4825313546fb406180c204a46fa817518ea075409780471be506ce77d8fa6808f027c6fc84ad021a37b406080471bfa3a2c3e687430435011e036809f1bf2135c25681b31be2030407880470f06176c0e9c5151cde3e9a0d9cd95021a37b4045825f0e82086a023c09f1bf20f9c26b806d0b3a35b4023809f1bf212b46ca810d1bda030407881b11dfe1d443db82d1022a04642ae8df1197e074c0289088825f07546ca810d1bda05d463a809f1bf204a46fa80f101b6015423e812f094a12a46fb83ef086235b42b581c9197e06cc0fc8dfc825f075423e810d1bda05d463a809f1bf204a46fa80c1025e374412a874b0faa3a2c07bc0f71bf904be0ea806101a62bf423e80550aee15e42b7888907e61bb430e8fd5086630dc09741d582ea31d40948df500c22f640ea820d013e37e426b85b7018203c47b4873f0faa178428a420d894a01840ba8c75013e37e42548df7095a3c546f941d597b2027c0a38df882eb027c6fc8061025237d40838bd91b2a051e2bc836d1a4904a62ba806180c2027c6fc8dfb019717746ca40619bf601846fa80cb18ea3654045806d013e37e426c80c101e2036c09480790f96145425284a9095a051c6fb41298252027c6fc84d9018205d45ec810d1bda0b346f581d50f9e1f3477d8743041a38d46fb420d813e37e407880d903f209546e8903705421e1c05241f9894a12b427a83ef1be50756060809f1bf203c406d8afd0a2a146c25284a90d5208346fb4175839e027c6fc84d9018203c406d81750f9e1f6428a84a5095212b46fb8df30b8a45420bac0770182027c6fc80d701a62bf477d87391e020624619819105ce32fc09287030ae63e9c0328df307ca15ac6528f74825301b404f8df909b203040788dfd1b2a04a46fb83eb095214547cd87cf0f9a07e43e388d4825337f40948ded021a365403680c1013e37e40ba835d10ea1f3c3e581f90fae1a5c0ea435d9b2a073c04f8df909b2030407880db0d121a2c3228df303f21f3c3ec85150b8e12942ce915083f3030477d911082eb2f646ca81cf0116027c6fc84d9018203c403c8efd0e6a1f2c77d8f010a2a06442528cbf088e017c2b583ef1e3d04a6045806d013e37e406082d30d5632746ca40cb80c237d46fd80cb1bee041c5ec809f1bf237ec0608175025237ca0bac4d9008214a2094cdf707d636540e781091bda01b404f8df909b2030407881291bd6) (ReplayFast.packedGroup 6 0x36540238dfb039e07e425d8df91b2a011c6fd85dd09b2083c08184c1094a032c6f9800f00022bf40ff83c9025e1cd43e58d470a322f64354804f1ed63df2023c0471b2a07e425d8df9094a00b465f80cb1be6003c6b6808d023207240d782bb057a074c13c809700020b2c07781e11be224841688ded056a02dc14f42bd805a06fa15dc45709ae0f9c036810300961f7c77e8ed50eb21ecc77d8143082a1a6c111908083a707e425d8df9019637cc22b84d71b2a040c2528dfb0bba074a13cc1f9097637e46ca8103005a32fc00784f31bf6083c0e785dd04e307ec10dc1af1ad907e60fc8df91b2a032c6f9802d197e086c2ba85791bea349426b84571fb209467428ba8843736540fc8df90206032c6f9800f1bf6073c2ee820f03f606b434c8bd91a8e04bc39a420f825e1de20fccd9500022bf4274817707ea11ac81581f91f8d04be0658df30f721d8c7d38df50aea053c6fd40cb825e032c63a41f9a34a41820d9c0fb02022f640aec2891bd905667ad807e824737e407c802d197e010c007812317b205646fb90ab21690566065815c824705746fc802d197e00040918d95033234940ac80f9008607e20aecdf91be6003c5aa8bd9036605746fa41b396ae06cc3a2420d8cae10e20fcc4a917524084050415d81f200b465f8043001e11c42ba857d1bf634940a781170eca1d0c3ad8b57014205146f984a50aba01547df4159819637da0a7c02d197e003c2be814e825f12fc02d83ef001e421c23d90731c06163432d902b02b1032e23d83ef005a32fc0078001025e032c2ba857d1bf634940ec8ba30eca3a0c3a1873b1e022f6402a81231b2a16343f88568825f04bc6fc84b702ee3652097c001025e2f640ae858d024504be0fc8df5041a34942bc8dfb1b2a1774097420d86da36520aed07318ea07e41f78df509ae000402a8089086212940168cbf001e06646ca8d250ad2072c0ae874083f30fbc27f802d197e000422a869100aa3d1c091858d086231d46ca8199094a15a46928745028f3bac5d440cb8aea37ec22a84f1087200040a38e690b3a032c6fc8ecb0a6a193c80040cb805a32fc00784d90afa34940658806828f129425f8c75028e00b465f800f03b22e8c3b287430ad236520eacd2503a3072c0168cbf022e01a40da80f50086024400780011752159c3b28eeb1d06176c3a1875b0efa15a40a28143094a12ac2ae8df300aa11e4218883107ca37ec138872a82fb12ec0d58c750e8a1d1c3ae8eeb0efe35b407a802d197e06d40be8483001e09e42ae8f9f1a4a06642cd41a9975234920bec00f0bb6179c0fd81cf1bf505e601690a9197d05de0168cbf001e35b408c81af039205dc5ec803d01f605f43be877b0e721dc403f81a902f244820bec17717b203ec0168cbf007a35b40e481af09d2003c00081fb0bb614d422a807f0e7205f20bbcd6d09d200b400084830a6a05dc63a804f037e02e20d5c02d197e129425d856918e905f60168cbf0ee63c820bcc59d1cc105de0168cbf0bb6003c6ca8f490ef61dc47904175800202544438dfb005a32fc0078d950202073c6b681af0b3e07ec4e28e22829f3974692410d805a32fc007800103560f2c3d38c7503fe0a84006810d0ef102966a38f3b08cd01160a98164805b00b405285910b120112052c02d0bb6003c00081ad1b2a35b40e480a51be6053c6fc810303f61df439c8d4717b2121c07b414f814a37cc6aa8c751b2a35b40e4802d035a176c007800115fa1ca45ec804101f607ec3be873900fe11548908fc509d614dc2638cca814b355463a8d951ada072402b81ad005a000405284c502ee053c2ed800f15fa03ec0fd877d0efe1ce40ba8dd11f0e37b415e8cca82eb21f42628afd05760adc15f8ded1bd6317c7bc40a59b2a35b40e481ad005a176c0078df9020607ec3be8739014a05d45ec86911e61029600080a5029f053c5ec4129894a12fc0948514814b36546b681c9005a176c00781ad1bf2040c0fd877f0ad63e74052417788c613ac29b8e650c9e230a0bac001029d03ce6fe82d31bd9023e78080f31fd500b60478481005905763dc87630882004c0bb412f801e3c0439d877f1e9235b2047c02d0b26023a066cbd9001e3e52047cdf9011e003c00081751be604bc5ec80cd1bea054c49281251ada34948578fa6825f057400781751be6351c39d877f1b2a040c0d68d6d039207ec2ee812f1bf505d66ca81751a4a054c0304175805a11946fa847d06da2f620aec08f008903de0ce8d1e805b00b46f9808f001e166c0ce81971b2a2f6469280fb008203dc03f87350ec619fa08fc959184e243a07bc11f005a37cc57e80f71f8a37e208fc02d1be6023c2cd819d17b201046ca80fb032e3494098800f02ba01fc39a87631e4a054c08f415d805a37cc00080f722422e3c6fc411fa1fe2562016c02d1bea023c000814f17b2047c217815d032e3654692836d013e37e20aec08f0b3505661c48df8829f0674091411f805a37d45ec811f1bf23cfc6928d9517b2003c2628c75096e37dc0ac84dd07d603cc5e784a5029e11247f481cb0e6a10fc3b187c502f2124437d85f90d1e18ca0a7cbd901e600ec0078f3c823f00b46fa800f08b63654097836d1bf634942ee8197119900b602f808f15fa3e2c6b6802d023e045409381251a4a053c3008956829f07441f6800f0872)))) (q (q (ReplayFast.packedGroup 6 0xcca094c0ad0e3202cc02380290ce604a413440b3808e02b438c89630166106c0a38429137208dc059842702a642cc2db804707fe0562059c0ad0ce602cc0a780ad0e32258c02381470cb6054c1ff86570cbe10d401a85b50b6e0566635807314aa17a4527414f80b61b0c26640b382a6011c05687190052051c0b6865b07fe122424a8f27097e04a402a84230cae3fcc03980b32262124c4934147806238aa094c0ad0e321c6c382804703c6258c2a985d7092e26e463087031089048e37789b480c3065c03041198ece0e7a068c5eb134503262ef8ff8815b02b43378cea816f24ac4c28bf1144902ce7fa870d13d902b633980ad008e1c2c4c384950dc2338c14e8095171a38043398bab064902b6339870b0dbe16ca023c673016e011c77c80b31d423d047f0831901920b2416180ad0532202470086ca8193011c33980b30e163a847a08fe104ae3be405b80c905320adc82040c986321b847f085b70ce60b141cf80ad0752221c36585250a3e058c32b80d08167011c382871912c6032405980c2820716342a740d19036295451586d313e103364ea8a4b03ea24ba061c5b30dd63e342ad4047816e19cc24a80470186033438540c38dc20c645c683a1074a2264056852b0185033618c8047092e025c33988db01970b2478980b301a1011e05b85ab092e125404b8673003a0d1c4c08b8d074a226418f8299015a14ac164885f008e1c1438d8c4716be1c0c0c181130c3a22b413f826b192d011e00e8ea10cbe011a05bc0b710d2444c2d686df0ab203240598d1a81933be433984cd1d5a0b8470040c38ce60b14164833305362fba05bc15303c502963418dc71d860a3c24487ff0749027e34181de811f3e5c72b407fa2ba0702032c6ef06f5013e14c83bb0745012e01a8021049d011e4678748805b37a4605400f93ce39ea000cd950096046463a807f1be6000400784a5057a4092007c04b023231d4027800f00d2019c69280c317b1003e047804b1bf2177408180471bee137c0e78091005a32fc007806504363eea032c04b023231d403f8df3011e37e42ee8103008e37dc26f81cf001e027c69280b700ca24346fe82d305b237b46f580a504a61aa40d685190f0207ea032c04f0096046463a8df500ca1a44061c19922b901960238df707d63bec02580651bf102de025808f1bf2177408181cf005a32fc007877d04e1027e025811918ea01fc6f9808f1bf2177408181cf001e027c6f680b71dd61df40fd81ff035a094c49083cc816f00b45d48cbe814b0b2c025811918ea01fc6f9805b00022bf416f82d91be237ac85d82b509920f5c194409f805a32fc047804b1bf2177408180471bee137c04f8519028e1f3a04fc02d197e045c047804b1bf2177408181cf001e0be40ff877d1dd62dda03fc04f0096046463a808f1bf2177408180471bee137c0e78091005a32fc00784a7014a2f648ae807f08ae37d40cc82891a4a37b403481170cda37f40a78ecd0eda0b2c3ea842b120901fe1ff81030a2a1f443bf81fb035a1cca027c08f009637e42ee80471bee003c03f8df5009e37cc052847117b101fe22a807f009e37ca03fc0471bee0fac047804b1bf2177408184df094e14543e78efb00c9013e22a804b023231d40478df90bba040c0e7800f000211f4066877d0f9e02dc0fd404b811e073c0238df7005a32fc007809f1be6012c061804f08aa120c2358bd91bea03ec03f87391fcd013e04f8df3011e011c6fb802d197e013c63a84ab0ad21d143a18eeb0196053c6fa404f8186027c04781cf008e37dc0168cbf009e37d40d98fe702523bac0649120809f030c0238df7013e37cc1f4802d197e012c04784df039e0244007800109d615f40a78d251d0601a408b87530e560f6407d8ded17b2048c0278311231904a6061808f039e011c6fb81b3118e3f9a086ce99091d03ce27580f316d23f1a079c4c7074e41d2065c0c3008e37dc04784df039e024403681b30e9d032634f81a88187030c0168cbf013e37cc02580471bee003c0648d2501962f642be8df522420562065c0c91a4a057400082d1059a0b4c6f88deb1bfa02547c240c981920b2c0238df7013e37cc1f4802d197e012c04781cf0122003c08b8ba91f9203cc5ec81d118ea048c6f680cb0219048e101827b1ba2081c6f582b5053d04360238df700020b4416682d31be237ac6fe817509de176c241853a81e73a0c39d817881971b1c35c80f2813f00b465f80cb1a4a2ea4741873b013e42a45ec409f813e032e8868d6d17b200b465f80471bee3cac047409f88ea011c6fb800100aa398c0ea8c75098a16347b5809f17f502de0d681292049023e6fd80471bee02440168cbf001e15d46fa806d09ba02dc04781231bf20464348845718ea032c6f9915d05120a0c0cc8ded1ba2349408b810d1be21ad46fe82d307b1043608180471bee0244086850d025f218c12f87a0824737ec05b800115fa13b45e8408f811e37ea08cc02d197e06d409140cb83961652047c5751bea011c6fb802d011e32fa05bc5751bea011c6fb802d197e1154047c5791c6a09446924047808e02dc3e04047808e31d46ca802d197e06d409180cb1be6012c0078177094a05f45ec9121011d02de6ca81cf008e31d40168cbf036a048c27480f5001e0004235857d029e34943b285670e86176c0d58534808f) (ReplayFast.packedGroup 6 0x32a46d88db318ce35740048dae806f00bc34c858b000600dc3cd80890b1a15ac2c4823d17ba0232044c003010900de0018037010b163412940378b1200bc2c580030b1a1a6401b823d010a2dfc6c7408597ba08ac0858fc6806f1a64049891f1f123d6402d9025006e035c1f6818716e6234411e8950805f06fc2c6854b1e6a05440b0856b005e3f3c2c5865b1fc20064804879f0b12022400181c101520214859883102b9021645280e704a619d4362831f118100be804858902a2152c79a858b11d200bc00c88931142354444d402f8b161624299856b0b1a152c79a808902a2000c017815d010a039e01786ff0bda113c073415d83fe031c1298c010119031e40c804f16e1024643686830d9a199a046c8d1136227c44f28def131d0226044810703810216471866080a336f486f404584a6053c11e8dae803300dc4dc8f8c8007162c00182810de2152c381833f0676000c00c893f008a2d7410888771b9622b41fb828304da19847e28381180215e4822815d00e5011600c858d00060cec19f87030a961bc45ae893f02a62a142b64019800608fc001804504c60062022c0450cf60cfc37882371e5a021436085891b0d01162a5833f0de2425438180030b1a0cec219856d00a2329486d804480a30cfc2c482630b1a054415f870303060e141d4805080330a042ab40038b1a162c00c867b0e9a000c2a5856d067e0cec1ff8b5d0be21624307832480a308f41e789c3136220744d94019858e006419f8b5d0c7a17c42a5833b000616241a18237011a17dc0488f3500a102463818f10811b000c2a58843059101461d483b9047a0f3c19286550c1d006619f80030676198433a831905861c0c2a586f116ba086430583f30ad9000e19d80030cea198413180190676000c33d854b067e1bc484a858917e602345ae867521920244028828b07fa3c0c69440918a6602441438315109a24241884091985e0a34484838d0621006619d801900050236378854b067e0cec0018e7f003319d433040038006007c010833b00ae331430582c902be18f41438e0880070cec19f87030a961bc45ae8003003208546cd401980060064046833f16ba0cec305854b0de239fa046c01902be1c0c19f838516ba000c2a586f10c12086422982c301da03ac1628fe48033057c381833f070a2d7470480030b120cec2a586f11baa07843858fc10e3e006410c8f1305ca3f9200cc6570c15000e19f8b5d02be0b9c2b587030de200cc1f2860707ee4514385808d1c120e147e080450e060cfc1c283c30b12375438f86a90d4e07847bf8361054206b445484d309da0c6400c8f23066e0b6404880c7000609e477b8ba4866f20a46ba8d6b188635ca16ccbbd05b23ae416782d31ae10b6667a8b8103960b646ac40199efe00641ad8353177a0cdc6828cf506aa310c67f4355970607f467b43539a7634cc69a8d19075a348a19bcbbd1d720b3c1698d2c811b1bc419f815f0e060b9c5ae83f71efe37548a2856b0b120d8415081530b0606b46e58de506a602a419b83a522c620c4404808d1e46450c1b88d451a1234c44738d4286a709cc1644337a2c60dc46bd8b9d1af235dc6ae80fb0fe5057e2b58589066e057c2bc835500e20d4a1aacfb31b96377427486c721450d4e2c4833702be15f42bc818503060b1c19d833f0e06152c37887012072128433086c30d6e0c6427e8f131d4a22a219bc589058e08c41a9805700a20b248b1897d07520dcc7ed823d079e0cdc4d843538306011219dc589067634f41c68dbc867719e42a58241067610b42c4865b1a7a15b402b8c550e3d0cee19f8b5d0c0619e412082c7107216240c190631a7a196c1dc871e857b0af40b2433797ba08ac64f88d686230c44474823d0bc90c964f489c9148228044ad8a16863f087c0074311948e292c4fe8a491f722792173d15d17ea0222170c6c70a650b6607e82cf1d12392a162c3d706fd08f611e8616857f0e3478142bd857a054c2b58168857b00cc2c98c370dde2092126c60304990aee7cb834c856f2aa438542b59f2224c214ec7670741077e0ef90430baa3fda13fc42f086a016c2c2427b80d63d1213ccba51b06116c6bf427182a62622135cd4d183e063c6e04269839e139c105425382a60e6a0d5c3af12da0f3c18081aa82eb05d4709411997d60462128c65b09f1093e303844c8467423c80a421d871e30aa10dc2330439083e37f8554840f25dc2cd4201807e3ca20ffc57110f107e609d883483bf30fc82185d517990756314836683a7263c0e8c9e9067e194c4f889ed039333b40394075807e01d472541b393620bf449b41ab865a31c48bc90711d2e139c0e78c3083533b0c35684a70c1d05f61128ca282f322c4498813b12750346068893282ef04dc4914175808e39e20aec9ed213e26bc4f8415982b22ee40808bf682b303f407d8da4829f2324479414782a6256205bc2dd129d02ce3018624815b236478b88aa814f0ef41f04047808e04a4053801f19d1029e05680470e3200a405989630ce604a405380b70d86080205bc0ad0e3204a4023814702a600a432d871903c61c6c00f8ce3065616dc244865700e63fe424d815907520e8c147814f205a02da0acc715125e3a8c4ea40a781b2035c053885e8253054c094414f94aa27244d188a72249051e0a980ad016641b409480570d86)) (q (ReplayFast.packedGroup 6 0x34dc69a83f509e906f685487350ec606f42718ba9042e35ca0dec1cf036a42a439b87430ad2129439a87630a020a840218f1d026210141d5876b013206f467c8d6b06ea066c45142178afa33e210ac089039e06d485480431e3a1ce403384e704d2085c202416782ba073c0da850100863c7410a8166842f0b7c1e6421585420bdc10a83cd05b60b5c00082131c0d085616583c905420444363832882cf02240ae81cf036a03d4854873b0efe07ec39a8763008604c479484e30b722ea462d807702ce068c6a0846b11a1059e2be8d7882bb06d428081cf00863c74150816705ee05741e64167811242a439a876301ea010c0e78f2909c638dc5d4857d1a85057616d82d70002084c70740a781d20ef405381bf03823a9c85e83a281cf16241388a2901ce04ec0a7c5910159039e0b7898901ce042687f89aa81cf0ee46df871d07c204442c48a2921b228e418785530ed102fe32d802714362804519911b13d102b604780bf11ea02b461188f31aa223da05fc15d015b02b407388c519c223cc0a988b711ea1ff405f88ef13ba1ab47578ec3116213fc12140bf91ea023c05f9009005102fe479808f11d602b40a988b70c0a04c42c588d106a241e410f8e9500e502f61ff8c52815b054c05688ab11be059c45b40ad815a023c01440ad815a054c8048f07029d02b6056828f11e602fc47a865b017902fe056828f11e640b46dd810d11dd02b607388c5015a237c04780bf043e0c7408488ef062a1e8c16088d9184602646b4410981ce23142d480ac817f02b405f80e70b52231205fc0e7118a02b4477831511e6237c0a988b70ebe23641a891271f2d02f681688ee815b023c01481531f2e023c10a8c790cba166a047c153042e08ac0c1837d029e08c445880ad0b123e5c0b480bd011e036406d80bf0212127c00f8cd119720a7c1518cc8846308ac1be814f11b2039c462823100ca23bc7a8867511ea162c7aa88d08463060c45580e7118a054c45b88df18521d3445e418391e608ac118865b11ea060c11d88f7046e15342d985af012312242db8090846f054c21241838462196c47a822b030623ca118c589037e04c4477822b11b2237c207823101ce23141158153037e322c2e5900d107e36fa118cc5311c108ae10b80e7118a08ac41d8231004e23ba118c0e711da2312115c0e7118a054c45b822b04621d3487f88bc8463039c46288ed0456054c45b8c7906a1085e10b8231026208fc834815301ce231438e8217047e396c118813111e608dc477821f17ca3e5a121c48907fe3c6211fc23711de23cc10f88d90ebe162446f4217843e054c45b835102a608dc4778027042d08de0a988b7046e087c07388c520e2289c45e42378dde039c1bd88c48463087c10ac15306a222da108c40f02f7334c309415d8cb623bc46c865700e6197c5b388d081cf054c45b88f302f623bc10883c901ce170c0ae415f894a00220aec17b11de08440a988b7079222ac0ae88d911fe002446f415d82ba23d410a871902be238411590d904ae237a115c153042f16247cb421582be0f24475823d1de617820bdc15d02f508460ae88f511e6196c4588153116e2774477415d82a622dc10888ef02ba0854458817d004e22aa0aec21102b90856479867b042223bc63f88f68423054c45b8211042a23cc10b834d0da20cac36a88f704333dbc846907a842f402409882331f2d0856479815f0307053c0c14211916223cc329884100e5060e894810c82f7196c47a415f82be23da0b3cbf10dae309a0afc153116e057c47a816711de05ec455817d116223cc0c181ff8cf631fa0c3cec31ace1c420c1c16702b905ee1be816711de057c0a988b707921c7c47987fd01ce17d414290991ce1059e0af88f511e621c445e8161867e33b4086415f8cb6011c0aec153116e0f24073410d8ca601ca07cd04912a5039e46c88ef11e6039c48a88de81cf23bc47988d9069217d40048c790c26102c2c588d081472574480809d1261023662e89e8811712ec83a4089912240d44018880810b2ac455386ab1569006e00d902e808b0efc10b40378ce63c3a004c003010a0022015ccf312f10026004802f0b12163411e4009801200dc2c580030056379c2c58c150b12319c01780030542011427485330a6a043c106822a808b01146d8402b806e319c004802f0b16000c1508daf005636c425489d7008b01146d6817b1b5616340b340459b6203e404580451b562f74805874101ee15f42ba82890b8234246d98da11b5201a412e404587da2fca015c58b0b1214cc3788fc4801300dc017858b00060a842c4858d04a608f46548c67008600246d680891b5e13741f5802b0b3a08c48368ef9008a36c464f8e63078e2dcc6d485e51175011607c84a9021a028a015c0030b1600bc2c4858d04a608f4654803718ce00246d680891b5e00ac1f584dd00860a840468dab008a36c407c84a901461d1477d8449226222e2022c253111e398c0c38b730089023663384ab18b22442015c23d04a600c4015801d0066247c19e8dab0956270446c40898006162c01780890a962df42b640898b12163411e8253046241b41cb8f89145e090c02a8b731b1e23ac40e88d8801316242c580030afa15d43fd8d091b660764654811718ce022c6d784df00123f1c07881110b82043c6d08da916e60b44766400998b2) (q (ReplayFast.packedGroup 6 0x27bc42889e31d860a3c1cf83a902361c5c38983cf0602137c36881e717a6088c1a541d1854e18340e9417d811a26c408f89ef02fa0a9c0e9408d82de25640ef890f055624dc0e889df011a183409f82dba1fe074a0e8c11f13de0aac49b816f12b2077c48782db13d207444c790ff220641c409880ad043e05342cb89d711d227945f3912f1f32427a16dc16f12b20aac4fd893685570aac4f642d9a1fe04dc16342ab93e2077c487816f12b2047c4f78683057e0aaa163c58d01590afe8428003043a0a3c7cb87ba83bf27b415f802920120afc01482c703be410a163c2bf13ca275c08f89ef13c215244f842c58ca616a48528072857f047c4f78313131e0afc1d489f10df241ec4f642bf888a0e64189898f02de256446885fb0b12277a08fc2c507ba0b1c32d89e902a6256408f8937044a16244ef83510b22267a08fc2c70cb627a415f89e11fba277c2a0811f201225d44eb411f857e27841638fdd13be15040a9811e858f0b144d889e5058e0d0448742c7857e27844f282c502a6256419f82c7126e27c432d89e9044a0d2c16bc6d120ae2032163c2bf13c227941628153136225644f885bb058e427c62887be858f0b1415f89e11ff6000c4ef42c5828e0b1c4c789f10df20afc4f0832d058a1a4c4ef42c78cb62d3c4f442c5858e1c6c3cf82c4858f263c4f889b1075e1be415f89e11a020b1432d89f1131e1be44f482bf13c23f744ef85411f1e27b2162c98f0cb627a449b815313a2256215fc147057e0b141be8028858b196c48782bf126e27a462e855113bd0afe0a3834913da196c4f482bf13e226c475985b722f2263c19f8864857f27a402389d71f9e24544ef41df8b6e172c2ea85d713e2077c4f782c5057e243a162c04f10322ec215fc16f12b2462403982b30557263c153d103185202b42c689de83bf05bc4ac8855008e1c6c32d8fcf13ae077c4f489df11fe243a152cc29135105de0bb8978852f045c11b427f8e9209fa072c0e5207d0a16102814884f72f5c343810c84cb31c48bc84e7075e0cb41e683cf20e23a5c08081cf047d08e643d823904c907ee0fd843c83571b743779050811302240d5412f811204ba13cc0891f910806044820084df02247714269811225ba12fc0890ea9097604487c884b7022412f420b8112082a03cc08900f109660448f2884af022464e424d81123b52121c0891ced08fe0448c30846f02241ec4231811220b2117c089228d08ae044916484430224866421781122d8a10ac0891d9907ee0448724837b02243ab416781121f7a0aec0891df905260448f36828b022475c414381123b92096c0891d7504ae299842f11d20e1c717412996e6068c056411b879a26c207ac81920123afc33c85a912d2090414d80af16d61892062c3990159007638283e11f51004e2bf84d309c6137c07a857d00260a8408d80c502521ae400e863908fd007604b812d00620074019812b194e128a096c6b919e221aa094ca9716160a9458b411b85da0a7c00f8035094613d40948f6480270a8470b80131dda03144bd8dd88027385c1508e0d1ac20a8c0098dd881eb3f442be8e2101ea0074095812d0afe2cf415086ed1d3a38441518de30c3633f207ac57d1c4203d408d819b1e1215f43d88d7f1b862d4c6738135884a05a208dc57d167a066c15085730afe16242c5811b1c223a744358cc5216e223c670825282372cf415082a50546321c6f1809310fa329466f40f5806a15f415085730afe03d40298e1081eb008459e82a1054a0a8c6438de310fa093467e408b87ea0fec32640598c821982021c91306ae3852009c059011500460c88013002211540de8215039e06d407a90a90e761dfc0fd85dd0bb61cdc3a18569094a14040218f1d080a0bdc10b811b02ba0b8470d411b850e35d2009d0a90e6e1d0c0e781b501ea1cec3bf81fb0ad214040218f1d002206f410a85dd0bb612943ad873500ce134c26f85b91066316c0a4822b08aa35d44338d848023022410a81cf036a03d4854873b0efe07ec39b87430ad21cc43ad87351dba14040218f1d0e7204d40a181490026004408b811d0236157c4ba84ab045e05141e682a505ee19ac79484e30b7a059c1b483650df6096a0b3cedd04b2059a0a2c1cf1dba1eb43cc806720220aac8a085bd0289059e0b386370d9a18d20b3c5ff0dfa1b620a2c2d7052e0edc88e866704b61b341b54135839e06d407a90a90e761dfc0fd85dd02ce06f410a87370e8615a43ad87850e6a1eb428080431e3a1ce4033822b079a085c0a28135054e0b5c8a090710b7a0eda09ad11f0556088409a41458bba12bc3de82db1aea09bc6b84135828a004c09a8416828b022411881448457022407a81b500860aa417b822b06961ef409a832f095e08c62018720837b02240e781b501ea42a439d877f03f6177439b87430ad212943ad87350ec614040218f1d00ce06f415482f71e521ef427185b91752316c1158833095e100c1188143123a0cbc1a542318bb604d41188d810afa340a118d03d02a6164c45b422b828a052408d834a837b073c0da80f521521cec3bf81fb0bba176c39b87430ad212940de815d02ce115481e41bd808606d40e78f1d079a0a1c0de8217a1521cd43b78f20837b022485487370e8615a425281cf01ea1cd403381bd05b609ec28187bd09c6085c2be8d72842f) (ReplayFast.packedGroup 6 0x40640a1418b80ce03f40c58ad115f22b9c55c81cf09ce082c115818f1f25062e0c584e709be2c245a4822920562a720c5c0fd03162b4c55b81d9047d062e07e81cf047e2c2455d82d30285056600982f30d4503c6009807d009605640c580f083431b6c13a81aa8317004c025800b0dde036407682f305d60bbc29d85e70cc22bdc58d8b0716962c3c3138229052a2a6c332902b168d0566025800b0de20d84829828d07220dcc2cd85e716362b8c58387e7158d03c600586ef01e2056457b8b1b15c6198413a8627160e405c76e87351f0e42a40c78ab3032a2b1a0acc6f103c2179c68583c681e3002c8688b2903c20f1a03ec013009629ac03e85e7150201840e786ef0cc2189c0258a6d001629cc537822904d2298c26f902b14f901f653586ef0cc2189c536800b14e61bc42cd818900fa299c0e58061051a29bc0cf901714ca38f43c9407d8016066c0c090d1051a0bbc25c4013802612040258a6d14ee002c53981d10c4e29ac0e6806114de08a41348a6309a6042c815853b14fa179c26f8a8080c309d453a4013890201840e886270096002c009815900fa176c2f380f1034637fc09a40f180161c141f086db0dc209d41c28fa90312062c07880fd1f0e1cd439d8edd0efe405c5838ad315fe076c2ec40f180162c4c56b8afb03422af203ec6f10a66166c86b84a5034609d40c5807d0a7639cc0eb407d807e002c078810b00fa1cd439b87631dba1d0c0f28b131f962af20f2d01704aa2a320ebc4eb10550566098800b0db61b840ac86491bfe0e140c5801c82b3002c04681350312067c321815908b22c8a0acc00b03ae2c5c0ac8b3283af002c0eb8b1315ae2c7455e84e505be050a0ebc0671f0e1cd40ac8b2d15b62cec272825a82b31bbc37886f3085e303c262816d035a3e1c39b8743007e1e545499011151104d6378859b0bce20aa009c6f10de6079400981250269055e0058b17165e2b747b18a9680271bc40f2857d0b36179c2ed808d00c2002c36d815708b22c5c5978b2302b22b745578b4105a209d40e683cb03221e9c0d580130401055e37881e50afa166c2f381d10c4e002c36d86df03ae09d400e81ab0f3a055c5998b2d162a2b6c59c8b0105a203f40e684e30e59055e37786e10de21c24217815b02ae0bb41cf41d783a2012c005828d164209840eb41e5811a018401f81d10096002c0c4819b051a37fc321826103ae2c8c22c8b2d162a2cec56d81cd04dd075e005804b0dde1b843788709085e13141648ce280c3074402586ef0de21bcc5768481011a0794578845915de10bc25b84c515e62a2c26e81d715720184551857915ee004456841d780162ba416886ef0de6075c86584051d022a8a0f2c00b15d203f43248ae70afa2ae4281818f15a1074e7288a2483a31bbc2408660836708944aa418b8312002c0cf819b14ca2a9c5528aab0d7e2a7a025c28104da062c5908a7500ce002c58880fd0dde1bc43798001059e11dc7ce848b0e922c8c25284b70222012c592803b054213743f18f3915b207940f58b7a831729d4020818b04da00040d98a7500162c4459585750afa2ca455f84e703b2033c12e41b380162c4407e8b2b0dde1b7436d89a7164611540fe418b80b229d459184590902023202cc6ef08da0162088cb21098a2a4207fc0790e69033e0e98abe801709cc144800b061e06cc32c808d01fe03840758451019e0a1c0c540ff80161b8407f8beb171103fe0d98659011a0a240f3800b022206241cc8591216e03fc593411181ba06cc32c828900160c84187870500f6176c13e828715d629d408883df15b206b47f78a1e82231c1437887090de605a40e8400b8366195c3708223076a002a07fc27d0c4e29d40008aeb01fe116c7978b230e6a190476e91611655002e0d98659011a0a241398287044604443138b2714ea000407f845b04c62c8c58f86410afa2cac55f84db0015098e72190a08447318c0d98111044607840ee82870cb20a241318abf14ea2b64133c18f0159098e04686ef0de2164485b817f034620ac593844f14ea11745ef8b2084470c241e341df8b223e5a0c2c1570ba217ba088c111030a06cc37081de82231b6c370811105ca0b8c78841118222079e32b81b2822306cc37082630cb20a4c088807b0e0a079c2f741118dde1bc43848111019e03840ad8536819f1b7436d80cf0fd5079e0d986e10af2077e143872e83671bbc0d98289050e09f43308aeb14ea00fc240847b08de2c8c59389bf1641074e53a818f15b106ce14481b283a33e5c15b41b3850e1bbc378870914ea1b1c32f8b27011a117422d8b21164610bc1338fb1099906a62708404834f29bc53d862d1505062e53a817d964e116c59140f98b7603e20a3c1cb04f1047637b85f3024231c487f83af13960f3c4b6811d0d2e1a540c58236823f17d40d4411b826e0d42052c6f720f5023604681468113324c044408d823e27bc04680a5023627c44f489ed213e44b2052c11b13e227a408f89ef014a27b208dc17d0262046c0df890e82fb183416d408d8236243c046860d037e04c416d408d823e02344f7811b121e27a40be8937036608941a88c77056105f64f889e9023e27bc08d890f011a26c43df88570752263c19f89ed034e0e7a08dc11f13de27c408d868313d9046e4f6811f011a26c40e889e913e205f4153898f067e))))) (q (q (q (ReplayFast.packedGroup 6 0x6440564039816a0a0405a80430016004c0509047000a023401d81590de21bcc32c808515a600e45738aa5010205a439b81ad0e861e54546809b024a099c55d408582fa002c82380670de21bcc16780b102d202145508aa3200e01d439a836100f200747da8ab281630b3c0be86ab0016411c04686db0dc21c1437887090de607445688af9154603fc1f0801d15da0e141e58125013605ac5fc80b1218626ca07fcad100ce26547da8ab915ee03fc79941d1835a0b3c033800b200e01d439a873b0e7a0d843bf87a904a600741e4899506060a8c0e68f0515ca2b543c48fb515be2b8c68a90c4839b2adc56480791f6a2b1a0bec00b0de21bcc5828ae115622bd40b4803f00ea06b41b08253003a0f244ca8e0b1589045632c808c816b02d439a801302b200ec00280a10086023432c8b270d562cac00082cf00ce2b6403c8b291f6a2c7c2bc8885157d02d6009800501420234593836f08f62c82021c00b0026028482380050076056437786f31312010c1468001059e02d400590d102fa2b62021c6f31312002c00980a1208e001401d815900860b3c08a83c9071a0c1c4d587a50e72401c040803d14a5045601d801302b200140508043022a3ea41b08075039a05f60be89d2839b0a04568417d811a02b40fb858f1491045601d801302b200140508043059e002c82381890722020c39e87a9060a26ac379898920e21bcc4c486ef02f9010e0059047160a2b4c0218115007a00e40d0c19f1549045604087350e7a1cfc3b187a90faa218c43a8aff160e04541c8885b16120b4c26d8c8f16ca07b412141159f520d841b98f251575010e569808d00161c141e4839907c200e4040873d0e7e1ea43ea8b6510ea2c2458386591f6900e637786f10de600e401e8041007e2a945808ae702d605a402190091ee102d60c480830e7a1ea418282a114a2068410189d11d8d028605081cd03a22992050c1cd14ca02d40508a790076056453782cf00d6004c53f8105000a1bc43798c8b02d206b40eb8a8103ca2a0c26d81db094a129c2568a7d14c63ad404d859d14d204540928b831db107960f28005002629fc0ac8a6f00d600ec16780b503ae2a040468a7b0cb2135c7da8a77025e29aa0f2c005002629fc0ac8a6f00d600ec16780b503ae15d454041db94ea073453280b50076056453782cf002629fc08280050dde1bc43d5851705421f3c3e980430f221ea453683071c960f241b08fa883af095c53541cd816a073465e41d1833e29d20e6c0050367164c04640b5800a023401d801314fe1964355847f15050286002847b0119001601d815900261bbc22a800514fe29bc0508a79016a29b433082050c4e3fb4114879714c61f0c7d88fd314f629f426b87da816b00147eb40a1800a3f5c009800514fe115c53d86ef08aa19843208a8309b6189c01d810502b229bc536857d047e299c0e58a6a800b115401d81590026002c3779047000a2c140508b3708b22cfc3308627164e0a042be8af5158a405c76e87351e5e063c57040a18026001422a80a105022c9a050c6ef0026198431380a1167e0564582803b15ea405c114879715321f0c7e990771689028637786f1085e004c0ac8b0500761c241f68fb10e923e9454c8af50c4e08a2002c4550076056437786f108ba116c0028b01160610bc7d88f9d121a12945468ae716120b4c355878c800b116c22e800505022c843788f9d1645001601d82cf08ba11540ac801300161bbc378828d0cc200140788aef07da3ec448685750afa2f7c5458af915ee2ae455184db03b2432a002c627059e116c22e800b208e115480b878f0f223b7476287430e6a3cbc0028c2d0c8215f459d85751582136c1178b38800b062437786f10de610bc607895f094a09540028aaf152e06347e98ac3167a15e478484d51682085c597400583121bc437986ef12be3ec4002857d031a2a1a01dc1590026002c37786f1163229cc57d9047016a1cd476e803b08aa117422d8b15162e3e74486866115d24064483403b8026002c58c8a73208e02d439b87430e6a056457d808d007602840d68b11033e06cc574803f00161bc4379847b08de2c5458b8b5707ce2a3c1108115013506ce00582811621028601d86f10de605a4005819f162100ee0058aa700262c6453990470076004c0058b1914e6411c05a87350ec6002c588819b157a2ea456b403b815a02d439b8743001600ec553819115ad00ee0c4800b0dde1bc43798c8b02d206b40d98a8f00762d5c0508b15094a10da0d9c1890de21bcc005809b024a2b5c0c78abc816b002c37786f10de60dbc58a81b3200e3da4040808315d22a3c01e8189154e2c440218c8b02d202d421b41b380160dbc58a86ef0de2115422d8b1707da3ec45ef8aa71dc215f40c68abc82b3004c0ac818b84ea2c9a0acc27504da002c03081590dde198422a8b1115d6062c23f8b2a83471bbc37981b3139106863778a510de21c243798ef5108e2c84268850882b30184009864902b1062e01f86f30d56262416986ef1dee05f61128a5082b3196413a807c81e3415457a407d82fa0232025caf915da3ed457b401389021bbc330815901e216dc009807d0096002c313818b21a20a345758ad9162237fc595905305de00fc07d81cf05a638e425c80cf04b1062e00581a104ea15f40c58ae915ae2c7457d8abd09ce) (ReplayFast.packedGroup 6 0x2cfc01b859b0af20624561803d167a135401f8b030462072c56e403f84ea2c8a01ec6f1000a002c38287090d96023400886ef07de3f4c5ef8749152e2abc0788add022600f201bc00500161c1438486cb0de21bbc0ad808d00222b7401b8b3d07de3f4c5ef874902262a5c55780f1007b221c0da8156806f004456e85db167e001400587050e121b2c58b80fd0dde1bc4607815b094a019c2db86a90de6122426a8e75189a1f3c3e687cb07ca3bac3e3825b091e2cbc2ce8887015615e40b68acd1586326c7cf401d8dde1bc4384815b00ce0234008800500161c1422d801d0a4e00dc570803d189a2d1401a84dd00822bd401f818f0af22b12020c03515c2002c58c8011000a1aa437786f31dea3eb40978887166100fe570800b1632411c0338011000a1aa47c3812f0e7a2cc43d4888705e63b6c7d6829f161900f6570800b1632004437786f107de3f4c5ef87491532044c5588af5110e06440da88211661007637886ef011a116c25280110016166c2bc8189003a2c64562803d168a0fbc7e987491532030457a403d811a116c26e800b163206240c58b050462072c570401d802213b400286e1008e2e52008c0610de21bbc008804b0dbe1b6c00e8005085e149c10383ed1f16007c005827f0dc2338a008c01d00960184021803d000a004401f808d0dde1bc42938e46807f018401e8005003a012c02186db0de21b7c103859b0afa06240cf803f00ce002c56b8ab7154203f435c81d917462b9477582d309ce057201fc04b00c21bc42cd819f031200f4002801d00860044020800b01f6073c01f8aa70d722ad416984e704b100fe02181cf00c21bc42cd818900961b7c36d82070afa00f4002801d00ce002c85487350e721d8c5d18abd0d7200fc564401180161b6c37886df162a2b6c07e80110a4e081c2cd857d0312067c56091a31559004656d86db0de21b7c03482070b363f1c0cf810b155a004454a40698bb601a403a84df0ff62cd203acadb0bb601a4818857d1582063c0e7800b162a03f4169820105022bba034cadb039e002c58a80fd00ce2ccc35c84e31676082c1698eeb037a1f740348ac1026a063c0cf8ba3155901a656d81cf0de21bcc0cd85c90e1e2cb40ca89951f2e2ab2021c061011a012c01e801d000a1bbc36d86f10dbe01a4563857d040e010c5a0406995c6063c0e5800b16361ae45a582d301fa02340348b390082116412c8b4109c208345a3406980162c6c16986ef0de210bc25b84c5168e06a454d406189020072025c01d09022b64594804b007a007400286ef0de202340308527085e2c8422c857d1645018604681cf00162c4407e80670dde1c14378870900f6065c2be817f1f6e0adc5918459164210bc25b84a5022238045928569059643143a0404b803a00f40258041000a2ca40058abf1622076435c8b2b05a6139c067800b162203f412c404b803a20ac235803d00161bbc38286f10e122afc5888b211f620fb4217874915222f7c2528aeb056e0aa40e1404388b2149c2178b38807b00f4540801d000a1bbc378882b08d6010c293842f070e29e2021c46b14ce1bc42cd8a7503120764034800b14e600140cf8a6b14ca2e8c77586b9150600fe273820a807b2a0400e86f114ea00f42be8faf14f6138c036800b14e6001437786f10a5a149c2178a6b14f2073c1f386b91506082c77d844904ea069a01ec19b14e9007601e8a75007a0074533857d14f629fc002803f14f2115c003403f807a0074533819b0e0a1bc423d803e807b001401e80070e0a1bc422a803f8bde166a01ec00b000a1c1438486cb003a00f42c9857d033601f201ec6db0dbe2b14508882b011a243422e8ac080772ccc59b845b14f1007637887090016001432f865702e220ac21c87050d96243426586ef070e007201cc2cf00c229ba00ec00b000a197c38287090d9605c4415850f004200cc4868b3714f22c5459c84d903b200741188b0104ea2c8200ec6f10de606240c6816b1559004e0059047020a29ca003c65f0119001600280a10016004c823801d0312020c39e87a9016a0e641c8803b02b200e4003803d03460c0c16781a0800f0014046800b02b2020432c8039003a004c05090470312020c39b87310e6a010c033803b05fa012c0038b0500ea43fc5ad40078076010c0098005011a00742cc80b50722028400590470312020c01c80670e6a0be43798007005614140f68166800f0014046800b02b2020432c8013003a00ec02180a1208e062404187370e6200e40338735009600fc003807315a6021403a400785fa001c11682090699012e17c8ad115ea0f2c35580790095020614080b4807b1bcc4aa8a53131900e605a828100260014046801d0142002c823818901061cd43e280b507320e44021803b02b21bbc32c803900e600f45698ad100ea020470e80858026001400e804300761bec35580a10016411c0c480830e6a1ee42f991311f4e18c2040c6ab15ca2b44005870905420b0c3c5828f0f1217cc3348adf1e96183a01ec08d0b321bc4379807318ae430405b8c93019900e6002800b0142004c823801d0312020c39a876f15c23c84567401d816a010c00980a1000a023401d815900720a0432c801d010a2b8200ec00b208e00f4040873500ce1bc437986ab010a2b4c56882cf00ea0d8400e8f97132a07340c680ac810b)) (q (ReplayFast.packedGroup 6 0x7dc477838b12fe03f40898c571b11043e4d186f902262904406800522f2154c2db85ae820f164447740bf8cfa01f603e808306fa163c2c480be803f043c500837d000a041c5288675149e29546a9801f022e00c606b9132803f2804087810714a219d419f8589074a338c0a98213003e00c41498dce822f29544e489a3108a099419c897e820f29544e4908b06fa001419f83a10752041a087c37d000a019c52a89c9021e044e1d483af07420cfc4d141118b12286a087c07714a22804083c7ef149d03fe1e889c881fb176c2db9043214d02465288a010a16176c52a8091214e177a048ca5114aa293c82180911eed03ee50d8cb301f2249a07bc541149e168c4be89a30df23bc438883a90cc61ec44ed897e81e7162450c8a1a81e3249c09b813f11de165c50d40cf8cea0162066c15312fd03263bb83a281833f8c19f8239113d02d6060821d016a42fc51540c182a6262a05ad009125d02c631e864700a902ae7188e2d0b3e35da030c061038102865f48c19052a2f2a000c00101e5027e0008c8481370004756408f8002083a042c0011f81020e00084c281030004653407d80021c9a03dc001218d01e60008b8680ef0004830407580023182036c001141501a60008cda80cf0004733406180023f0a02dc0011f890166000870a80ab0004376404b80960d42029c98b14aa252c4ee8a5e809743fc068404980ae2602021c001034a33f201fc3990889004638e801280171a0c4c24005807e00444fb800b14660014024840f008501260058a331d5e28da021c02f141d00fe0a98973002227dc0058a33127a08941a586d50c26102c207808d0b16283a01bc40b000d002e32d8a391476004400589f6802300140088a390cb628cc01b8a37007e009c32d8049213a010c02f90688093009c01a80330042374c3648a3d1bb9010e84e8c13086900fe01385251f66237420c815302e900460008011146619dc51d8a370d060014804893d0052399c5eb89bc802328ec002803f002101062f8860e807f027c51b4037800200144298f811465001601b8591000900f62068006806f00dc047800480771034046403998a222d201bc03702a625cc0c4891b02a611cc5d08a0e806f1624002401d823a0992002c005137a28b448d80051d460d04695401380023962002ca3b0026001451b815312e60f7451c8683057d004e51d893d02a625cc00280131466058451b4013844a42041598072800b00144cc891b02a60b644b9401182a625cc4fd893c800b054c00289728017197404689f90219001648d89991852283a000c011000a002c382870900260074365848505060a2c0cc8277165600042be80370c5a2c8a00ec013000a1bbc00e8661051609dc1418627033200da009c03b007216dc008800500161c14384848700261b2c2f386570022002c38287090d9613fc06440138022001436d8012807715d401cc039000a121404684ff00ee20ac21d845e80730044002800b0dde1c1438486cb090e198414582770506189c008800b15d62cac55f8b29164e2c4400082d309ce07640828284806f0014005915d15d62c4400082291521004e13b81aa8023004414580048023007400880050dde1bc4384808d00262c9c01b8b23121a190459084390aea132c59489f30bba2b6201bcb2700f60624046800500da066455f803708ae2c8201bc0050dde1c14378870900aa10bc21a83e507de133408380f7050609dc15b8aeb00022b640248205022e051a009c10f09de443a008c01d00162c440098b27020a004400286ef0cc209dc14186270c8200045758b23059e08a410284d7152205248ae819915b2072c55f401d890e0012009c005090a13bc002810f0022002c58886ef0a6e0a0c02c866115d62c8c13b8627000208a480b8a9102221e5c81583e70f86419c59240118d721c140088b230aea17ba008c00b000a121c0468b11164e041435485db0dde1bc4384806d09ae115c5908bfb00aa10d42528bb715b20fbc28c84cd0f961ad412d8b1e800b004432f80048023007453a801d00221bc401b8a7b011a004c53c845714fe179c2bc8a67000a1ae454184e5001629cc169859b0312067c535829714c9004e00e8011002615e453340138dde1bc4217801d006e29ec036800b14e600143828709007600f4262805b1fa61b2c53f843500263f5c01c8a6d14fa13540058a7300220014354803f008229c476d86a70f52097c53b4041806a014a01fc011000a1aa4005870905420c5c1618145038e202201ec01d0dde1bc421784a5001629cc00286a914c600f454182d30f1a3f5c536403d94c61bbc378842f094a002c53980050d521c2435c84cd07de1d2413f8a6d0f1a0b3c1668a6f042629c201dc657000900de2ba8010803b00442ba808d0dde1bc400e8e47011a1bbc378842f00220014005803b162a2ccc2f386b915b6166c59d857903120b4c2728ac1046e2c8408b819f155900760468011000a1aa400584a5003a00dc22e8459167e2c5c35c8b430af20b4c561803d15e21e3454b84bb167a13840a18adc807b11641408b22806f02343788011000a002c01d8b151666179c07e86b90b362cec2bc818905a613945608d3f15950076252801100161bbc37886f3003a2c5c01b85e7098a166c54b81890fc60a841548c4f15e100de0058b170de21bbc384815b0022) (q (ReplayFast.packedGroup 6 0x2012023c0830cbe02341d4900902a6011c00280cf0cb6022c003809512f228547de840d106d0256003880b136e3a8c48c40818cb60e7414d82eb012a020c75f823b015202bc0178eb30032020421781e1176213cc27b8d4e81f33abc03840f5a1ce01c204dc34b1315022e32d802f00e2001c04d808b020605d204dc003008e0014670809918ca163466f823d026206ec0158f0d125d022e33a84cf01360b52043c01d132101e632b807280e3021c038865b14b901c604580870cf201e403886a91929021e038808700f203d4502808b01e73244009408781ea281404580790b1203cc04340f5811601e4038815e811701e42c5808d128e01c44e780f514ba022c523850d1ca903d64a3815301922612079c071139e297c8bc80471299022e2c48079944a01e40a9898520662e8203cc071139e297c07989a9075e01e404540f380f2458c1d4808b81e60a4203cc2a100e2273c52f888d02a6261403c89a9075e1be40458a47079a0f3c38a87130112099408081ed0b7a1a5c0a2408b80f226a40388153130a273c52f80830112297203cc08b000a458c1d4833f00e2273c0a989850f7e01e2045ca25011602b46f082908117289404580f9128e00a40458071139e291c49580f51d4621bc4c240f981f2291c03889cf01fa0d0449540fd81f216741c5898518a201c44e787bf01fa281207cca5f148e01c44e78bc5135103d603889cf0116291c4959033018707d4063408b8522297c03889cf144a150404580c313523144079c071139e251c80d8a5d0193196c062c9fb000d030e1d786f90185022e512854100e2273c52f808b13520ebc37c8153130a030e0908265065a0754389408b80e228944e78153130a297c045808314ba31443df8c17140a01cc3298591000e07e4056408b94622892043c003135101c6038800501e6030c0a989850116021c056408b81160ea406180c5037e07041d190bd20760f6a045c0c301e600040388a5f129a3aa404540c581e6030c03880050002291c52f80f9005e2892061c153130a24ac079808b220602b40618f53148d030e49580710186297c00285bb018a06bc2f040c382a62614045832d01860d32062c153020e2612061c92b02a626140798137015a3d4c0a98985125601c40798137026604f452f808b000a0a844468a47129a030c37c81b7101a169c2f183b30762403a061c32d14be1be4002888d148e25340f481f3101a1c441d890710b4a169c2a384e1049a0854102836a811725f44d44087805e43c45124071852203cc0388087015a24ac09b90ff0115021e061807112560314003858d144a021c50280c911fe2612064c3390729021e2c68a250186031400380f30cf601bc3a68086818703242c680c2819301c44958153130a087c08d80ac818701c410f829119862892045c74d135101c6079876101e6224c06180f3009e033c0388bbb0b6e206452e8a5f112613cc3b3829d201203244c086e507b64624039827501150316079889301ea043c49580f302a60c543a68969048216a4329898513521a647299103018a0a32087c0f302de26140878107820e288a087d009026208cc81941078e9a03ca07fcc17021903f65238a5f000a253447d40f382a603cc5238a271352261407e80ad0bf6162451240fd94be26a437c871d0b1a40fc01f80bf18d903ee0138f81000d03de37c87130752440c01f80ac81e7289c14885db005224ac07982a5144903ce4d4832d0bb600a44959101058d03c668680ee819b26a435d89aa817f0c8c624865302a60c8c00581d3000e2e8409d80ad0da606ca005c98b00162622059c677083a02ca050c8690009027e2a6800480ab0cfc02a40918b62001203ccebf00f1005e64c801680ff16b4002406f8da60232036c409011901864d589a90a922642000c065005e23947a983151956265438e801121b6163c046842f00fe060c1c3809f00ce018442481c1015202bc15c80011eae14dc077826b1b7e0bbc62485750aee01bc3138a3f10520d6c41386e9031e0df403680a0800317446df800109de161c330401f881a0452003c00702a602fa003c0cd015a054c4bf8007124e04dc00f80ff1391001e0a9897f019a02b400f810f0052290406680ad000a295401780fb14362804048911b000d03362c88005003e272452a8a410b1a429c07b8a1a813b168c7a68710803f033404e801f0792295407990a7114e45e407840f3813a001400f80f3124d007e52a83c901fa041c804801e820f295407e807d14a2250c80d8a5501fa01f45288a4f10e231444d140c79376271a05fc0bf013a2724493897f018e02b409b80ffa1fe17f2063c0bf124e25fc04e89c9018e286c09f821d1811031e0c48a16813b295405f8927013a031c0f78106818f033452a809d018e43fc078c9a318a20f3a063c0bf01e1027606383af13460cfc1d4815312fe027450d8de11dde23ba04eca41018e0ebc4d1815312fe02fc1e489270006250c07f8a51008e280404e8895142d031e05f8a411d46249a05fca55017e27241be80fc817f031c05f8028818f40242a985af0b66031c2d040cf8e36033a05fc1530e3a029c44180bf02222e141c9411192fe23bc1e4810f821e268c2fd8110817f044c05f806682270f2408789a3149e020c5288a55195a0ea437a410f9392387c19a89c881fb044c1e7810f1482) (ReplayFast.packedGroup 6 0xbc514409380a2001c8048a09014e011c03885f50126123466a4093814e01440498006814f40245048a4b00a2001c53080a7011e00bc0ac8ebd0a71013e0278819011e033400240a7a012298452580711412123402880a7000d04060a98038814f28243f0802f1d79024e02383a307420a3c375807100db21840ac4051a012196c03880a7012604ec028810114c2292c5048a2b091a1f840369129025d0406038865300e631242fc8d532132040209dc6530126196c038900900e6312484b813a8203282437b8100827717e450486f70cd20a3c2c4810193ea039c2a083a916a21b62073c2451411036e1d181e11fc9024e32d80a70046024c69e871f028605143fa81c1015203bc14c8095074a2f1c375834502b228bc84d40cd827604f45d840a7821a196c3138c4900e217e484c85a8812702440508005012e1b9c1fc86790032092c4b0862480a716440084045822a0562008c71d0126065c0088053020203dc056803f144e440c1a68351135a1b44068865b019a1c4a008c15300a60044049804480f3014c008809302a601e4022c71d032e011203cc0f70626063401f819880a700446df84ff01ee054c38e807102fa039c03c8f811aa2014a03cc0a701b601e2053c71d014e00446df90db012632ac1dd852102fa1a8c07b819501ce13fc0b9899502a61d9c68e810b038a30d42c48071015a194c624826b1aa228240368a2a832b009c003417d8022016c6df410182a6240407b803f144e065207bc71d1166054c01c80cf007e01f687f834d135626b436a832b0da20864038401182a600440cd8038802303dc1c6819d0022196c003803f184a0402008c19d0022054c4ae8071026a123403e895d02fa028c259419d82a6066c07b838d129e262c37c85b700161c420cdc09301ee0e340c685b7007e1c744d68d89032f0ea41f0401180d203dc1c6819702a6253c01f801103330d4447680d0832f054c2db818d1316002c6c64195a1fe240a07bc173012703dc15981530b12024c01f819512ba25ac2c7806d0ac9065607b858901260c54056803f031a26444cb919106a201b432880d0831b00fc87f4185a1fe26b2049c03f0e3a024c2c485d30bde0a1c19180ad07be33c405f81dd188a1ca466e40938126436c0c24093831a0f4c0a981850126208c00d8c58830b0c3c38e818517110636187871d1b263d846c9818c81ef162407b41699c66059c71d40f78646312423f807301ee05a40398323062a00fc51390ff1d6e26aa0b4c5b706460bd40a9803f0d5e2984073824502d20ea41438c2081ef0c8c17a815313162efc4c4403f81ee315c0a9803f031f262c09f892e807f054c2c48c571f2e0e4c01f83a91ea6289c05b86f9017e1c4a07bc58918ae054c7cb8f53123225ac0c78a2b144e02dc05f80f6831f054c2c48c5707263e5a0c6c5d11711045e08b8a068317320470c82a91bb504de09b89d11205061e06780088307094c2b58128820f24c47c8810682ff25744fd893880ab1c0c02a417d92ba196c01b800682eb16442c4896b1f2e158486c853f000905c60058e92808b05c45db81710cb6001c01c80450146257427f852d022212d20b8c039008a25740908955131624c44808989182e01cc0b8912f0b1225744b5904d00da194400341718e3a35f2022c12112aa1c7441e88fd061a17bc27f851d02e2253c022817505ea3d9a0bac6b3131105c64c586f900161c4a090c039126204844c4901b007224c4090898905fa05d405182ad051e0ea44c583af2106253a090c98b02e20f3c1d483af024105c601c81710cb6001c0ba80a312ba24040f788b70b32044425a84ff176d05d60b88175131205f448081ef0b2222da0bec039080224c20bac30d02e324044bc81f502e209c44c58f0d03c602420b8c979120200e41e8893082db023c002408d88c202320b5c4570119059e22c808c82bf116c046415d88ba02320adc50d011900162d7800482b316cc0024157892a00120a4c4990009051e24b8004828b173400241438b9e001209ec5d5000904ee2eb8004826b172c00241158ab20012047c5530009017e02f82bc80f3000489940658bda023a01cc03900f2262201cc039000e262c354806500e2002c08a80730dee44c409d81872099045609a8114827719ec409413593161aa40058039000e01c47618489222a3abc6a8895d07fe13fc78c406580e2262c01c8005000e1a0c761848d03fe257201cc65b1312194c01c898b00e201cc4ae8065026a25e4317900c826b142c61d40659aa6001201cc98b00e2196c09a806512aa40244c48871129e16444808039015904d632d898900e204d41628954826b196c1e4871f1f0104ce3298006825f19440394121a2c6253a03cc04700f2204400280cf12aa19d403b8979131604845e2894e8243011c8b1407980e2262c24489af00f1047687f895c8237266c00341178d062822089c58f070d00f601e91308223102c046410f8ada06740cf828c820f24c4080d0ff1265026e4ae82251271011e02386750136245a07ec5070119026e10f8153008e0ea432b807300e20e9419590d5013502561a383a48103196c003404780e2020c1d480cf0cbe0234023865b000e17d404091371009020604a800502a6011c32f808103810256023865b000e020c067865f00e20a3c1d48095005e0e1c7574095a122)))) (q (q (ReplayFast.packedGroup 6 0x3d4003407792f232dc48040598036162c67086610a96049c0588ce30cf632ba020c01b0006009c2c480648063054c015402d9a4225e2015c01b004e006c2c6802b000e162c0018589008200c4088802c8063016403b8c2500622572020c0ad13820ad40888137006344bc480402b815a006c003858b000600bc2c4802b1382044407c402b807200ac87f8cb7120500b604d861112b9009632b80248037162c00d85891d9e196c47485330006152c2b6858d0c4602b4018806504a600bc016915d0512062c6d8894103ee24d2018c01b037e006c018854b0ada187c042842d083e2602018c01b0b1a02b42a5856d0c46162c2c48ecf0cb623a4299802d22ba0a246d8896903163dea016ccd9180e06446d8401b8cb6163400d80411d1e00c4213858b0a96186c141828100f6048c039847f189209b40164041806219dc006402d82d200b2018c031003618840064031803600c42c68e8f0b16000c2c4853311d201940b7815519c500c6120801b8cb6017c018858b003619dc213814d0b123a546c880b3015a01cc37486e3191a01c46ea85b7010614f424480408107000c2c584270b1219dc6468075046a39cc085896919c501d6129823d1b5636b40b5816700ca1ca45d9401b8b12006c001805f0b1614cc474858d00cb094c11e8db08037006c1634057851e018200dc1890022162c2a5853311d2020c00d812300e9006e2c580830ad605bc02f81890036160c098854b06561b94374897105d2015c04380648107162c4748533031205bc02f81310ad6194c041825118920cac374862b05d2015c6448087869a028a041c18902de017c0aa8ce3074219e40424075989234ba02fc02f096100c6001805f00ea00bc2c680311f4101d6001858d024a3e8c7d087b101d2059421683a10dd20ba4193405f824a162c001908f0cee05342c48d911f422f1c32d8057216e339202acc25000d01064d7892f1962292a001c0410006152c4ce80548083054c0204059928230944bc4025804a01ca020c589004e152c02a80410262017c2c5858d150a009c1598071015a000c003823d1d5e064c0ae85e500b2250202fc58b004e152c02f858d010602b202fc0270a9601542f88007008201d42c6805f0c1e000c4a0858d015a009c47c8007022224e444a8cb7013213fc199408392f224044c58cb10b6e16ec0f1807e80ef02b465b88f88083152c2b683ff000e010402a40758a96046a032c8e90a663202030c06100e50146038848d12d6150489480730ca601440034025a262001a011d1910159003603a8065001a008c0128541004e01c403b89ad02a6262c196911d021901de013800d0046009403a806500e2000401480670a8201dc4c6810d19da0cac88e407780ea0194038804f05fe26ac638868d04ca09c203ac65b004d019619f83a10752013c013897d00ca406c530833f07420ea4013865300e64354038406593aa03fc4e9406180e2312415740238002008c81c8247004d01664e18401149100de01b817a80a3103c6cc8c770965009e0038001004d013e000801902a624c42c8858902f201165d0893a806b1c1c00080fa8067415c1e64025800224ec0a9896b004a28a400c8067136e0bf40198007044a41c44cb833f18d2000480d893a80670434000893b004a28a451586f70d0e00cc0338bd7136d00960a9896b00ee196c50a8025000d00ce50a800d145616ec8c340258002003449d8a2b13260cac16b402380ce00a2006c00d012e034c06e80df01c2008c048806717610036000800d0dce1ba43718074801b006400681350121003600c802500ce000400680051b4607043fa8033074a036c4dc80d9028e02ea019c8171d36051c44c8980801b006401280010dd604541d28e9119c612743408e9b000e07040068624804b05140b6401980520006027808300a2001c022800107460a3c03885f5201200ca000d009009e1fd4028800700e217d404180450002016404a4001809e020c0288001004a07847af83a9008a008c0038019006a21141e386e50dd20bbc1af807100e6312484b80e680b30a3c0194025809e16248048025009e000401187f5037e01644228c4706722d3202cc04f00a201140418007006b0cfc1d28071051e17d4019c66921e6045a012c045009e0004011805101d60f140ee81bf20121fd40198025003239b40a88253086e044c0554033809e1fd400080230106014401a803300ca1fe2022c1c1009e000401180af015201840a28045028603c2022c04f0002008c0578061028a02a40f0805902c6011462340618142001408a801880b3013c000802300a240240418007028a16847af81e100e21fec0b1905b07f603bc422808705de1b945308a090c9a312408f404fa012014400380710bea0184027804707421bac0ac848919a9013e030804f0e3e016404980a70745024e0308093010e029e15c81c0810f01c41d286eb0dca1ba419f8159000a12243fd80db10b626bc177864d00e50186804809300a2001c0388061019e011c3d891630072029c24680871365029e2fa8cd480c3014400380710bea402403080931492281c24680a713560cfc66783a4814f281c2468051000e17d437c8cd7014d0186804809300a2001c038868300c221744fe406180e21a0c028800701aa16ec35483a3074a0ea419f87150df20182053c6d90a82) (ReplayFast.packedGroup 6 0x292c1e482a1135a003c88180ad003a005c003905d0ca20ffc0ad86ad0d660d2c34288150119005e00d80cf14c201c42fa83150cb2086c0ad860f0d5a0ffc088803b022e074c33d87a300c60c5c04f8017021e38fc1278c82803b033c5308a4b1892018414783150f4635bc504401b8006002c000801b000e011c3d8916300720e84195834d016e430400e80248017000c013807102a6002a00fc2450e2601cc367801f0ac5009e0138071000200a4015892f13aa0d04525402b8036001c19f85f519de3dba014c027003601c4003802900e644c473583c10cf63af2014c02700e2054c00d8007000217d401c80291456009400f8836805300e419f800104321b440ef834c804f006c038800700020a84496889713a6009c0a980390662000c60d8a2906820d4441b8a49044e0ffc01d8509080e19ec29181410995009e00d800713a629844d5801d04e1006e080801b0aba009c32d802880370004038801b00560584497402b8cb601c400d802b005a0cfc1b0813f17e22fb45ea83311f061b54368821f009a0ffc10c905d13aa22740398c49225218cc76f83e903f500b6000892d14c22fb45ea83c1043e0ffc82e80728057006c03881611455006e03883490cb6002e005801a804f196c1a48071004e0cfc06081c8805328ac0a9803914c201c41a48027067e03040398cef1b75009e00580710006006e51489b7145621c44cb400b800200e4005813f00f9002e015892c8013002400580530051002e0048029001a006c01386710cee000c005815312ba01444c4400b8012009c0068671009e000c005802d145226dc4cb82fd067e00ca016c009005237840a7401b811e04d4002400b80120cb462b834c8013000c004801b001600b4017867300ce00c432d8037000d00c632d8007000624cc4818c5d132d00be005865b000e006c0048349000600bc0188037016e265c068840f069e1b54309403786920cb401b801d129600948844037869224d4860910880630d244c8809b20e100be029802d8016006c0048003005e00c401e865b000e00b401f893b044a00da01fc40f042208948018564805b0d24016811c807b002c034802e8063240c4cb89a1006201a44c840319266424c0f882fb015900be00180090692006c01780b7120626844c680c3126500be005800900060cb4017900313260202017d0ff0011002e005801b1356000c0048c1b21fd006e00580090692000c00d90030192038a00dc00300121c0c41780450016002400d802f125a274c2c881390159006e00d802f8cb6015200dc92d13a629245e080c6801700bc005801b067e1aa4004834900e200c4612800702960d4469c87ba8063000c7cb90c103020e44509901a805f289c00dc009003600bc499894b011224d2017c0090692000c0178025030900be004801b005600bc0188003132e3174003403184f62632017c3490006022486090fe805724bc48180891215006e015801b00e100ae0158070805b27d409f891080570024001803f1f7a0d2405b80250d0636dc2dd808f0b6e00ac039807f09123b0c099402b8bf244a466084890a7e46242db85bb00fd00960c78a2a8037002400d800f8daa0cac368800e80370d34004400f865a08644d6400b8006002480180448013054c0048657000625ac039865b007a001a004c00f13120024480898b003625e40f880ad043a253c37c800b231201cc32c80310bbd002e0f880ad131626242ee800b0e261ac41d485128037014c004400f931200244c5800f02ea16dc4be8da700e1003e4c58979001e023c2f085b70009003e78689788013000c4aa81210b6e25ac4808931131645e44a7833f001226241e882fd203610044bc83a9026a3aac0d883f1210500264808009001e07d42c88978801f0f3c1d48eee8013000c09085b712d624040568f9703de25940dd89790132028c42780bd0269000e012800302de00e4007821f0036279c00340038b1a1624012802f001e162c0018253047a0024141805b176601940af815d1b5a36ac2be8182804b16340128281001d009600d800f02a6152c1418043004e01742bf8128801f054c015802d008200bc0a98039004a003c2c580030b1a02b4024844b021101260ad817719e501062c5800f004a054c015802d008225240ad89408083006c0a9858b001e0094015802d018a00c64bc815b131100b62cb801080571634015400980360022015c025003600ac004c0f3001100ae001801b000e0094007858b00be1624129802d047a056c0dc8d8a804b16340a9802b19c20092015c01b02a6003c0018253004e162411e8d8b0056022c004402b8036001c001865700e617cc2c5854b01a200ac04d81030ce600c45c8856c806330e46468074805703f44bc89d11281003e0a9858d0006003c00d803100be00ac2c48253000e1c7c11e801300ee362a018c05b0061003e2c6805f0056010433d8589001d0106015805f020601042c48cdf193205540078013062a0b24065804907aa0162007c01b0006001c03b800e808300ac03c803100be00ac26283ff0036000c62a800700ee1852012c01b030e001c2c58025022205fa018c58d0062054c00d804100f2017c03d8085019e012a042c01b000e000c03bc0ad020e089403b404b8036001c00180711d5e0ffc66f81310106041c02581710371020e03e803880f7)) (q (ReplayFast.packedGroup 4 0x6c003875f043e2984284801300e6312400b82af02a60c541d4828f13123c4c12480228037004c00485a90ca6015a00bc0731892091200ac06f000d003601a800c8027006c004400b8e9a002a002c0e314a5000600d800101ae03ac14e86eb062a0ef41d18071051e0d143748ee902b212241f0870705920054174902d000d000600980d900360c2c14c87a300020b0405c802101da001408c40138036014c00e8017000b006c00986eb02b2168400240178052007419f86eb02a600e400b8027003e03bc0a48158803f006c067901300e21ba437286eb003e001c0158f1307c6056424487fb135e01cc13a864c80571bac147806c80530c5400d4027803a1bac00d8013028e0562009c0130cf60d1c37580cb0636055c0ac401f8dd20ba41a283470dd625a400a8158803b054c00e801f0002006c067807119da01cc00180e30566020a00fc01b0072033c00e807100021a0c0138029000e17d4341801b0002278c1478219210a0e7c37c83a900060b7400f89968053417432886ad07fe056c4748923084e2f5450a402780e2006c06783c90542009c003867900e21a0c35782f500ae0b0a013c0730bf21a0c0528c4121ce0bc43578b7500d60b3c811810509ae1e94096879107661a7200ec03900361d3400bc01b019e29840388001125e) (q (ReplayFast.packedGroup 3 0x3c005854310e60002005c009000e0d2401288a100150036004801500e20014354801300221a0c00681d2802b001c1a485bb004a436451540118026377c515800d816a0d64504400b869e087c00040078026006438e8011072603942f782f5017e13fc3588005800a196c00380050026033c0a98a0c800f001432f865b002900165308a29002e2924004800b13561be400285bb0a821514195809d00e10016004800b1356001c006889b0002087c0a980051311005e0298012800f281c51480710036001c3af801702a606e200bc153002e28a400d80070a12004c4c4919101ee02b432c83990255005e50380711452) (ReplayFast.packedGroup 1 0x180090202004c004874d002e001c0008a15124630a44d04001800e004c004874d06920014038800f0002003415d4001802600243a6800500e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34928 : (runProg 6 (evenMask 217) (s34928,get4 s34928 0) p34928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h77 h80 h84 h93 h94 h107 h108 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s34928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3974,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z784,(R (R Z5741 u60 60) u124 124),Z784,Z784⟩,⟨Z1714,(R Z6840 u28 28),Z1714,Z1714⟩,⟨(R u121 Z2535 121),Z7607,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4687 u60 60) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6018,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6996 u28 28),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2826⟩,⟨⟨(R u7 Z342 7),(R (R Z4950 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,Z6418,Z1202,Z1202⟩,⟨Z2035,(R Z7182 u77 77),Z2035,Z2035⟩,(R u121 Z3059 121)⟩,⟨⟨(R u107 Z529 107),(R Z5407 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1391,(R Z6748 u77 77),Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R Z7378 u77 77),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4114 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,(R (R Z5781 u60 60) u124 124),Z869,Z869⟩,⟨Z1750,Z6863,Z1750,Z1750⟩,⟨(R u116 Z2599 116),Z7712,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z269,(R (R (R Z4732 u60 60) u124 124) u127 127),Z269,Z269⟩,⟨Z1076,(R Z6110 u80 80),Z1076,Z1076⟩,⟨(R Z1922 u117 117),(R Z7063 u77 77),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z2874 u117 117)⟩,⟨⟨(R u1 Z401 1),(R Z5038 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1225 84),(R Z6538 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2061,Z7210,Z2061,Z2061⟩,Z3317⟩,⟨⟨(R u108 Z592 108),(R (R Z5492 u60 60) u124 124),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R u93 (R Z1496 u77 77) 93) u94 94) u125 125),(R Z6771 u77 77),(R (R (R u93 (R Z1496 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u77 77) 93) u94 94) u125 125)⟩,⟨Z2313,(R (R Z7434 u28 28) u80 80),Z2313,Z2313⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4361 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R (R Z5841 u60 60) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1787 u43 43),(R Z6891 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2645 116),(R Z7762 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4832,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),Z6202,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1960,Z7099,Z1960,Z1960⟩,Z2920⟩,⟨⟨Z460,(R (R Z5296 u60 60) u124 124),Z460,Z460⟩,⟨(R u121 Z1276 121),Z6642,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z7250 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R Z5634 u117 117),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1585,(R Z6792 u80 80),Z1585,Z1585⟩,⟨Z2415,(R Z7467 u80 80),Z2415,Z2415⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4559,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z6932 u80 80),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,(R (R u116 Z2713 116) u124 124)⟩,⟨⟨(R u71 Z326 71),(R (R Z4881 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z6330 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z7145,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z485,Z5375,Z485,Z485⟩,⟨Z1341,Z6726,Z1341,Z1341⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z7300 u77 77) u80 80),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3418⟩,⟨⟨(R u71 Z751 71),(R (R Z5685 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6813,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7543,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4010,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R (R (R Z5752 u60 60) u124 124) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,(R Z6845 u28 28),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z7636,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z189,(R (R Z4703 u60 60) u124 124),Z189,Z189⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6042 u80 80),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,Z7030,Z1871,Z1871⟩,Z2832⟩,⟨⟨(R u71 Z363 71),(R Z4987 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z6446,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2042,(R (R Z7192 u28 28) u80 80),Z2042,Z2042⟩,(R u126 Z3204 126)⟩,⟨⟨Z546,(R (R Z5415 u60 60) u124 124),Z546,Z546⟩,⟨(R u84 Z1422 84),Z6753,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7400 u80 80),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4226,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R (R Z5786 u60 60) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,Z6869,Z1756,Z1756⟩,⟨Z2626,(R Z7736 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z287,(R Z4747 u117 117),Z287,Z287⟩,⟨Z1088,(R Z6130 u28 28),Z1088,Z1088⟩,⟨Z1928,(R (R Z7072 u28 28) u80 80),Z1928,Z1928⟩,Z2878⟩,⟨⟨(R u65 Z422 65),(R (R Z5049 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,(R Z6558 u28 28),Z1232,Z1232⟩,⟨Z2071,Z7220,Z2071,Z2071⟩,Z3322⟩,⟨⟨Z621,(R (R (R Z5504 u60 60) u117 117) u124 124),Z621,Z621⟩,⟨Z1553,(R Z6776 u77 77),Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7444 u28 28) u80 80),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4462 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R (R Z5850 u60 60) u124 124),Z907,Z907⟩,⟨(R Z1791 u43 43),Z6895,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2649 116),Z7790,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4838,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1128 u94 94),Z6230,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,Z7112,Z1969,Z1969⟩,Z2924⟩,⟨⟨Z466,(R (R Z5310 u60 60) u124 124),Z466,Z466⟩,⟨Z1288,Z6670,Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z7267,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3378⟩,⟨⟨(R u7 Z707 7),(R (R Z5641 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z6797,Z1606,Z1606⟩,⟨(R Z2426 u43 43),(R Z7474 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4587 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z5966 u77 77),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1848,(R Z6938 u80 80),Z1848,Z1848⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z330 71),Z4886,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z6358,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z7153,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z489,Z5379,Z489,Z489⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6732 u77 77),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u108 Z2166 108),(R (R Z7306 u77 77) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3427⟩,⟨⟨Z762,(R (R Z5696 u60 60) u124 124),Z762,Z762⟩,⟨(R u1 Z1666 1),Z6821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2486 108),Z7558,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5768,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,Z6851,Z1732,Z1732⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7667,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4715 u60 60) u117 117) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1024,(R Z6062 u28 28),Z1024,Z1024⟩,⟨Z1894,Z7042,Z1894,Z1894⟩,Z2839⟩,⟨⟨(R u71 Z370 71),(R (R Z5010 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),(R Z6494 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2049,(R Z7196 u80 80),Z2049,Z2049⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z557,(R (R Z5462 u60 60) u124 124),Z557,Z557⟩,⟨(R u84 Z1428 84),Z6759,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7406 u80 80),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z890 u20 20),Z5825,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1760,Z6882,Z1760,Z1760⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7745 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z291,(R (R Z4782 u60 60) u124 124),Z291,Z291⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6150,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7079 u80 80),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z440,(R (R Z5206 u60 60) u124 124),Z440,Z440⟩,⟨(R u57 Z1245 57),Z6582,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2076,(R Z7238 u28 28),Z2076,Z2076⟩,Z3327⟩,⟨⟨Z654,(R (R Z5596 u60 60) u124 124),Z654,Z654⟩,⟨Z1571,(R Z6782 u80 80),Z1571,Z1571⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R Z7448 u28 28) u80 80),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4505 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R (R Z5860 u60 60) u124 124),Z917,Z917⟩,⟨(R u107 Z1808 107),(R Z6907 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u116 Z2695 116)⟩,⟨⟨(R u7 Z317 7),(R (R Z4847 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z6294 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u110 110),Z7122,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨Z473,Z5346,Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6715 u77 77),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),Z7275,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u7 Z716 7),(R (R Z5649 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6803,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2432 107),(R Z7491 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4643 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z5982,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1853 108),(R Z6943 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z2809 126)⟩,⟨⟨Z334,(R (R Z4896 u60 60) u124 124),Z334,Z334⟩,⟨(R u71 Z1174 71),Z6374,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z7164,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z493,(R Z5393 u117 117),Z493,Z493⟩,⟨Z1372,Z6737,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7331 u77 77),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3443⟩,⟨⟨Z771,(R (R (R Z5707 u60 60) u124 124) u127 127),Z771,Z771⟩,⟨(R u65 Z1694 65),(R Z6829 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z7588 u28 28),Z2507,Z2507⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5776,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,Z6857,Z1739,Z1739⟩,⟨(R u116 Z2589 116),(R Z7692 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z247,(R (R Z4722 u60 60) u124 124),Z247,Z247⟩,⟨(R u93 Z1051 93),Z6082,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1908,Z7048,Z1908,Z1908⟩,Z2848⟩,⟨⟨(R u1 Z392 1),(R (R Z5019 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),Z6514,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2054,Z7204,Z2054,Z2054⟩,(R u126 Z3304 126)⟩,⟨⟨(R u108 Z581 108),(R (R Z5486 u60 60) u124 124),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1437 84),(R Z6765 u77 77),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2286 108),(R Z7415 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z4303,Z35,Z35⟩,⟨Z897,(R (R Z5835 u60 60) u124 124),Z897,Z897⟩,⟨Z1764,Z6887,Z1764,Z1764⟩,⟨(R u116 Z2640 116),(R Z7751 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z295,Z4802,Z295,Z295⟩,⟨Z1112,Z6178,Z1112,Z1112⟩,⟨Z1953,Z7089,Z1953,Z1953⟩,(R u116 Z2910 116)⟩,⟨⟨Z453,(R (R Z5266 u60 60) u124 124),Z453,Z453⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6618,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2080,Z7243,Z2080,Z2080⟩,Z3353⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5626,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1580 93),(R Z6786 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2403,(R Z7461 u80 80),Z2403,Z2403⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R (R Z5866 u60 60) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R (R Z6922 u28 28) u77 77),Z1822,Z1822⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u71 Z321 71),(R (R Z4857 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z7132 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z479,(R (R Z5361 u60 60) u124 124),Z479,Z479⟩,⟨(R Z1336 u94 94),(R Z6721 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z7293 u77 77) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u7 Z723 7),Z5665,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R Z6808 u28 28),Z1650,Z1650⟩,⟨(R Z2451 u127 127),(R Z7524 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3753⟩⟩,⟨⟨⟨Z156,(R (R Z4665 u60 60) u124 124),Z156,Z156⟩,⟨(R u84 Z1007 84),Z5998,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1857,Z6965,Z1857,Z1857⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4935 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,Z6398,Z1191,Z1191⟩,⟨(R u71 Z2022 71),(R Z7177 u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z518 u43 43),(R (R Z5401 u60 60) u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,Z6742,Z1386,Z1386⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z7355 u28 28) u77 77),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3469⟩,⟨⟨Z779,Z5732,Z779,Z779⟩,⟨(R u65 Z1703 65),Z6834,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z7592 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3982,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5745 u60 60) u124 124),Z811,Z811⟩,⟨Z1717,(R Z6841 u28 28),Z1717,Z1717⟩,⟨(R u121 Z2541 121),Z7613,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4688 u60 60) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6026,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 Z1862 108),Z7009,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2827⟩,⟨⟨(R u7 Z343 7),(R (R Z4964 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),Z6422,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2036,(R Z7183 u77 77),Z2036,Z2036⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u107 Z535 107),(R (R Z5410 u60 60) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,(R Z6749 u80 80),Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R Z7383 u77 77),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4116 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R Z5782 u127 127),Z873,Z873⟩,⟨Z1751,Z6864,Z1751,Z1751⟩,⟨(R u116 Z2602 116),Z7713,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z270,Z4736,Z270,Z270⟩,⟨Z1077,Z6114,Z1077,Z1077⟩,⟨(R Z1923 u117 117),(R Z7068 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u1 Z402 1),(R (R Z5040 u60 60) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1226 84),(R Z6542 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2067,Z7216,Z2067,Z2067⟩,Z3318⟩,⟨⟨(R Z593 u80 80),(R (R Z5497 u60 60) u124 124),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R u93 (R Z1497 u77 77) 93) u94 94) u125 125),(R Z6772 u77 77),(R (R (R u93 (R Z1497 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1497 u77 77) 93) u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7436 u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4362 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z5842 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,Z6892,Z1788,Z1788⟩,⟨(R u116 Z2646 116),Z7769,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4834 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),Z6206,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1962,Z7100,Z1962,Z1962⟩,(R u116 Z2921 116)⟩,⟨⟨Z461,(R (R Z5301 u60 60) u124 124),Z461,Z461⟩,⟨(R u121 Z1277 121),Z6650,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),(R Z7252 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3373⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R Z5636 u60 60) u124 124),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u93 Z1590 93),Z6793,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2417,(R Z7468 u80 80),Z2417,Z2417⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z4566,Z87,Z87⟩,⟨(R u84 Z952 84),Z5954,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,(R Z6933 u80 80),Z1845,Z1845⟩,Z2731⟩,⟨⟨(R u71 Z327 71),Z4883,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z6338 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z7147,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z486,Z5376,Z486,Z486⟩,⟨Z1358,Z6728,Z1358,Z1358⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7301 u77 77) u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R Z5689 u117 117),(R (R Z754 u77 77) u80 80),(R (R Z754 u77 77) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6815,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7546,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4018,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5762,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z6847 u28 28),Z1724,Z1724⟩,⟨(R Z2556 u117 117),Z7640,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4704 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6046,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1874,(R Z7038 u80 80),Z1874,Z1874⟩,Z2834⟩,⟨⟨(R u71 Z364 71),(R (R Z4989 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,Z6466,Z1210,Z1210⟩,⟨Z2044,(R Z7193 u80 80),Z2044,Z2044⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z547,(R (R (R Z5417 u60 60) u124 124) u127 127),Z547,Z547⟩,⟨Z1423,(R Z6754 u28 28),Z1423,Z1423⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z7401 u28 28) u80 80),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4230,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z886 u20 20),(R (R (R Z5788 u60 60) u124 124) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1757,Z6871,Z1757,Z1757⟩,⟨Z2629,(R Z7741 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z288,(R (R Z4749 u60 60) u124 124),Z288,Z288⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6134,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R Z7074 u80 80),Z1931,Z1931⟩,Z2888⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5052 u60 60) u117 117) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z6566 u28 28),Z1235,Z1235⟩,⟨Z2072,Z7222,Z2072,Z2072⟩,Z3323⟩,⟨⟨(R Z625 u29 29),(R (R Z5506 u60 60) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1558,(R Z6778 u77 77),Z1558,Z1558⟩,⟨Z2332,(R (R Z7445 u28 28) u80 80),Z2332,Z2332⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4470,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R (R (R Z5852 u60 60) u124 124) u127 127),Z909,Z909⟩,⟨(R u107 Z1799 107),Z6896,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,Z7800,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z4841,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z6262 u77 77),Z1129,Z1129⟩,⟨(R Z1971 u110 110),(R Z7118 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2928⟩,⟨⟨Z467,(R (R (R Z5312 u60 60) u124 124) u127 127),Z467,Z467⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6706,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7269,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380⟩,⟨⟨(R u7 Z710 7),(R Z5642 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z6798,Z1614,Z1614⟩,⟨(R u107 Z2428 107),(R Z7480 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4635 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R Z5970 u80 80),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1849 108),(R Z6939 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z331 71),(R (R Z4887 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z6362 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z7155,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z490,(R (R Z5380 u60 60) u124 124),Z490,Z490⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6733 u80 80),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u108 Z2177 108),(R Z7321 u77 77),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3428⟩,⟨⟨Z764,(R (R Z5700 u60 60) u124 124),Z764,Z764⟩,⟨(R u1 Z1672 1),Z6822,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R Z7568 u28 28),Z2488,Z2488⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4042 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5770 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z6853,Z1734,Z1734⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7679,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4716 u60 60) u117 117) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u29 29),Z6066,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1898,(R Z7043 u28 28),Z1898,Z1898⟩,Z2840⟩,⟨⟨(R Z386 u80 80),Z5013,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1217,Z6498,Z1217,Z1217⟩,⟨Z2050,(R Z7197 u80 80),Z2050,Z2050⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z5467,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1431 84),Z6761,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7412 u80 80),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4283,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R (R Z5826 u60 60) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1761,Z6884,Z1761,Z1761⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7747 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z292,Z4791,Z292,Z292⟩,⟨Z1103,Z6158,Z1103,Z1103⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7082,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z446,(R (R Z5220 u60 60) u124 124),Z446,Z446⟩,⟨(R u57 Z1250 57),Z6602,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2077,Z7240,Z2077,Z2077⟩,Z3328⟩,⟨⟨Z657,(R (R Z5606 u60 60) u124 124),Z657,Z657⟩,⟨Z1572,(R (R Z6783 u28 28) u80 80),Z1572,Z1572⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R Z7450 u28 28) u80 80),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4506 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R Z5861 u127 127),Z928,Z928⟩,⟨Z1814,Z6909,Z1814,Z1814⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨(R u71 Z318 71),(R Z4848 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z6298 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z7123,Z1977,Z1977⟩,(R u57 Z2945 57)⟩,⟨⟨Z476,(R Z5348 u117 117),Z476,Z476⟩,⟨Z1317,(R Z6716 u80 80),Z1317,Z1317⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7278,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩,⟨⟨(R u7 Z719 7),(R (R Z5650 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z6805,Z1637,Z1637⟩,⟨(R u107 Z2434 107),Z7494,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4647 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5986,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1854 116),Z6952,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4899 u60 60) u117 117) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z6378,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z7166,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z499,(R (R Z5395 u60 60) u124 124),Z499,Z499⟩,⟨Z1373,(R Z6738 u28 28),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7346 u77 77),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3445⟩,⟨⟨Z773,Z5710,Z773,Z773⟩,⟨(R u65 Z1695 65),Z6830,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z7589 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4083,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z5777 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z6858,Z1743,Z1743⟩,⟨(R u116 Z2590 116),(R Z7696 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z263,(R (R Z4724 u60 60) u124 124),Z263,Z263⟩,⟨(R u93 Z1054 93),Z6090,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1919,Z7050,Z1919,Z1919⟩,Z2850⟩,⟨⟨(R u1 Z395 1),(R (R Z5034 u60 60) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1222,Z6522,Z1222,Z1222⟩,⟨Z2055,(R Z7205 u28 28),Z2055,Z2055⟩,(R u126 Z3305 126)⟩,⟨⟨(R u108 Z582 108),Z5488,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1443 u124 124),(R Z6766 u77 77),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z7416 u80 80),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4306 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R (R (R Z5837 u60 60) u124 124) u127 127),Z899,Z899⟩,⟨Z1765,Z6888,Z1765,Z1765⟩,⟨(R u116 Z2642 116),(R Z7753 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z296,Z4806,Z296,Z296⟩,⟨Z1114,Z6182,Z1114,Z1114⟩,⟨Z1954,Z7090,Z1954,Z1954⟩,(R u116 Z2911 116)⟩,⟨⟨Z456,(R (R Z5275 u60 60) u124 124),Z456,Z456⟩,⟨(R u121 Z1270 121),Z6626,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z7247,Z2081,Z2081⟩,Z3355⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5628 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1581 93),(R Z6787 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2404,(R Z7462 u80 80),Z2404,Z2404⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4542,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5868 u60 60) u124 124) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R Z6924 u77 77),Z1825,Z1825⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u71 Z322 71),Z4860,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z6318 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),(R Z7134 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z481,Z5363,Z481,Z481⟩,⟨(R Z1337 u94 94),Z6723,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2128 121),(R (R Z7294 u77 77) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u7 Z725 7),Z5666,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6809,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2454,(R Z7526 u28 28),Z2454,Z2454⟩,Z3754⟩⟩,⟨⟨⟨Z159,(R (R Z4666 u60 60) u124 124),Z159,Z159⟩,⟨(R u84 Z1008 84),Z6002,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6993 u28 28),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z339 7),Z4944,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,Z6406,Z1196,Z1196⟩,⟨(R u71 Z2023 71),(R (R Z7178 u28 28) u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z519 u43 43),Z5403,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1388,Z6743,Z1388,Z1388⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z7356 u28 28) u77 77),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3470⟩,⟨⟨Z780,(R Z5734 u117 117),Z780,Z780⟩,⟨(R u65 Z1704 65),Z6836,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R Z7594 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5748 u60 60) u117 117) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,(R Z6842 u28 28),Z1718,Z1718⟩,⟨(R u121 Z2542 121),Z7626,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u84 Z181 84),Z4698,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1013 84),Z6030,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1863 116),Z7013,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2829⟩,⟨⟨(R u7 Z344 7),Z4985,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),Z6430,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2038,(R Z7187 u77 77),Z2038,Z2038⟩,(R u126 Z3200 126)⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5413 u60 60) u117 117) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,Z6750,Z1393,Z1393⟩,⟨(R u107 Z2233 107),(R Z7391 u77 77),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R (R (R Z5784 u60 60) u117 117) u124 124),Z882,Z882⟩,⟨Z1752,Z6866,Z1752,Z1752⟩,⟨Z2611,(R Z7733 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z271,Z4745,Z271,Z271⟩,⟨Z1079,Z6118,Z1079,Z1079⟩,⟨Z1924,(R Z7069 u80 80),Z1924,Z1924⟩,(R Z2876 u127 127)⟩,⟨⟨(R u65 Z415 65),(R Z5041 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z6546 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2068,(R Z7217 u28 28),Z2068,Z2068⟩,Z3319⟩,⟨⟨Z603,(R (R Z5501 u60 60) u124 124),Z603,Z603⟩,⟨(R (R (R u93 (R Z1498 u77 77) 93) u94 94) u125 125),(R Z6773 u77 77),(R (R (R u93 (R Z1498 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u77 77) 93) u94 94) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7437 u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4363 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R (R Z5845 u60 60) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1789 u43 43),Z6893,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2647 116),Z7771,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4836 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),Z6214,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,Z7102,Z1963,Z1963⟩,(R u116 Z2922 116)⟩,⟨⟨Z462,(R (R Z5305 u60 60) u124 124),Z462,Z462⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6654,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2093 57),(R Z7256 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3375⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5637 u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u93 Z1591 93),Z6795,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2423 u43 43),(R Z7469 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3661⟩⟩,⟨⟨⟨Z88,(R Z4575 u117 117),Z88,Z88⟩,⟨Z958,Z5958,Z958,Z958⟩,⟨(R u108 Z1846 108),(R Z6935 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2735⟩,⟨⟨(R u71 Z328 71),Z4884,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z6346 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z7149,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z487,Z5377,Z487,Z487⟩,⟨(R (R Z1362 u28 28) u155 155),Z6730,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z7302 u77 77) u80 80),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z759,(R (R Z5691 u60 60) u124 124),Z759,Z759⟩,⟨Z1659,Z6817,Z1659,Z1659⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7547,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4022,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5764 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z6848,Z1726,Z1726⟩,⟨Z2560,(R Z7645 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4713 u60 60) u117 117) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),Z6050,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,Z7039,Z1879,Z1879⟩,Z2836⟩,⟨⟨(R u71 Z366 71),(R Z4990 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z6474,Z1212,Z1212⟩,⟨Z2047,(R Z7194 u80 80),Z2047,Z2047⟩,Z3228⟩,⟨⟨Z548,(R (R Z5441 u60 60) u124 124),Z548,Z548⟩,⟨(R u84 Z1425 84),Z6756,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7403 u80 80),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4246 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R (R Z5821 u60 60) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,Z6875,Z1758,Z1758⟩,⟨Z2632,(R Z7742 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z289,(R Z4750 u127 127),Z289,Z289⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6138,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z7075 u80 80),Z1937,Z1937⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),(R (R Z5054 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z6570,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2073,Z7226,Z2073,Z2073⟩,Z3325⟩,⟨⟨Z652,(R (R (R Z5508 u60 60) u124 124) u127 127),Z652,Z652⟩,⟨Z1559,(R Z6779 u80 80),Z1559,Z1559⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7446 u28 28) u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R (R Z5855 u60 60) u124 124),Z910,Z910⟩,⟨Z1803,Z6898,Z1803,Z1803⟩,⟨Z2665,Z7809,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),Z4842,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z6266 u77 77),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u110 110),Z7120,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨Z470,(R Z5323 u117 117),Z470,Z470⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6713,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),Z7271,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨(R u7 Z713 7),(R (R Z5645 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6799,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2429,(R Z7482 u80 80),Z2429,Z2429⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4641 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5974,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1850 116),(R Z6940 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z332 71),(R Z4888 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z6366,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z7157,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z491,(R Z5381 u127 127),Z491,Z491⟩,⟨(R (R Z1366 u28 28) u155 155),Z6734,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R Z2187 u110 110),(R (R Z7322 u28 28) u77 77),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3430⟩,⟨⟨Z768,(R (R (R Z5703 u60 60) u117 117) u124 124),Z768,Z768⟩,⟨(R u65 Z1689 65),Z6824,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2497 108),(R Z7578 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5772 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z6855,Z1735,Z1735⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7689 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z6070,Z1046,Z1046⟩,⟨Z1899,Z7045,Z1899,Z1899⟩,Z2842⟩,⟨⟨Z387,Z5015,Z387,Z387⟩,⟨(R u84 Z1219 84),Z6502,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,(R Z7199 u80 80),Z2052,Z2052⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z575,(R Z5469 u117 117),Z575,Z575⟩,⟨Z1432,Z6763,Z1432,Z1432⟩,⟨(R u108 Z2279 108),(R (R Z7413 u28 28) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4287,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R (R Z5830 u60 60) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1762,(R Z6885 u77 77),Z1762,Z1762⟩,⟨(R (R Z2636 u52 52) u179 179),(R Z7748 u28 28),(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨Z293,Z4793,Z293,Z293⟩,⟨Z1105,Z6166,Z1105,Z1105⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7084,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u116 Z2905 116)⟩,⟨⟨Z450,(R (R Z5245 u60 60) u124 124),Z450,Z450⟩,⟨(R u57 Z1251 57),Z6606,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2078,Z7241,Z2078,Z2078⟩,Z3351⟩,⟨⟨Z663,(R Z5613 u117 117),Z663,Z663⟩,⟨(R Z1574 u29 29),(R Z6784 u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2347 u77 77) u125 125),(R (R Z7452 u28 28) u80 80),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4508 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R (R (R Z5862 u60 60) u124 124) u127 127),Z932,Z932⟩,⟨Z1818,Z6910,Z1818,Z1818⟩,(R u116 Z2698 116)⟩,⟨⟨(R u71 Z319 71),Z4852,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z6302 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R Z7128 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z477,(R (R Z5350 u60 60) u124 124),Z477,Z477⟩,⟨Z1322,Z6718,Z1322,Z1322⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7284,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5652 u60 60) u124 124) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1639,Z6806,Z1639,Z1639⟩,⟨(R u107 Z2438 107),Z7505,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5990 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u108 Z1855 108),(R Z6961 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4901 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z6382,Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R (R Z7173 u77 77) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3018⟩,⟨⟨Z514,Z5397,Z514,Z514⟩,⟨Z1375,Z6740,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7352 u77 77),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3446⟩,⟨⟨Z774,(R (R Z5715 u60 60) u124 124),Z774,Z774⟩,⟨(R u65 Z1698 65),Z6831,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z7590 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z5778 u127 127),Z859,Z859⟩,⟨Z1744,Z6860,Z1744,Z1744⟩,⟨Z2596,Z7705,Z2596,Z2596⟩⟩,⟨⟨Z267,(R (R (R Z4729 u60 60) u124 124) u127 127),Z267,Z267⟩,⟨(R u93 Z1060 93),Z6098,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1920 u117 117),(R (R Z7058 u28 28) u77 77),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u1 Z396 1),Z5036,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1223,Z6530,Z1223,Z1223⟩,⟨Z2058,Z7207,Z2058,Z2058⟩,(R u126 Z3306 126)⟩,⟨⟨(R u108 Z587 108),(R Z5490 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u93 Z1484 93),(R (R Z6769 u28 28) u77 77),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2295,(R Z7418 u80 80),Z2295,Z2295⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4308 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R Z5839 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,Z6889,Z1768,Z1768⟩,⟨(R u116 Z2643 116),(R Z7754 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z297,(R (R Z4811 u60 60) u124 124),Z297,Z297⟩,⟨Z1118,Z6190,Z1118,Z1118⟩,⟨Z1956,Z7096,Z1956,Z1956⟩,(R u116 Z2916 116)⟩,⟨⟨Z457,(R (R Z5290 u60 60) u124 124),Z457,Z457⟩,⟨(R u121 Z1271 121),Z6630,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,(R Z7248 u28 28),Z2082,Z2082⟩,Z3357⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),(R (R Z5630 u60 60) u124 124),(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨(R u93 Z1582 93),(R Z6788 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2409,(R Z7463 u80 80),Z2409,Z2409⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4546 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5869 u60 60) u117 117) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,(R Z6925 u77 77),Z1831,Z1831⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u71 Z324 71),Z4862,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z6322 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z7136 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z483,(R (R Z5371 u60 60) u124 124),Z483,Z483⟩,⟨(R Z1339 u94 94),Z6724,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2136,(R (R (R Z7297 u28 28) u77 77) u80 80),Z2136,Z2136⟩,Z3415⟩,⟨⟨(R u71 Z748 71),(R Z5668 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),Z6810,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2463,Z7539,Z2463,Z2463⟩,Z3756⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4667 u60 60) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6006,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 Z1859 108),(R Z6994 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2821 u117 117)⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z6410 u28 28),Z1197,Z1197⟩,⟨Z2024,(R Z7179 u77 77),Z2024,Z2024⟩,(R (R Z3043 u43 43) u60 60)⟩,⟨⟨Z525,Z5405,Z525,Z525⟩,⟨Z1389,Z6745,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7370 u77 77),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3471⟩,⟨⟨Z782,(R (R Z5736 u60 60) u124 124),Z782,Z782⟩,⟨Z1706,Z6838,Z1706,Z1706⟩,⟨(R u57 Z2525 57),(R Z7596 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5750 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R Z6843 u28 28),Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R Z7633 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4702 u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6034,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7016,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2830⟩,⟨⟨(R u71 Z361 71),Z4986,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),Z6438,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2041,(R Z7189 u80 80),Z2041,Z2041⟩,(R u126 Z3201 126)⟩,⟨⟨Z540,(R (R Z5414 u117 117) u127 127),Z540,Z540⟩,⟨Z1421,Z6751,Z1421,Z1421⟩,⟨(R u107 Z2241 107),(R Z7398 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4214,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R (R Z5785 u117 117) u127 127),Z884,Z884⟩,⟨Z1755,Z6868,Z1755,Z1755⟩,⟨Z2613,(R Z7734 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z286,Z4746,Z286,Z286⟩,⟨Z1082,Z6126,Z1082,Z1082⟩,⟨Z1925,(R Z7071 u80 80),Z1925,Z1925⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z5045 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,(R Z6550 u28 28),Z1228,Z1228⟩,⟨Z2070,Z7219,Z2070,Z2070⟩,Z3321⟩,⟨⟨(R Z620 u29 29),(R Z5502 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z6774 u77 77),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7439 u80 80),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4426,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5848 u60 60) u117 117) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1790 u43 43),Z6894,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2648 116),Z7777,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4837 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),Z6222,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1966,Z7106,Z1966,Z1966⟩,(R u116 Z2923 116)⟩,⟨⟨Z465,(R (R (R Z5308 u60 60) u117 117) u124 124),Z465,Z465⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6662,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2100 57),Z7265,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3376⟩,⟨⟨Z705,(R Z5639 u117 117),Z705,Z705⟩,⟨(R Z1604 u127 127),(R Z6796 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2425,(R Z7471 u80 80),Z2425,Z2425⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4582 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5962,Z969,Z969⟩,⟨(R u116 Z1847 116),(R (R Z6936 u28 28) u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z329 71),(R Z4885 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z6350,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z7152,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z488,(R Z5378 u117 117),Z488,Z488⟩,⟨(R (R Z1363 u28 28) u155 155),Z6731,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u108 Z2164 108),(R (R Z7304 u77 77) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3425⟩,⟨⟨Z761,(R Z5692 u127 127),Z761,Z761⟩,⟨(R u1 Z1663 1),Z6818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2485 108),Z7549,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4026,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5766 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z6849,Z1729,Z1729⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7647 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4714 u60 60) u117 117) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z6058,Z1023,Z1023⟩,⟨Z1893,Z7040,Z1893,Z1893⟩,Z2838⟩,⟨⟨(R u71 Z367 71),(R (R Z5000 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1213 84),Z6482,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2048,(R Z7195 u80 80),Z2048,Z2048⟩,Z3231⟩,⟨⟨Z551,(R (R Z5452 u60 60) u124 124),Z551,Z551⟩,⟨Z1426,Z6757,Z1426,Z1426⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7404 u80 80),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4248 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z888 u20 20),(R Z5822 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1759,Z6877,Z1759,Z1759⟩,⟨Z2633,(R Z7743 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z290,Z4769,Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6142,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7077 u80 80),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5056 u60 60) u124 124) u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u57 Z1244 57),Z6574,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2074,Z7233,Z2074,Z2074⟩,Z3326⟩,⟨⟨Z653,(R Z5594 u117 117),Z653,Z653⟩,⟨Z1560,(R Z6780 u80 80),Z1560,Z1560⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R Z7447 u28 28) u80 80),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R (R (R Z5858 u60 60) u117 117) u124 124),Z915,Z915⟩,⟨(R u107 Z1805 107),Z6900,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2693 116),Z7847,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4846,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z6274 u77 77),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),Z7121,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2940 57)⟩,⟨⟨Z472,(R (R Z5325 u60 60) u124 124),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6714,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z7273,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5648 u60 60) u117 117) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6801,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2431,(R Z7487 u80 80),Z2431,Z2431⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4642 u60 60) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z5978,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6941 u80 80),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨(R u71 Z333 71),(R (R Z4892 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z6370,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z7158,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z492,Z5391,Z492,Z492⟩,⟨Z1370,Z6735,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7325 u77 77),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3441⟩,⟨⟨Z770,(R (R Z5705 u60 60) u124 124),Z770,Z770⟩,⟨(R u65 Z1692 65),Z6826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u80 80) u110 110),Z7581,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4058,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5774,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1736,Z6856,Z1736,Z1736⟩,⟨(R u116 Z2587 116),(R Z7690 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4721 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u29 29),Z6074,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1902,Z7046,Z1902,Z1902⟩,Z2843⟩,⟨⟨(R u1 Z389 1),(R Z5017 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),Z6506,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2053,(R Z7201 u80 80),Z2053,Z2053⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u108 Z576 108),(R (R Z5471 u60 60) u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1434 84),(R (R Z6764 u77 77) u80 80),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2281 108),(R Z7414 u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4299 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,(R (R (R Z5833 u60 60) u117 117) u124 124),Z895,Z895⟩,⟨Z1763,(R Z6886 u80 80),Z1763,Z1763⟩,⟨(R (R Z2638 u52 52) u179 179),(R Z7749 u28 28),(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩⟩,⟨⟨Z294,(R (R Z4797 u60 60) u124 124),Z294,Z294⟩,⟨Z1108,(R Z6174 u80 80),Z1108,Z1108⟩,⟨Z1951,Z7088,Z1951,Z1951⟩,(R u116 Z2909 116)⟩,⟨⟨Z452,(R (R Z5256 u60 60) u124 124),Z452,Z452⟩,⟨(R u121 Z1265 121),Z6610,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2079,Z7242,Z2079,Z2079⟩,Z3352⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5615 u60 60) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u29 29),(R Z6785 u80 80),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2401,(R Z7458 u80 80),Z2401,Z2401⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R (R Z5864 u60 60) u117 117) u124 124),Z935,Z935⟩,⟨Z1819,Z6912,Z1819,Z1819⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u71 Z320 71),Z4856,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z6306 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R Z7130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z478,(R Z5359 u117 117),Z478,Z478⟩,⟨Z1328,Z6720,Z1328,Z1328⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7286,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩,⟨⟨(R u7 Z722 7),(R (R Z5661 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z6807,Z1641,Z1641⟩,⟨(R u107 Z2440 107),(R Z7522 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3750⟩⟩,⟨⟨⟨Z141,(R Z4659 u117 117),Z141,Z141⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5994,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1856 116),Z6964,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4903 u60 60) u124 124) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z6390,Z1184,Z1184⟩,⟨(R u71 Z2021 71),(R Z7175 u77 77),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z515 u43 43),(R Z5399 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1379,Z6741,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z7354 u28 28) u77 77),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3449⟩,⟨⟨Z777,(R (R Z5730 u60 60) u124 124),Z777,Z777⟩,⟨(R u65 Z1701 65),Z6832,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2515 57),(R Z7591 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5780,Z864,Z864⟩,⟨Z1746,Z6862,Z1746,Z1746⟩,⟨(R u116 Z2598 116),Z7707,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z268,(R (R (R Z4730 u60 60) u124 124) u127 127),Z268,Z268⟩,⟨(R Z1072 u117 117),Z6102,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),(R Z7061 u77 77),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u1 Z398 1),Z5037,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z6534 u28 28),Z1224,Z1224⟩,⟨Z2059,Z7208,Z2059,Z2059⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u108 Z588 108),Z5491,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6770 u77 77),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2310,(R Z7422 u80 80),Z2310,Z2310⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4311 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5840,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,Z6890,Z1771,Z1771⟩,⟨(R u116 Z2644 116),(R Z7760 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z298,Z4831,Z298,Z298⟩,⟨Z1121,(R Z6194 u28 28),Z1121,Z1121⟩,⟨Z1957,(R Z7097 u28 28),Z1957,Z1957⟩,(R u116 Z2917 116)⟩,⟨⟨Z459,(R Z5294 u117 117),Z459,Z459⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6634,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2083,(R Z7249 u28 28),Z2083,Z2083⟩,Z3359⟩,⟨⟨(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),Z5632,(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1584,(R Z6790 u80 80),Z1584,Z1584⟩,⟨Z2411,(R Z7465 u80 80),Z2411,Z2411⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4548 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R (R (R (R Z5871 u60 60) u117 117) u124 124) u127 127),Z943,Z943⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z6927 u77 77),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u71 Z325 71),(R (R Z4866 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z6326 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z7140,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z484,Z5374,Z484,Z484⟩,⟨(R Z1340 u94 94),Z6725,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R Z7298 u77 77) u80 80),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨(R u71 Z749 71),(R (R Z5670 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6811,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7541,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3757⟩⟩,⟨⟨⟨Z163,(R (R Z4686 u60 60) u124 124),Z163,Z163⟩,⟨(R u84 Z1010 84),Z6010,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1860 116),(R Z6995 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2825⟩,⟨⟨(R u7 Z341 7),(R Z4948 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,Z6414,Z1198,Z1198⟩,⟨Z2030,(R Z7181 u77 77),Z2030,Z2030⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u107 Z526 107),(R (R Z5406 u60 60) u124 124),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1390,Z6747,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7377 u77 77),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3472⟩,⟨⟨Z783,(R Z5737 u127 127),Z783,Z783⟩,⟨Z1712,(R Z6839 u28 28),Z1712,Z1712⟩,⟨Z2530,Z7605,Z2530,Z2530⟩,(R (R Z3967 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34928 ok34928)
