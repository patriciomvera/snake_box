import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s21800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486484168583169130568) (lf 155653) (lf 155653)) (node (lf 792728653582860428) (lf 1130525565817438282) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769429) (lf 8781532989073698357310) (lf 66526963769429) (lf 66526963769429)) (lf 3178857)) (node (node (lf 1140957193) (lf 8855464099248444571744) (lf 1140957193) (lf 1140957193)) (node (lf 3557179412) (lf 693631315408535564) (lf 3557179412) (lf 3557179412)) (lf 57731139264581) (lf 1409068)) (node (node (lf 18143888236565) (lf 138004682096660) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 13288128532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 909391) (lf 8855392017465150701620)) (node (node (lf 1351717) (lf 1130525563401519142) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 7231979450987862016036) (lf 5302231115) (lf 5302231115)) (lf 2056411) (lf 125359358771296))) (node (node (node (lf 2483101701) (lf 136353133035596) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 6051162634893771505672) (lf 11879702699) (lf 11879702699)) (node (lf 136354006204616) (lf 1071961172301643838) (lf 136354006204616) (lf 136354006204616)) (lf 7527082315773431414812)) (node (node (lf 3422773267) (lf 134702523547656) (lf 3422773267) (lf 3422773267)) (node (lf 34088820293658) (lf 7010555458514021908492) (lf 34088820293658) (lf 34088820293658)) (lf 65427989127239) (lf 8265096202707324796972)) (node (node (lf 2080595991) (lf 1130534358420930582) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 12349259798) (lf 112713432342661) (lf 112713432342661)) (lf 132507124990128) (lf 8855473082258443518004)) (node (node (lf 8412526040113556504708) (lf 1130534359763107882) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167988748) (lf 108862791794726) (lf 5167988748) (lf 5167988748)) (lf 3252619) (lf 116560715481146))) (node (node (node (lf 13490004101) (lf 8855419056655101018196) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 828750301493461000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510338139) (lf 14496366680) (lf 6510338139) (lf 6510338139)) (lf 105563585773596)) (node (node (lf 10604437650) (lf 1130507969470382092) (lf 10604437650) (lf 10604437650)) (node (lf 105565935583406) (lf 101165136265236) (lf 105565935583406) (lf 105565935583406)) (lf 57731273498697) (lf 116560312827956)) (node (node (lf 1318945) (lf 1130507970812559392) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347394) (lf 7453232291282698944544) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2056439) (lf 123158187999296)) (node (node (lf 12416491657) (lf 2056376) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 12349472816) (lf 7449731143) (lf 7449731143)) (lf 3227927) (lf 116561118134336))) (node (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 118756383326216) (lf 16174686353) (lf 16174686353)) (lf 123710025179297) (lf 8855464061865049227292)) (node (node (lf 10404368998033204142098) (lf 138000520839188) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115624272032) (lf 792723697592205332) (lf 106115624272032) (lf 106115624272032)) (lf 7382777898) (lf 8265042163909842763828)) (node (node (lf 1008911880453079184) (lf 1130507971080994852) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 130852622024736) (lf 57729259986953) (lf 57729259986953)) (lf 991351) (lf 1736788)) (node (node (lf 102266125508770) (lf 16845930564) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569875) (lf 1071961177267748926) (lf 14698569875) (lf 14698569875)) (lf 3195179) (lf 7822338331533634011208)))) (node (node (node (node (lf 548899) (lf 8855473093253559795784) (lf 548899) (lf 548899)) (node (lf 1062946280693858444) (lf 16846143582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901717) (lf 891817186803892286) (lf 8120901717) (lf 8120901717)) (lf 3285391)) (node (node (lf 3288604689) (lf 9150621013826612281444) (lf 3288604689) (lf 3288604689)) (node (lf 134152768102578) (lf 7305631306099873546252) (lf 134152768102578) (lf 134152768102578)) (lf 55531914428452) (lf 7822257251347178405932)) (node (node (lf 17594132414476) (lf 1130493676490096662) (lf 17594132414476) (lf 17594132414476)) (node (lf 55530505183301) (lf 14898937876) (lf 55530505183301) (lf 55530505183301)) (lf 131957436235982) (lf 131953475846196)) (node (node (lf 10773348923200854310916) (lf 1130534359494672422) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813212455107) (lf 107763145932836) (lf 113813212455107) (lf 113813212455107)) (lf 16779215084) (lf 126459138850916))) (node (node (node (lf 4630618117) (lf 9150593979034708475980) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 675614712372822024) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 122058944790596) (lf 52232909840411) (lf 52232909840411)) (lf 9150395794262824747036)) (node (node (lf 14161207443) (lf 16442785800) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 12349177868) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 127008828350631) (lf 136350985551916)) (node (node (lf 6375596055) (lf 1130507970409906202) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 111060741341206) (lf 125908377247941) (lf 125908377247941)) (lf 974947) (lf 116560715481146)) (node (node (lf 161635054764071) (lf 1130514568956166192) (lf 161635054764071) (lf 161635054764071)) (node (lf 112713566560397) (lf 7010555475006696325162) (lf 112713566560397) (lf 112713566560397)) (lf 3211529) (lf 9150539925943575281722))) (node (node (node (lf 42333143932933) (lf 9150593983432754987092) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702701) (lf 6493992579054663139336) (lf 11879702701) (lf 11879702701)) (node (lf 123160269373646) (lf 999917871512141912) (lf 123160269373646) (lf 123160269373646)) (lf 8412634117704157593628)) (node (node (lf 1543675913) (lf 1130525561656688652) (lf 1543675913) (lf 1543675913)) (node (lf 105015844126878) (lf 882790193923571732) (lf 105015844126878) (lf 105015844126878)) (lf 66528037642341) (lf 126455917625396)) (node (node (lf 53330676293661) (lf 16442982432) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007083520195) (lf 855785095008075808) (lf 127007083520195) (lf 127007083520195)) (lf 2056419) (lf 1638472)) (node (node (lf 101166211170440) (lf 16845832296) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714443) (lf 7969849220534656024624) (lf 16040714443) (lf 16040714443)) (lf 3277083) (lf 8855392024062220468288))) (node (node (node (lf 918828892453732493) (lf 131956697071716) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3959857203) (lf 1071931485487693832) (lf 3959857203) (lf 3959857203)) (lf 15101264032) (lf 7527082324569524437036)) (node (node (lf 120407194837147) (lf 138001460477972) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 91266444738580) (lf 4765294659) (lf 4765294659)) (lf 16175177933) (lf 7822338320538517733428)) (node (node (lf 2885984291) (lf 16443015204) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 828755800930730020) (lf 57730333745161) (lf 57730333745161)) (lf 16645021926) (lf 126458065109076)) (node (node (lf 26941055131661) (lf 1130534361507938372) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 972888582535184458) (lf 48933972254741) (lf 48933972254741)) (lf 3211569) (lf 116561655005256)))) (node (node (node (node (lf 1597573) (lf 8043735291414593568844) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 16846274670) (lf 4228259887) (lf 4228259887)) (node (lf 8120901705) (lf 118760007204926) (lf 8120901705) (lf 8120901705)) (lf 6641602571436743295004)) (node (node (lf 10805715081) (lf 134699301371912) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184565) (lf 7305649320498383061004) (lf 136902151184565) (lf 136902151184565)) (lf 1099008066820260036) (lf 109962706092076)) (node (node (lf 10738704538) (lf 138001058545686) (lf 10738704538) (lf 10738704538)) (node (lf 112713432342723) (lf 130849266532372) (lf 112713432342723) (lf 112713432342723)) (lf 1080995317645164718) (lf 8486484157588052852788)) (node (node (lf 125906229436579) (lf 1130507971483648042) (lf 125906229436579) (lf 125906229436579)) (node (lf 981897982156300482) (lf 999889284209819684) (lf 981897982156300482) (lf 981897982156300482)) (lf 7449862207) (lf 136354877866086))) (node (node (node (lf 11074084997) (lf 9150621000632472748108) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 9126969352) (lf 16040452263) (lf 16040452263)) (node (lf 51683154018330) (lf 8781560015069509140550) (lf 51683154018330) (lf 51683154018330)) (lf 119857237147676)) (node (node (lf 29139004465171) (lf 1130491476795719692) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 104463000387596) (lf 1564735) (lf 1564735)) (lf 1108016365720846534) (lf 8486529189186280128556)) (node (node (lf 14966595743) (lf 16845586458) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 7231844337501482516506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 811059) (lf 126456320278586)) (node (node (lf 11879637157) (lf 138000521297968) (lf 11879637157) (lf 11879637157)) (node (lf 112713499443340) (lf 12349423658) (lf 112713499443340) (lf 112713499443340)) (lf 3195149) (lf 8486484160886587736122))) (node (node (node (lf 9887797121271134789636) (lf 9150621005030519259220) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 132504104607919) (lf 855785093397463048) (lf 132504104607919) (lf 132504104607919)) (lf 123160269275294) (lf 9150539909450900865052)) (node (node (lf 5972877321) (lf 134700912082964) (lf 5972877321) (lf 5972877321)) (node (lf 4362584096) (lf 101165807435796) (lf 4362584096) (lf 4362584096)) (lf 13282160193960349040712) (lf 8412553066105004310580)) (node (node (lf 123705863954589) (lf 137999447556128) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457663258823) (lf 7969849211738563002400) (lf 126457663258823) (lf 126457663258823)) (lf 1859763) (lf 136352864600136)) (node (node (lf 3959791659) (lf 1130514569895690302) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 108863462883376) (lf 1728595) (lf 1728595)) (lf 3326245) (lf 136352327729216))) (node (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 76972793430028) (lf 12148170915) (lf 12148170915)) (lf 843875) (lf 8264952087519248678956)) (node (node (lf 120409073901723) (lf 2007060) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 104465953177620) (lf 13624713411) (lf 13624713411)) (lf 15906480301) (lf 8412634130898297126964)) (node (node (lf 12013838499) (lf 1130496976098770982) (lf 12013838499) (lf 12013838499)) (node (lf 119310502109321) (lf 765702103586127908) (lf 119310502109321) (lf 119310502109321)) (lf 8121139288) (lf 1867876)) (node (node (lf 26391299260428) (lf 1103500669249847366) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216432660) (lf 15973417070) (lf 48384216432660) (lf 48384216432660)) (lf 3350935) (lf 9150539933640156676168)))) (node (node (node (node (lf 106663500726404) (lf 9150539935839179931724) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468971) (lf 138004682096744) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930377) (lf 972881980096708670) (lf 136904298930377) (lf 136904298930377)) (lf 8412490002516081475612)) (node (node (lf 1204243) (lf 1130491476527284232) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 7010528436916257636364) (lf 1531963) (lf 1531963)) (lf 1099008066820014244) (lf 8265060173910305767468)) (node (node (lf 1302559) (lf 1130514567211335702) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 6272631657866327261206) (lf 125907840311491) (lf 125907840311491)) (lf 62129789796400) (lf 8486511179185817124916)) (node (node (lf 12148056197) (lf 16443064362) (lf 12148056197) (lf 12148056197)) (node (lf 119860593516738) (lf 7305766428382346068006) (lf 119860593516738) (lf 119860593516738)) (lf 7382745150) (lf 8855301948771138011194))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 82472499068936) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126021967331868826) (lf 130855172161606) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 102265050841116)) (node (node (lf 46732801187861) (lf 1103475376589717516) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893935505438) (lf 882782499758440460) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1108016365720617126) (lf 9150666019036560490540)) (node (node (lf 12819095703) (lf 1130496975696117792) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 107762474844186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056437) (lf 112163071557696)) (node (node (lf 11879637129) (lf 134703463465030) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 7305766430581369323562) (lf 5302214727) (lf 5302214727)) (lf 3162383) (lf 8855473085556978401338))) (node (node (node (lf 112711552868493) (lf 126458467762266) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607917) (lf 8191210127429340741640) (lf 132504104607917) (lf 132504104607917)) (lf 6510329944) (lf 136349911810076)) (node (node (lf 5972959241) (lf 134701314785300) (lf 5972959241) (lf 5972959241)) (node (lf 106115691389089) (lf 10737680404) (lf 106115691389089) (lf 106115691389089)) (lf 7449894987) (lf 7527172400960118521908)) (node (node (lf 123708011454609) (lf 1130496975964553252) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 891800694129475616) (lf 57729259987013) (lf 57729259987013)) (lf 2007269) (lf 125358016593996)) (node (node (lf 102816082649251) (lf 1103512763341062206) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698586323) (lf 11812012080) (lf 14698586323) (lf 14698586323)) (lf 3260711) (lf 8855446067257749012544))) (node (node (node (lf 1695903) (lf 9150612001129799385178) (lf 1695903) (lf 1695903)) (node (lf 837768498751226002) (lf 82472767504396) (lf 837768498751226002) (lf 837768498751226002)) (lf 15504007363) (lf 102266124582956)) (node (node (lf 981886983952629915) (lf 138003608223764) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14161600707) (lf 12751192084) (lf 14161600707) (lf 14161600707)) (lf 925807) (lf 8043735278220454035508)) (node (node (lf 15235080355) (lf 1103490771497566246) (lf 15235080355) (lf 15235080355)) (node (lf 972888033719779464) (lf 8191147092427720228900) (lf 972888033719779464) (lf 972888033719779464)) (lf 136905708437688) (lf 123159932829786)) (node (node (lf 130303739125901) (lf 1103512763877933126) (lf 130303739125901) (lf 130303739125901)) (node (lf 134154714497220) (lf 107764890763326) (lf 134154714497220) (lf 134154714497220)) (lf 3227975) (lf 126457259802696))))) (node (node (node (node (node (lf 286725) (lf 8486529204579442917448) (lf 286725) (lf 286725)) (node (lf 1062946280693907620) (lf 138002266128458) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288981) (lf 7453376422963449479230) (lf 6510288981) (lf 6510288981)) (lf 3228009)) (node (node (lf 3288473613) (lf 9150612004428334268512) (lf 3288473613) (lf 3288473613)) (node (lf 3557064724) (lf 6272613637970259607564) (lf 3557064724) (lf 3557064724)) (lf 57731139018789) (lf 119858310889516)) (node (node (lf 18143888236557) (lf 1130488178931875862) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 108858631045140) (lf 1613893) (lf 1613893)) (lf 909359) (lf 9150539922645040398388)) (node (node (lf 55528894275619) (lf 134701315325990) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107537483) (lf 7305766427282834440228) (lf 6107537483) (lf 6107537483)) (lf 2056379) (lf 126458870415456))) (node (node (node (lf 4630585349) (lf 8486484170782192386124) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 6272523563778688778248) (lf 11879702695) (lf 11879702695)) (node (lf 136354476007624) (lf 108864805060676) (lf 136354476007624) (lf 136354476007624)) (lf 7822230220953321111580)) (node (node (lf 5570256915) (lf 138001058430984) (lf 5570256915) (lf 5570256915)) (node (lf 34088820228122) (lf 7305703363693911605260) (lf 34088820228122) (lf 34088820228122)) (lf 57731273252903) (lf 8412670155297269645356)) (node (node (lf 4228112411) (lf 1130491477735243802) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 972878684648833046) (lf 125908377215173) (lf 125908377215173)) (lf 132507124990128) (lf 9150666023434607001652)) (node (node (lf 1368103) (lf 138001058758704) (lf 1368103) (lf 1368103)) (node (lf 42336164282380) (lf 11140923430) (lf 42336164282380) (lf 42336164282380)) (lf 3293443) (lf 8265096210403906191418))) (node (node (node (lf 13490069641) (lf 9150566961834990714964) (lf 13490069641) (lf 13490069641)) (node (lf 11216124826914795126800) (lf 87970057289736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510338127) (lf 130856380121176) (lf 6510338127) (lf 6510338127)) (lf 8412580074508629049372)) (node (node (lf 1237138) (lf 1130514566540247052) (lf 1237138) (lf 1237138)) (node (lf 105565935583390) (lf 10066509844) (lf 105565935583390) (lf 105565935583390)) (lf 66528037642343) (lf 1474612)) (node (node (lf 4362346527) (lf 1130511269347491872) (lf 4362346527) (lf 4362346527)) (node (lf 1468229558850879559) (lf 91270202834976) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 2023651) (lf 125357211287616)) (node (node (lf 12416589961) (lf 134704671424600) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 972878686393663536) (lf 7449862223) (lf 7449862223)) (lf 3277079) (lf 8043735284817523802176))) (node (node (node (lf 774704907479523460) (lf 131956428636256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607889) (lf 122054918258696) (lf 132504104607889) (lf 132504104607889)) (lf 15101313240) (lf 9150611967044938924060)) (node (node (lf 10404369013426501156891) (lf 16443179028) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115624206496) (lf 11006148628) (lf 106115624206496) (lf 106115624206496)) (lf 7382581290) (lf 8486403092794760036404)) (node (node (lf 1008911880453062800) (lf 1130511269615927332) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57730333745221) (lf 999887085186564128) (lf 57730333745221) (lf 57730333745221)) (lf 8121147495) (lf 119860995244116)) (node (node (lf 102266259726498) (lf 1103500669115629636) (lf 102266259726498) (lf 102266259726498)) (node (lf 981901281160872082) (lf 13154844740) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244331) (lf 112163608428616)))) (node (node (node (node (lf 1161964990027153412) (lf 9150620998433449492552) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1433647) (lf 2007144) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 8781541996272953114686) (lf 66526963769417) (lf 66526963769417)) (lf 3252619)) (node (node (lf 9731940489) (lf 9150666049822886068324) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751396) (lf 87970325725196) (lf 134152566751396) (lf 134152566751396)) (lf 57181383196708) (lf 7822284272944942678060)) (node (node (lf 15944663597068) (lf 1130494776001740822) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042054213) (lf 851988) (lf 55531042054213) (lf 55531042054213)) (lf 131957436235950) (lf 136351522422836)) (node (node (lf 11611185315) (lf 1103478677137915946) (lf 11611185315) (lf 11611185315)) (node (lf 120410416455883) (lf 8191246171619522560036) (lf 120410416455883) (lf 120410416455883)) (lf 7986864223) (lf 131956697071716))) (node (node (node (lf 2483200005) (lf 8486529206778466173004) (lf 2483200005) (lf 2483200005)) (node (lf 12819226795) (lf 693629111150739464) (lf 12819226795) (lf 12819226795)) (node (lf 50033349713947) (lf 13154189380) (lf 50033349713947) (lf 50033349713947)) (lf 102265050841116)) (node (node (lf 12013756563) (lf 16845438984) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 972878683977744396) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 135805726941351) (lf 8486484153190006341676)) (node (node (lf 10805829787) (lf 1130511268944838682) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 10067181590) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 1523770)) (node (node (lf 15503515811) (lf 16443113520) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871693) (lf 7305703380186586021930) (lf 130305886871693) (lf 130305886871693)) (lf 3293449) (lf 119859250413626))) (node (node (node (lf 42334217805837) (lf 8855464092651374805076) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 8191093033839028895752) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008928926708908190) (lf 1071975465952804952) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 8486421093999130017820)) (node (node (lf 5972877333) (lf 1130534357749841932) (lf 5972877333) (lf 5972877333)) (node (lf 1581121) (lf 891797393312530452) (lf 1581121) (lf 1581121)) (lf 62129454227529) (lf 131953475846196)) (node (node (lf 4362346513) (lf 16845635616) (lf 4362346513) (lf 4362346513)) (node (lf 113263121064130) (lf 12349341728) (lf 113263121064130) (lf 113263121064130)) (lf 2056403) (lf 119860189937736)) (node (node (lf 101166882275464) (lf 138004682702958) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966972615) (lf 855780693203468336) (lf 14966972615) (lf 14966972615)) (lf 3293467) (lf 9150539929242110165056))) (node (node (node (lf 918828892453707908) (lf 136354743648356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187603) (lf 855760899175251980) (lf 3557187603) (lf 3557187603)) (lf 6913040483) (lf 7822230229749414133804)) (node (node (lf 102814874558611) (lf 134703328296980) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 792726996127137812) (lf 5033730115) (lf 5033730115)) (lf 16175177901) (lf 112162266251316)) (node (node (lf 2886000675) (lf 1130525563267301412) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 7010528450110397169700) (lf 119310502125765) (lf 119310502125765)) (lf 2039929) (lf 131955623329876)) (node (node (lf 24741897609229) (lf 1130514570432561222) (lf 24741897609229) (lf 24741897609229)) (node (lf 48384216547396) (lf 14497022040) (lf 48384216547396) (lf 48384216547396)) (lf 3244337) (lf 8043735289215570313288)))) (node (node (node (node (lf 1335443) (lf 8265096220299510841420) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 134704670769240) (lf 7449485359) (lf 7449485359)) (node (lf 123709622493385) (lf 122058542137406) (lf 123709622493385) (lf 123709622493385)) (lf 7084324429206577840156)) (node (node (lf 11879456905) (lf 1103464381204840456) (lf 11879456905) (lf 11879456905)) (node (lf 16711622837) (lf 7969732107153134878732) (lf 16711622837) (lf 16711622837)) (lf 1099008066820260004) (lf 9150485875051465343020)) (node (node (lf 87971467575436) (lf 1130507970141470742) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111478853827) (lf 828750302432985110) (lf 117111478853827) (lf 117111478853827)) (lf 131407076245678) (lf 8855419039062914973748)) (node (node (lf 12148121765) (lf 1130511270018580522) (lf 12148121765) (lf 12148121765)) (node (lf 113263389532354) (lf 12349390886) (lf 113263389532354) (lf 113263389532354)) (lf 7919747166) (lf 136355548954736))) (node (node (node (lf 13221568645) (lf 119860995244116) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 972852292208459784) (lf 16040583343) (lf 16040583343)) (node (lf 50033282596890) (lf 118760544075846) (lf 50033282596890) (lf 50033282596890)) (lf 125354795368476)) (node (node (lf 3557007381) (lf 1103472078054785036) (lf 3557007381) (lf 3557007381)) (node (lf 4362592315) (lf 7969849200743446724620) (lf 4362592315) (lf 4362592315)) (lf 1108016365720846502) (lf 9150611975841031946284)) (node (node (lf 10671579287) (lf 1130534358689366042) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 7305631313796454940698) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 679987) (lf 131953878499386)) (node (node (lf 12416508069) (lf 1130534360165761072) (lf 12416508069) (lf 12416508069)) (node (lf 129756131049612) (lf 972878685991010346) (lf 129756131049612) (lf 129756131049612)) (lf 3244301) (lf 8412724206189379584058))) (node (node (node (lf 86321394720901) (lf 9150666041026793046100) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953460909) (lf 12349145096) (lf 12953460909) (lf 12953460909)) (lf 122610177917086) (lf 123155772080156)) (node (node (lf 2214764553) (lf 137999446966292) (lf 2214764553) (lf 2214764553)) (node (lf 35738289045536) (lf 855771894291628052) (lf 35738289045536) (lf 35738289045536)) (lf 13282196222757368004680) (lf 7822284277342989189172)) (node (node (lf 106113677893777) (lf 1130534359092019232) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457663250626) (lf 855771897110446112) (lf 126457663250626) (lf 126457663250626)) (lf 1728691) (lf 116561923440716)) (node (node (lf 10994520702001000833058) (lf 16845881406) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 6107603027) (lf 8191246178216592326704) (lf 6107603027) (lf 6107603027)) (lf 3162407) (lf 8486484164185122619456))) (node (node (node (lf 1433745) (lf 8412724223781565628506) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 6051207673089068548108) (lf 12148170899) (lf 12148170899)) (lf 15504023779) (lf 8412526040109193527340)) (node (node (lf 120409073868947) (lf 2056212) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 1507348) (lf 14161584323) (lf 14161584323)) (lf 1080994217999302828) (lf 8486421107193269551156)) (node (node (lf 15235063971) (lf 1130500274633703462) (lf 15235063971) (lf 15235063971)) (node (lf 118760746303684) (lf 7010555471708161441828) (lf 118760746303684) (lf 118760746303684)) (lf 8121024600) (lf 1884262)) (node (node (lf 97318390292645) (lf 1130525565549002822) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 118759604682840) (lf 119311307530437) (lf 119311307530437)) (lf 3195205) (lf 119860189937736)))) (node (node (node (node (lf 1089541) (lf 119860458373196) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 630578715964833800) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454554312) (lf 8781623061066245931070) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 8855211860285916020764)) (node (node (lf 1543675923) (lf 1130493675550572552) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 7305676342096147333132) (lf 34638576115739) (lf 34638576115739)) (lf 1892455) (lf 8486421102795223040044)) (node (node (lf 2214846491) (lf 16845553686) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 6493992586751244533782) (lf 125908377182403) (lf 125908377182403)) (lf 7584202800) (lf 8855446060660679245876)) (node (node (lf 15369412773) (lf 16845717546) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 855775195645329446) (lf 1679437) (lf 1679437)) (lf 3187075) (lf 109963645616186))) (node (node (node (lf 882795696314450053) (lf 131955623329876) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 35737416605713) (lf 7969669054559328321544) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021967331803290) (lf 8781650087062056714310) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8264979100320919928860)) (node (node (lf 1237015) (lf 1130496974353940492) (lf 1237015) (lf 1237015)) (node (lf 106115691405487) (lf 108861046964236) (lf 106115691405487) (lf 106115691405487)) (lf 9076870067985174806694) (lf 102266661453876)) (node (node (lf 14966579351) (lf 1130500274231050272) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 10335617050) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2007267) (lf 116561118134336)) (node (node (lf 12416508041) (lf 138001998348358) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 7969849217236121141290) (lf 6375989323) (lf 6375989323)) (lf 3211535) (lf 7822320312737077985344))) (node (node (node (lf 95118293049477) (lf 131956025983066) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 107761266884616) (lf 132503030833297) (lf 132503030833297)) (lf 53332622901280) (lf 8412724189696705167388)) (node (node (lf 1269787) (lf 137999849668628) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 972865486348091412) (lf 106115691323553) (lf 106115691323553)) (lf 7449698347) (lf 7822320306140008218676)) (node (node (lf 864779649745649808) (lf 1103478676735262756) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 40136939708425) (lf 111061412429856) (lf 40136939708425) (lf 40136939708425)) (lf 2007253) (lf 126457528238156)) (node (node (lf 837765199746654370) (lf 1130534361105285182) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916739) (lf 882809992917844030) (lf 14295916739) (lf 14295916739)) (lf 3309863) (lf 8855464081656258527296))) (node (node (node (lf 1695919) (lf 8855473103149164445786) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 7010456379322219577356) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 105564659515436)) (node (node (lf 981886983818403986) (lf 16442523668) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235342531) (lf 104460584468500) (lf 15235342531) (lf 15235342531)) (lf 7584211047) (lf 8265096207105371308084)) (node (node (lf 12013887651) (lf 1130512369261789222) (lf 12013887651) (lf 12013887651)) (node (lf 118760746303624) (lf 792723701350400036) (lf 118760746303624) (lf 118760746303624)) (lf 1121531563521802424) (lf 126458467762266)) (node (node (lf 97318390243469) (lf 1130534361642156102) (lf 97318390243469) (lf 97318390243469)) (node (lf 134154915848388) (lf 7969876249829001691198) (lf 134154915848388) (lf 134154915848388)) (lf 3293511) (lf 131954818023496))))) (node (node (node (node (node (lf 548869) (lf 8855464086054305038408) (lf 548869) (lf 548869)) (node (lf 1062946280693907596) (lf 1130534361910591562) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426865737) (lf 108864402407486) (lf 66526426865737) (lf 66526426865737)) (lf 3309929)) (node (node (lf 2214731785) (lf 9150666047623862812768) (lf 2214731785) (lf 2214731785)) (node (lf 101716973740197) (lf 7010483400919983849484) (lf 101716973740197) (lf 101716973740197)) (lf 57181383442500) (lf 123156845821996)) (node (node (lf 15944730714125) (lf 1103469879702585366) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 13556596756) (lf 55530505150531) (lf 55530505150531)) (lf 132507192058063) (lf 119858847760436)) (node (node (lf 55528894341157) (lf 137999850209318) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 104464611000356) (lf 6107553867) (lf 6107553867)) (lf 2056429) (lf 131956428636256))) (node (node (node (lf 1409392645) (lf 8855419052257054507084) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 6493884492663606050824) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454554312) (lf 111063828348996) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 8412526031313100505116)) (node (node (lf 10403111059) (lf 1130507969201946632) (lf 10403111059) (lf 10403111059)) (node (lf 32438948806682) (lf 7969786150348663422988) (lf 32438948806682) (lf 32438948806682)) (lf 61029808136231) (lf 9150539918246993887276)) (node (node (lf 6375596059) (lf 1130494776270176282) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 855766399552307222) (lf 117111478853765) (lf 117111478853765)) (lf 16175186096) (lf 105565599039546)) (node (node (lf 161631296610338) (lf 1130507971886301232) (lf 161631296610338) (lf 161631296610338)) (node (lf 5167939596) (lf 130853024677926) (lf 5167939596) (lf 5167939596)) (lf 3318163) (lf 8412670162993851039802))) (node (node (node (lf 109960827576452) (lf 8412724220483030745172) (lf 109960827576452) (lf 109960827576452)) (node (lf 91882494649641645491191824) (lf 7969714090555602108424) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123710025195727) (lf 14899019870) (lf 123710025195727) (lf 123710025195727)) (lf 8855301932278463594524)) (node (node (lf 1294487) (lf 16442818572) (lf 1294487) (lf 1294487)) (node (lf 864796144299262110) (lf 972859988789870612) (lf 864796144299262110) (lf 864796144299262110)) (lf 62129454243913) (lf 119858847760436)) (node (node (lf 4362346525) (lf 1130512368859136032) (lf 4362346525) (lf 4362346525)) (node (lf 1468229558850871362) (lf 747685506053357600) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 2023635) (lf 126456722931776)) (node (node (lf 101166882275492) (lf 138003608961118) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893198023) (lf 101166881767472) (lf 13893198023) (lf 13893198023)) (lf 3293463) (lf 8412670166292385923136))) (node (node (node (lf 918820095555379332) (lf 136354475212896) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8855301943827497320592) (lf 9127657480) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101313184) (lf 8855473069064303984668)) (node (node (lf 10404369013426501148690) (lf 16845832212) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115221553312) (lf 90166933094420) (lf 106115221553312) (lf 106115221553312)) (lf 6577274922) (lf 8855337974269622157364)) (node (node (lf 1335331) (lf 1130512369127571492) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1071944679627227168) (lf 48933166948361) (lf 48933166948361)) (lf 974951) (lf 123159530176596)) (node (node (lf 1417261) (lf 1130522266879852612) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 13289062470) (lf 48933972369429) (lf 48933972369429)) (lf 3309867) (lf 8855355999663247949896)))) (node (node (node (node (lf 1204357) (lf 9150666034429723279432) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 2056296) (lf 3288719403) (lf 3288719403)) (node (lf 6510288969) (lf 111063425695806) (lf 6510288969) (lf 6510288969)) (lf 3187075)) (node (node (lf 10805715085) (lf 9150666050922397696102) (lf 10805715085) (lf 10805715085)) (node (lf 134152768102564) (lf 720652913172807692) (lf 134152768102564) (lf 134152768102564)) (lf 125909316706469) (lf 8265006130714777223212)) (node (node (lf 17594132365324) (lf 1130496975025029142) (lf 17594132365324) (lf 17594132365324)) (node (lf 55531042086981) (lf 15972810772) (lf 55531042086981) (lf 55531042086981)) (lf 1080995317645164718) (lf 8265123228703135580212)) (node (node (lf 12148056227) (lf 1130500274902138922) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 8191264186018032074788) (lf 120410282221763) (lf 120410282221763)) (lf 7986864191) (lf 136354743648356))) (node (node (node (lf 4630814725) (lf 9150611993433217990732) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 720650709317615624) (lf 16040452267) (lf 16040452267)) (node (lf 51683154083914) (lf 111063962566726) (lf 51683154083914) (lf 51683154083914)) (lf 105563585773596)) (node (node (lf 14161240211) (lf 1130525561388253192) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 101164465848332) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 131407143297191) (lf 9150566939844758159404)) (node (node (lf 10805829783) (lf 1130512368456482842) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 1071939182069088278) (lf 125907840311429) (lf 125907840311429)) (lf 974899) (lf 119859250413626)) (node (node (lf 15503581351) (lf 16845766704) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 7969786166841337839658) (lf 130305886822541) (lf 130305886822541)) (lf 3326217) (lf 123157785346106))) (node (node (node (lf 9887652997286160605188) (lf 9150611997831264501844) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12953460911) (lf 6494019600652427411464) (lf 12953460911) (lf 12953460911)) (lf 123160269373598) (lf 9150503880653881835548)) (node (node (lf 2214780937) (lf 134700240912404) (lf 2214780937) (lf 2214780937)) (node (lf 35738356162593) (lf 10334978068) (lf 35738356162593) (lf 35738356162593)) (lf 66527500738633) (lf 136351522422836)) (node (node (lf 6510092321) (lf 1130525562998865952) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177416278210) (lf 972878685319921696) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2056371) (lf 123158724870216)) (node (node (lf 101166882259080) (lf 1130511271360757822) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714439) (lf 107763951239216) (lf 16040714439) (lf 16040714439)) (lf 3195173) (lf 119859653066816))) (node (node (node (lf 385041) (lf 131956831289446) (lf 385041) (lf 385041)) (node (lf 3959840787) (lf 891789696731086860) (lf 3959840787) (lf 3959840787)) (lf 827491) (lf 98967589650476)) (node (node (lf 120407060603027) (lf 134703462531092) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 11408850964) (lf 5033746499) (lf 5033746499)) (lf 15906676941) (lf 8043699249423435006004)) (node (node (lf 11208532131) (lf 137999715991588) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 7305676355290286866468) (lf 110514274869385) (lf 110514274869385)) (lf 66528373178456) (lf 1785946)) (node (node (lf 26941055082509) (lf 16443293766) (lf 26941055082509) (lf 26941055082509)) (node (lf 48384216547348) (lf 14899675230) (lf 48384216547348) (lf 48384216547348)) (lf 3309873) (lf 8265096218100487585864)))) (node (node (node (node (lf 1597587) (lf 8486457149184428113996) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 1130534363252768862) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 12751536190) (lf 136904298930389) (lf 136904298930389)) (lf 94568469331996)) (node (node (lf 11879587985) (lf 1130488177992351752) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 738667311682322444) (lf 16711688377) (lf 16711688377)) (lf 1099004218327990436) (lf 112161729380396)) (node (node (lf 10537353356) (lf 1130511268676403222) (lf 10537353356) (lf 10537353356)) (node (lf 125907571876035) (lf 87970996813846) (lf 125907571876035) (lf 125907571876035)) (lf 1974385) (lf 9150566944242804670516)) (node (node (lf 11611185285) (lf 1130512369530224682) (lf 11611185285) (lf 11611185285)) (node (lf 119860593524939) (lf 972878685722574886) (lf 119860593524939) (lf 119860593524939)) (lf 7919747134) (lf 7822284280641524072506))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 5903633718300100444168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245001371) (lf 122059079008326) (lf 122610245001371) (lf 122610245001371)) (lf 126454307012636)) (node (node (lf 5704491029) (lf 1130493675819008012) (lf 5704491029) (lf 5704491029)) (node (lf 4362592303) (lf 855760901994168332) (lf 4362592303) (lf 4362592303)) (lf 1071983720075411622) (lf 8855473077860397006892)) (node (node (lf 12819095707) (lf 1130493677161185312) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 720660609754202138) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 64877763379250) (lf 136351925076026)) (node (node (lf 11208532105) (lf 138001461477438) (lf 11208532105) (lf 11208532105)) (node (lf 129756131000460) (lf 101166479114282) (lf 129756131000460) (lf 129756131000460)) (lf 3260685) (lf 8855464078357723643962))) (node (node (node (lf 95118293082253) (lf 123159932829786) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 972878683709308936) (lf 11879686289) (lf 11879686289)) (lf 1843297) (lf 125354795368476)) (node (node (lf 5972959253) (lf 134701180551188) (lf 5972959253) (lf 5972959253)) (node (lf 4362469408) (lf 882793492458504212) (lf 4362469408) (lf 4362469408)) (lf 13282196226605860044872) (lf 8043645206227906461748)) (node (node (lf 123705863938193) (lf 1130494776941264932) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 882793494874718240) (lf 1646665) (lf 1646665)) (lf 9224480056518695862450) (lf 1671244)) (node (node (lf 102816082665643) (lf 1130522266477199422) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933443) (lf 111062486171696) (lf 5704933443) (lf 5704933443)) (lf 3211559) (lf 9150566950839874437184))) (node (node (node (lf 1695889) (lf 8486529214475047567450) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 6272568601973985820684) (lf 12550824099) (lf 12550824099)) (lf 15369789635) (lf 8486313016404165951532)) (node (node (lf 837756402579759250) (lf 134704670638100) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15235326147) (lf 118759604551700) (lf 15235326147) (lf 15235326147)) (lf 1957999) (lf 9150503893848021368884)) (node (node (lf 11476983971) (lf 138001058676774) (lf 11476983971) (lf 11476983971)) (node (lf 972888033719779464) (lf 7305703376888051138596) (lf 972888033719779464) (lf 972888033719779464)) (lf 136905775325369) (lf 1966192)) (node (node (lf 97318390292621) (lf 134703462809670) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109380) (lf 130854232637544) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162439) (lf 123158724870216)))) (node (node (node (node (lf 872488965) (lf 123158993305676) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 5682227753418909384712) (lf 7449468967) (lf 7449468967)) (node (lf 123159866671304) (lf 999903577860980798) (lf 123159866671304) (lf 123159866671304)) (lf 9150359765465805717532)) (node (node (lf 1812111379) (lf 1130496974085505032) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 7969759128750899150860) (lf 34638576050203) (lf 34638576050203)) (lf 61029942616135) (lf 116559775957036)) (node (node (lf 2214846487) (lf 1130525562327777302) (lf 2214846487) (lf 2214846487)) (node (lf 117111747322053) (lf 6494019608349008805910) (lf 117111747322053) (lf 117111747322053)) (lf 132507192107185) (lf 9150593965840568942644)) (node (node (lf 15369281669) (lf 1130525563669954602) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 8781505954281794551846) (lf 42336231399437) (lf 42336231399437)) (lf 3195139) (lf 8486403096093294919738))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 5903651732698609958920) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126020317460381850) (lf 122059347443786) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8412553052910864777244)) (node (node (lf 152834129715218) (lf 1103478675124649996) (lf 152834129715218) (lf 152834129715218)) (node (lf 106115691405471) (lf 8191246158425383026700) (lf 106115691405471) (lf 106115691405471)) (lf 62129454243941) (lf 105565196386356)) (node (node (lf 14966841503) (lf 134702523744288) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 90170691190816) (lf 1630279) (lf 1630279)) (lf 2007251) (lf 1572928)) (node (node (lf 12416589989) (lf 138002266783818) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 855777394668585002) (lf 7449731147) (lf 7449731147)) (lf 3244303) (lf 109964048269376))) (node (node (node (lf 112710479093893) (lf 136354072559706) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460881) (lf 108860778528776) (lf 12953460881) (lf 12953460881)) (lf 6510329888) (lf 8855446047466539712540)) (node (node (lf 50031738724379) (lf 138000118136852) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 87967909806100) (lf 106115288670369) (lf 106115288670369)) (lf 6644391979) (lf 109963242962996)) (node (node (lf 1008894837821505680) (lf 1130500274499485732) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 909815092638990368) (lf 57730333745223) (lf 57730333745223)) (lf 2007221) (lf 131955086458956)) (node (node (lf 95669055742114) (lf 1130514570298343492) (lf 95669055742114) (lf 95669055742114)) (node (lf 14295916691) (lf 12752191550) (lf 14295916691) (lf 14295916691)) (lf 3326247) (lf 9150611986836148224064))) (node (node (node (lf 113261375897744) (lf 9150666044325327929434) (lf 113261375897744) (lf 113261375897744)) (node (lf 29140480991253) (lf 7231817308207136849932) (lf 29140480991253) (lf 29140480991253)) (lf 1035953273856082082) (lf 112161729380396)) (node (node (lf 981886983952621714) (lf 16845176852) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14161633475) (lf 13153894420) (lf 14161633475) (lf 14161633475)) (lf 7584211023) (lf 8412670159695316156468)) (node (node (lf 15235113123) (lf 1130514568285077542) (lf 15235113123) (lf 15235113123)) (node (lf 118760746287240) (lf 12349374500) (lf 118760746287240) (lf 118760746287240)) (lf 1121531563521802424) (lf 131956025983066)) (node (node (lf 130304007577741) (lf 16443326538) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 8191237178713918963774) (lf 1777753) (lf 1777753)) (lf 3342663) (lf 136352864600136))))) (node (node (node (node (node (lf 286739) (lf 9150611991234194735176) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 16443441240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973385289) (lf 8191246185913173721150) (lf 5973385289) (lf 5973385289)) (lf 3342697)) (node (node (lf 3288473609) (lf 8855473108646722584676) (lf 3288473609) (lf 3288473609)) (node (lf 1098979476296319140) (lf 7231844329804901122060) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 57181383442468) (lf 136350985551916)) (node (node (lf 18143888187405) (lf 1130491477466808342) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 14496235540) (lf 46734412161093) (lf 46734412161093)) (lf 132507192058031) (lf 123157382692916)) (node (node (lf 10773132750418740527108) (lf 1103512761730449446) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6107521091) (lf 855774096133701668) (lf 6107521091) (lf 6107521091)) (lf 2007277) (lf 136354475212896))) (node (node (node (lf 2483134469) (lf 8412724216084984234060) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 76974940848136) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 118760409858116) (lf 1794139) (lf 1794139)) (lf 8486313007608072929308)) (node (node (lf 12013723795) (lf 1130514566271811592) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 792710507210866700) (lf 105015911211163) (lf 105015911211163)) (lf 131407143526567) (lf 119858310889516)) (node (node (lf 4228112407) (lf 1130496975293464602) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 107762206408726) (lf 125907571875973) (lf 125907571875973)) (lf 16175169712) (lf 112162668904506)) (node (node (lf 1324114368627269666) (lf 1130512369932877872) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 130305886871749) (lf 828759099868315690) (lf 130305886871749) (lf 130305886871749)) (lf 3178761) (lf 8855392020763685584954))) (node (node (node (lf 1155085) (lf 8855446078252865290324) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 6272631650169745866760) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123710025195679) (lf 15972810856) (lf 123710025195679) (lf 123710025195679)) (lf 8486403079600620503068)) (node (node (lf 2214780949) (lf 16845471756) (lf 2214780949) (lf 2214780949)) (node (lf 105565935485086) (lf 855768595756695572) (lf 105565935485086) (lf 105565935485086)) (lf 66527500755017) (lf 125356405981236)) (node (node (lf 6509830173) (lf 1130514567882424352) (lf 6509830173) (lf 6509830173)) (node (lf 113812943986883) (lf 96767761055776) (lf 113812943986883) (lf 113812943986883)) (lf 2023603) (lf 136352327729216)) (node (node (lf 96768164659336) (lf 16443179112) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972619) (lf 104465416306736) (lf 14966972619) (lf 14966972619)) (lf 3195163) (lf 8486457142587358347328))) (node (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 999873891047030792) (lf 1466419) (lf 1466419)) (lf 123709958062240) (lf 9150666010240467468316)) (node (node (lf 102815008792731) (lf 134702925594644) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 11140382740) (lf 1597507) (lf 1597507)) (lf 16175177957) (lf 9150485879449511854132)) (node (node (lf 2617548835) (lf 1130514568150859812) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 7010510435711887654948) (lf 57729259970569) (lf 57729259970569)) (lf 16712130791) (lf 125358553464916)) (node (node (lf 26941055131685) (lf 1130525565414785092) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 972886383511928902) (lf 46734814781461) (lf 46734814781461)) (lf 3178801) (lf 9150503904843137646664)))) (node (node (node (node (lf 1335429) (lf 116561923440716) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 16443621486) (lf 3288719399) (lf 3288719399)) (node (lf 8120967257) (lf 909831585313407038) (lf 8120967257) (lf 8120967257)) (lf 3219847)) (node (node (lf 11879456909) (lf 1130480481410842632) (lf 11879456909) (lf 11879456909)) (node (lf 12953526453) (lf 7010501415318493364236) (lf 12953526453) (lf 12953526453)) (lf 130307497435301) (lf 9150449846254446313516)) (node (node (lf 88521223397517) (lf 1130500273559961622) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 122052770775060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131957436039342) (lf 8412697181293080428596)) (node (node (lf 15369281699) (lf 138001058709546) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 11006705700) (lf 120410416439491) (lf 120410416439491)) (lf 7986733119) (lf 131956831289446))) (node (node (node (lf 9463472261) (lf 8855473095452583051340) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 101164196724744) (lf 12819226791) (lf 12819226791)) (node (lf 51683154083866) (lf 8191264204709729747014) (lf 51683154083866) (lf 51683154083866)) (lf 116558702215196)) (node (node (lf 945853788618670227) (lf 1130485979237498892) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126002723126591642) (lf 7231979437793722482700) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 135805189808295) (lf 8412724198492798189612)) (node (node (lf 12819112095) (lf 1130514567479771162) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 7010483408616565243930) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 125356808634426)) (node (node (lf 126455515504802) (lf 1130525564072607792) (lf 126455515504802) (lf 126455515504802)) (node (lf 129756131049668) (lf 792726999885283370) (lf 129756131049668) (lf 129756131049668)) (lf 3178765) (lf 131953878499386))) (node (node (node (lf 9887797121270329483268) (lf 8855473099850629562452) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686383) (lf 96766150443016) (lf 16174686383) (lf 16174686383)) (lf 1008928926708908190) (lf 116558702215196)) (node (node (lf 5972959255) (lf 137998775795732) (lf 5972959255) (lf 5972959255)) (node (lf 4362584112) (lf 84669374873620) (lf 4362584112) (lf 4362584112)) (lf 66528037642313) (lf 102266661453876)) (node (node (lf 106113677910173) (lf 134700912672800) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457260597442) (lf 104464342564896) (lf 126457260597442) (lf 126457260597442)) (lf 1859795) (lf 126457259802696)) (node (node (lf 1400875) (lf 1130512370872401982) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 882802290967740464) (lf 16040845519) (lf 16040845519)) (lf 3227941) (lf 131954281152576))) (node (node (node (lf 1216014783430770704) (lf 136354877866086) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12550840499) (lf 9395404812) (lf 12550840499) (lf 12550840499)) (lf 6778806339) (lf 8043591158634331406380)) (node (node (lf 120409073885339) (lf 138001997414420) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 11811553300) (lf 13356277955) (lf 13356277955)) (lf 15906676909) (lf 8265060178308352278580)) (node (node (lf 11476967587) (lf 1130534359360454692) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125705) (lf 7969759141945038684196) (lf 119310502125705) (lf 119310502125705)) (lf 8121139304) (lf 1835104)) (node (node (lf 26391299309580) (lf 16845946950) (lf 26391299309580) (lf 26391299309580)) (node (lf 46734747664404) (lf 1507432) (lf 46734747664404) (lf 46734747664404)) (lf 3309887) (lf 8855392028460266979400)))) (node (node (node (node (lf 1597603) (lf 8855392030659290234956) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 134706147213416) (lf 4228243499) (lf 4228243499)) (node (lf 136903762026697) (lf 130854635290686) (lf 136903762026697) (lf 136903762026697)) (lf 8264916049926136627228)) (node (node (lf 792721505079361672) (lf 1103469878763061256) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 136352328261812) (lf 828755799320117260) (lf 136352328261812) (lf 136352328261812)) (lf 9003074083391570215076) (lf 8043699245025388494892)) (node (node (lf 10738704524) (lf 1130512368188047382) (lf 10738704524) (lf 10738704524)) (node (lf 117111747289283) (lf 7969714098252183502870) (lf 117111747289283) (lf 117111747289283)) (lf 62129856913457) (lf 8412724202890844700724)) (node (node (lf 15369347237) (lf 1130514568553513002) (lf 15369347237) (lf 15369347237)) (node (lf 119860459299010) (lf 7231979452087373643814) (lf 119860459299010) (lf 119860459299010)) (lf 7919616062) (lf 105565599039546))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 828744803935240200) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868874) (lf 13288407110) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 136349911810076)) (node (node (lf 5704687637) (lf 1130494775330652172) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 107761535320076) (lf 4362592287) (lf 4362592287)) (lf 1108012517094375590) (lf 9150620983040286703660)) (node (node (lf 14966579355) (lf 1130494776672829472) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 12349292570) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023669) (lf 109964048269376)) (node (node (lf 12416589991) (lf 134703329247300) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 7231979454286396899370) (lf 1695823) (lf 1695823)) (lf 3293453) (lf 9150611983537613340730))) (node (node (node (lf 112710479126669) (lf 125358956118106) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 104462731952136) (lf 16174686381) (lf 16174686381)) (lf 53332690018337) (lf 131951865233436)) (node (node (lf 5972860937) (lf 137999715434516) (lf 5972860937) (lf 5972860937)) (node (lf 106115691389105) (lf 891800691847462932) (lf 106115691389105) (lf 106115691389105)) (lf 13282196226605860028488) (lf 8265006135112823734324)) (node (node (lf 123708011454621) (lf 1103475378200330276) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964805) (lf 108862389141536) (lf 48933166964805) (lf 48933166964805)) (lf 2040053) (lf 123158993305676)) (node (node (lf 102815948431523) (lf 1130525565012131902) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933395) (lf 118759067680816) (lf 5704933395) (lf 5704933395)) (lf 3227943) (lf 8412724209487914467392))) (node (node (node (lf 1433759) (lf 8855464095949909688410) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 6493929530858903093260) (lf 12550824083) (lf 12550824083)) (lf 15369789603) (lf 9150395803058917769260)) (node (node (lf 981871590655615122) (lf 134705073340436) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13624729795) (lf 12348882964) (lf 13624729795) (lf 13624729795)) (lf 7584211047) (lf 116560312827956)) (node (node (lf 12013854883) (lf 1130507971215212582) (lf 12013854883) (lf 12013854883)) (node (lf 110514207752328) (lf 7969786163542802956324) (lf 110514207752328) (lf 110514207752328)) (lf 136905708437720) (lf 2031736)) (node (node (lf 95119232770189) (lf 138001997692998) (lf 95119232770189) (lf 95119232770189)) (node (lf 134154915848402) (lf 7305793463174249873470) (lf 134154915848402) (lf 134154915848402)) (lf 3211591) (lf 125357748158536)))) (node (node (node (node (lf 1409359877) (lf 131955086458956) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 5903588682303826657288) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007636) (lf 8781650082664010203198) (lf 136354476007636) (lf 136354476007636)) (lf 98966515908636)) (node (node (lf 1812127763) (lf 1130500272620437512) (lf 1812127763) (lf 1812127763)) (node (lf 34088820293674) (lf 765688909446594572) (lf 34088820293674) (lf 34088820293674)) (lf 61029942616103) (lf 8043735273822407524396)) (node (node (lf 4228128799) (lf 137998776467478) (lf 4228128799) (lf 4228128799)) (node (lf 125907840344261) (lf 855785094336987158) (lf 125907840344261) (lf 125907840344261)) (lf 16175186156) (lf 8486529193584326639668)) (node (node (lf 125906229436549) (lf 138000118644778) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167988804) (lf 107763280150566) (lf 5167988804) (lf 5167988804)) (lf 3219847) (lf 9150485882748046737466))) (node (node (node (lf 1188989885118226436) (lf 8265123246295321624660) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 62125695672337) (lf 84671522357256) (lf 62125695672337) (lf 62125695672337)) (node (lf 1826911) (lf 13556842570) (lf 1826911) (lf 1826911)) (lf 8855274910680699322396)) (node (node (lf 10604437650) (lf 1130500272888872972) (lf 10604437650) (lf 10604437650)) (node (lf 864796144299262110) (lf 720658405899026452) (lf 864796144299262110) (lf 864796144299262110)) (lf 66527500755045) (lf 112162266251316)) (node (node (lf 8191210140627843104918) (lf 138001058627616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468216364308684866) (lf 7305658338692754096160) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2007219) (lf 119859653066816)) (node (node (lf 11879620745) (lf 2007224) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 107763548586026) (lf 6375989319) (lf 6375989319)) (lf 3293455) (lf 7822338327135587500096))) (node (node (node (lf 112711552835717) (lf 125359358771296) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817457) (lf 111059801817096) (lf 16174817457) (lf 16174817457)) (lf 6510280736) (lf 8486529180390187106332)) (node (node (lf 10404224882845128286226) (lf 134701985955860) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115624272048) (lf 765702099425329172) (lf 106115624272048) (lf 106115624272048)) (lf 7382777930) (lf 8043681235024925491252)) (node (node (lf 1008911880453079196) (lf 138001058660388) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964745) (lf 10738270240) (lf 48933166964745) (lf 48933166964745)) (lf 2023543) (lf 136353133035596)) (node (node (lf 102266259734699) (lf 16443277380) (lf 102266259734699) (lf 102266259734699)) (node (lf 14698569923) (lf 972881985465417790) (lf 14698569923) (lf 14698569923)) (lf 3162411) (lf 9150666030031676768320))) (node (node (node (lf 1187857) (lf 8486529217773582450784) (lf 1187857) (lf 1187857)) (node (lf 3557179428) (lf 7305604284502109274124) (lf 3557179428) (lf 3557179428)) (lf 1876069) (lf 116559775957036)) (node (node (lf 1286173) (lf 134706147213332) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 107759119400980) (lf 15235375299) (lf 15235375299)) (lf 909415) (lf 8486457135990288580660)) (node (node (lf 8338730055520019054755) (lf 16845684774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 101166076461092) (lf 1663051) (lf 1663051)) (lf 136905573990584) (lf 136354072559706)) (node (node (lf 130303739076749) (lf 16845979722) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332425) (lf 882809987549134910) (lf 53332287332425) (lf 53332287332425)) (lf 3318163) (lf 8265123239698251857992))))))
set_option maxRecDepth 524288 in
private def p21800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fa45dc2370b35177e30685de916b240c45a88ba932716044cb8c7d1329256630585d6920707b40f489588f73136c4be460992fa31f44bd45c180de170405e459b8b3617b44bf459b9382240c67c8a11135a084c2f685850a9215042cd81c10a4212cc3048919114e280c28b849f019a251c666822b132e344c6884609838206042c1858118fa27dc3048d0f0326223c3dc872112db09a413f46098b0231f44fb8cd909f2344c44e890d019223722cdc903135a17b450885850a92150429084b30b36259c4b68cd90a2e127c10189591a26343a2cdc5490a72161424981c713ba166c66c82030c12145c4cf81e71a1d182630481e703da265445d899f094a022c017888700ce120c1d4899299b3160c2c08ce68b37059c109858513d6280c68481a71a1e145c2e982030b3608ac2f38d21048602244a349dd8b0231f45018d090a2e127c304888719b2120c045802f13ba0db40224d0983ca079c65e899699cf08ac0f180170732338603c82c892a3160463e89ee9247022404388989207284426d8903197a266a481c903138228441de8cf9135a084c2c281e519b2248c10181c1133e227428b8087196a046408e8ce719be24e2491ccd903ca240c6918a11077a26b42f685850b0616042a485410456078c69080131996349467080891246148425989510a2e127c43d8d09070601844174d25823a048449149039a4628441de8cf9135a160c26d890d0456077c0f18d2103ca004c4838ccb0112240c08d8ce0916b079c45a4d23942217b44d68cf91a46136c4b84d2392160ef410985830456077c0f181e50026332c49281211a4224dc0448cb50a2e2612690c583116127ae4be84a513d5347e30785b0996b32d41214d1d92f612744c249f7894a127c4fb4d1b93de34545044d19806a018a678ccf10bad345e0ab82e49a2b0f2c6744d138b0633ca688c97d114e33ec0438c769a1f13e43044d0d810607b41214d0b805e018a684c5830b0221ec3dc80dd0cc9341e01781148bf70ef41e089ea8b4b174c2ed859b0b4a169c2fd8cee9a0b16f403745a180de16e42de859b0b42169c2fc8cef99de00fa681c06f068216f4680c60b0bf133fe2ed85ff0bf533f60b281e299f705ac0d34cf982720312679c1d10f710d16176834499db16041de83c1135231f44d34ce98b02114a2f6c583045e17b408c82c8911f145c506460989fe1ad22f6ca110c1217b41178583111e22c609782c8911f160c679822f0b0606cc0dd817905920b2c09e813919d233e467688b1115e03344474cf99276227c67bc0cd121d33b60f4808319d933a62c083bd07860f046748cf598fa27ca304c5ed19b232f41178a110b0618241644245848a01ba4b1c5b10c1e17a22f6c9630366160c2f6812f19e70b940bc45c18b8233c630585bc8bdb08bc66242458b7e09142d285ec99df00141a04ced842632da4b1c22f0b06258c1644ce7924e04844864ce592be079c4c74cad8202235a4b1ca11045e33944b18609025e04f408c85830b0215242a08179035e0b2c2588c7d19cd1826097813d023226344ce893904260f0c044806f0b72166c2f382130b0605e416582470a2e267a2e4c6090b91258e0098ccb002e003c2c2822f19ca080c50885830b0205e465682c90596018c03c8119027a04e409780ff0732339c4b14ceb89b62462673c4db19d1258e673890c9137258c44d835b12c933a610c89a912ce251c50081e701120f0c65b4ce792722634493899d132e0224109809f078610a42cf4ce58b0605d40f14ce389360d12667c583199d33861078583196e0b2c0bc4cc99992174a66fc10f19a1337630685d299b7183c2e34cd98b0a160c10282090456335e0b781e299ab0f1c22945f58c1a17d22cfc0e10b8e167c2dd806e99a704bc2c1822505b60b12668c5830b0203e2667c2d702f133362c1812f05b20b12665c1351945332630685a6997b160c65e4cc780f6114a662c5830591330e23684de9983176c03785a50b7d32fe2c181789973160c2c08cb8997b08ac0ef4cbb82d6069265cc0a501f932de1208cb580de179c30685b8996704044804cb18b020efc1dd8caf93f631f45024cad8b0632ae0388ca980e60b22653c5650b2932960cd8c7a9947160c2c080fc99430f2c2294c9f8ac215ba161c3cb08c50b062a48541096505e61618077058105de0bb81790aa915e62ab82950af132762ab84170aed326e2b08596993308dc1674c9780f6114264ac5570af1324e16b85249923155c2bb4c8f82ae11a2646c58305560ab413a81dc84a3098c128807c9917015c0aa8112991305f4643c22d03b932162a4853b0b11320e11481dc82e305c40b782ae99030aac157816f18ff08ac0ee4c7d878a0bdc1cc4c7b8aba0a3c1434c7994c229941ae8a5c98ef090c63ac5d30c1a179a157c583055d31ce04880448b8718242e14c7184de0a1a0b9c17102e61552637c3c5069531b61e3839898d715dc2b3835298d3147c293822718cf0f3c03e457d8ace15f20b1c09106e201120afc16300e2057a2bfc4190afd31962ab857e98c702541324c61844e1442456c8a7085222b2226c55d03361262224c44d00f2112262fc19f0323064400c4c5d870610b262dc17503b531661c184e298af13c42c44c55870610ca629c0ad01ed31461ed83dd0031313e2b8852d04fd31360ba8229035d) (q (ReplayFast.packedGroup 6 0x350403c807712ca143c2f6814f02820b8c65d811913ce160c12287990a02353c4ed49e7859a276c4f383bd0782344a4f3c119196917ee2fd89fb077228124e2c9d70276244a4bac5b900dd053e6b88211132102ee4bf814f017628221a6c1e302ca07ca05dc0bb025a0d344a5495f80ee160c0b2816b1af10d364af807900ee0d34289849b023216042a485410b06021425b833d18fa25d40b2816b03c6264c1dd8cf100dd25d60f9896b877627fa4afc07900ee0d3428780bb0272160c4af821b041e08544c885c51349257e03c8077069a143c05d81390b0625dc10b821112e225cc2e2c25703bd0d3605d8139069a16fe2df821d043e25da2dfc9890436276a1a6ca110b7e053c2c085c513020d341de83c1125333d4500434d869a267408c80790b0201bc2de860b0bf2136c5008c7d073227cc17382f1094a249667e89e6869b046403c80770b02160c0f1801702ca05bc1cc896b140200841de81f300de126c25285b913e618342d3834c916f129467e45c5817604e42c889d28b7f02ec0968d6e83e733040d3414f827602ee48d80cd029e249449485bf116e027c10d82b1017632ec08c8975027e257c0f981670b8926be2c083bd0782356a4afc2b11976160c09f89c5135e0b743cb8d190e4916fe066814f124a24a445b821b010e257c65e8975142a086c2c08583197e267414e85bf0e5932fe08c807900ee16042c181e303be005c0f28399196e0ef45004cbd8436021c4af8c758b2228424afc07900ee144c287849b0a2a31d40d448b7997624c20f9c077116e0a746aa81f305ba1e5c06e84410c5a05443a041f3931e07cc4af4929997632f44948ce7029d31d663a8246997b01dc0668925029e01e46908cbf1ac6083c10a821d127624e44a98cbd04b2143a6b1c07900ee160c49f82d71276021c6bb89530a26143c24d8515048e17ac30585d7034e33ec6b14d7983c624e26bbc4f50b3534ee098813d1281249649282cb197e274a1a6c34d1a4f0d5401f4ce79a4e027c08c8ce70b8b17140d24ce780f201dc2c1820f042a08744d2899113b6077c12b850e8b8b176c2ff85c5017916fe08c807900ee160469d81a90bb617fc2df806f070a14045008a1518fa339a69dc07900ee126c27f85131429346610d80770b060a7406e899d03c6077c6a5816503ca23240d28081003a013469d85da92eb04c44a54925856622de2c1872a829f033465d807900ee16042c18925126e348409889771302053c6ae842912fa0e6400b81e312e2182614e872a829f033449b81311302182403b8d2112ee32ec492811900f216042c18d771312143c28a814f12e2078c0ef801703ca0e644be84290f2e09644b98087042209123cbc5810e7d053e066893700ee34844bb8cbb124a160c14e879700ee033449b8d2112ee085c03c8d771312143c28a8131130218240a788b712e60b744ba48b7823201c4043824503ca07a40f388b71a3225526bbc0cd126e04c44c080771a4216444bb4d2780ee160c0b2816b1a4d35d64d081f312dd35ce28989b29a7f35044cd4cbb9a7e32ea6b8c217041a26926b7c085129535b603c807707720ef44f98a151ad712b42894d6989b62802304c5810c11359e28984ad13dd356610f89a099df0b3412349658b0a149a44dc079007a16044b38c7d0732259417382f111360cfa671c07900ee16044e88c7d0732273c00b82e719c606ba4e5c96f0366272a65dccbb025604dc09a8cb90232242c4838913123a35040428d59121a085c03785b90b7a183430585a70bf2359c48c84db19de24826b3c07900ee160463e8399122e005c17382f1035e245424d8cfd86b60d02677c07900ee144c256849b122e247c1b08cee997704ac09b81351972046469f890712262474042821b1ab201bc2de860b0bae01dc2c18cbb034a33f44864d3f825632e469f80cd11a5359603b8583197606946b1ccfd12713586066894c9abf0f0c6584cf199e206a26aec5810b060acc3964d5b928e31f44a24d31997204ac483813512260b3409b891d1ab2046403b806f0b7218342f382470a2a34c26acc58107760efc48c8c7d122d355e1dd806e8bcb17fc2f24d558b06257466b898c9aa7089c2894d4f9a9e24ca0f9c16f03e5354609d80c09a9f0a744d04d4d873226a22fec5f10bf9352e2c181f503bd3526113851e98bf0c5462f41f38b0607cc0f04d3f819234fa6a3c29d01bd351614e81d29a8708840f14d418b0634da69fc0d3120d34f62f28d3b8bfe16da69cc08f03f6346269bc1750452078a69ac5e5001634ce2ff85a29a6332e403c81370a1e34be48e8591124103ee006802f022e03ea696c3d308120fb2695c5bf00dd34a61348280918316144cf40f9934a16042c182cb05c604ac07e80f919be004c07f88c111d2020c012804d0b62183c2f4824104160834693c1e3132134960ab82e292c326d40d981b712c2079c4d24d2387760efc689c95113a134262c18d089a2304d41644d0983c2077c0098077194532e60998cb8925f343c2c18135125e34241624d0f8466342e112859a9a1304d42c189ad049a0b22497c1350b0608dc2cd8233059122b649384db125d2256456889499cf15242a08cd9896e144a458c8b105c9280e11b85850b3608cc66289dd80f2267e293850e8c130efc1dd86089207022c68548d791ae031c48440bf8272) (ReplayFast.packedGroup 6 0x1e403b8581027e03844968c7d1ad626ca070c13f0176350408c807900ee13f4070812d025e04c448e891500de16ec30785c7027235ac2c0813918fa1e6444d80e39242038c4ed4139922e26544e780e3813e0a7407240e189fa04fc05d811900f201dc2c08139027a04ec48e82450bc224ac63e893901c2171c30785bb00de2464066850112a5038607080e3013e0a7448945e1848a1784465c501142117862f0824500ee01e405d813f027204f448e813b09fa04642c0806f0b76183c2e388f911de31f444dcceb013e039414e89d28bc3091409c813d124d091603b8079017604e46b5892a827302ec6a081390bc201dc03c813f123a284410c8245199e263a09cc5e10176091409f891509fa350408c806f1136333c09c88ca913716ec30785c70232160444d80e313360a744e789db18fa23a244dc79911f2226c2c088ef18fa24ea47cccb312a51e664f4899089fb04fc12280bb1a8216043cc812f0262168427e85e111f231f4464893b89b624462c88a009193285421488c891f306dc4dd4799827e02ec03c80770b0223e409e813b123a24444958c7d1ad624640668798923324841de8918925704ec495491d923a085c10c89cf1ad6276a48ecd41132226546b589a69223247447c813b027a04fc05d8d41023201e403b858100de16ec30785c7127631f46b589391222037c04f8ceb1241244647c8939027a10fc14e8911128124e605d8d41136224e249dc917132a273c04f8d468f331e644a94933934e24ea48ec8f9027a04ec48e813f0b02249c4778c7d1266254c26d8946926704ec4e448ef928a04044774927817635044c889af1341247609f80bb00f201dc6b5892691f323e44998d61123924ce47c8581085224ac63e8947019a2462495c13f124f2514066891691f302ec09f8d4109fa160409c85a10bc223e44f98925942a31f46b448f9827e23e248ac07900ee16046b38d5f13e635b44b048f988521644464c581195d178609f80bb00f201dc6b345a18b02273c4eb8c7d0852274227ec9930852267209fccbb0176350408c85a1128604fc499892712560864037413f827e17842d080bb1a8204bc464413f89fa250c2d08119027e23e40378503142123e647c85e1048a04642dd860f0b8e038404f8925122504fe47c89430b42046409f891500dd24ee4c8821913b5245605d8d41142208644f38938827f178409f843f027a34ec488c0cd138904fe47c8245197604fc667893f019a23e403c8581123a10a448c8399129a0bc448a48f98bc2168405d8d41027223264c889db119223a626d89d0919302ec6a08943023217842d089db1322086403780790b020e644a682f1139913f62f085a1017635044648141025e24ec4c889db043213f2464c8c90272091466788cb927e033448848c98bc2226e4a0810111d117864a185a1197602ec6a08119134e01bc2dd860f0b8e24ac47c812d0262226c2f088c901be027404f88ce919302ec6a0829d1335226e44d80e5013e34ba44dcd4f053a272a2f0c0ff017635044a181190b42269c037892b11f204c409685bd0c1617e42dd860f0bc2171c12280dd13d225bc0d888c91196079444d48cb80f201c42c0858500c601a4008803707320eba464c8c90b22232a4b7c047020a23242c889009137074c0b4896f09b6226a4f4c9a1139716444ce492b8b4232ec03c858113660e644a682f1125523e605d8d41133602ec122829d11f1272608080cd119d23e647c8361036e272247cc0bb1a82250c08c85a1134e01bc2dd860f0b8e16e430685a7048a06c401f80010042037c65689349193247447c88c9013e041406f49b38176350465d88ad915a24ca4d8c0bb1a8232d24d7c0bb1a8232f449c49a7842e35624d2c06f129b16e430685a700460d6c01f49438b420f0450845a18b420efc50481310276252c066891a8b4316845064929826228222d0c079023202ec6a080770a26126c49483611336085c2d049299252274c1228ccf025e24fa49dcd3b13ae04bc4a64929925204f44e9492993a604e40668141048a32ec09f8925999e2442122c245124a2694097813919ee24ea492c24500f201dc2c2892519da267c4d9492581763504122898d00f201dc2c08925134e31f44d48d6b09b626ca492c0bb1a8209144c68217023201bc2de860b0bf201e42c089b106c224941a082e705da3532492c07900ee126c24e8d72848b01e403b8585133e09123ccc3bd1251091605d8d410bda053c1228cbb023201e42c08799124a24cc4a98d4f025a04c44908a15013e32c403785bb0b7a183c30585c70bf203942148a0518fa0e644fd82e705e20cfc1ad89e8924b02ec12285ed1a82053c3cc81191336136c494806f0b7a182c2fc892900f216042c884ff124a04c44a38c7d0732251417382f106820d6c4a1492580f216045008c7d073227cc17382f1124924a62c089af07860f04098892892c331f450047999a8234ec4ed899113ae13f626d81191a4601bc2de860b0bf2338a122c0bb00f201dc4b2850f0bda091416689d2848b259405d807900ee143c2f682450f3235040a78a11023213f465b479980f201dc28780bb1a8213e44d081e7139509160a080bb00f201dc4b2850f0bda0b8c6a08583048a25843cc81d11342264465ec591133a32d609d89e7819a24324b0cd41059a25844c842458176))) (q (ReplayFast.packedGroup 6 0x1be2fa85a6807b01bc04389ad007a01bc042834c8143262446489fa807b02ec01e806f010e020405085810a9215042c189ad13a62844490829d0b22282426d84ff13fe1ec463e83c7023612ea050c06f0102021c03f803d017626b44e98921044e0a7403e80a1036e2702050c3cd09ba16042a485410b0625fc49384b70f6101be050806f0b360494037c06f076e02ec2c080e11a46114c4eb40e181c20a742c1803d0b021eaa071cd5d0f2d038607088cb00dd038603780a1133602761db889a80df0284037859b024a01be3ce85a1014203846a0814f00de16ec30785c71a7e274c01e829d01ca027447940e18f3a03842df806f0b7616f4307860b0b8e175c0b5821f13a616fc4a880e30f722622071c79d007a0a740728099017633ec27f80e2843f274c0b580e1043e262446d85911301087e3ce80e10b7e1684050803d0b0a266c2918a11048e126c27d821e848f01bc2dc860d0bce160c0f981651aba07840f2824082d70384050803d0a82152419e84bb0b0216144bf85231422129427c887a81c31e74050844f1ae201bc2dc860d0bce17e426e85a1007a25fc4e9816b01c2091c284479d8246274a2fcc44f014235c44bf89d302d6048c49381f2889f16842c1897f1336274c10d822d03be048c22745a1814226b2227c1e5007a357465b42478a2a3574123421f8b0213fc43d40a38936149c28540a18176028c11180a1076e087c6b38a11077a046a10fc3b70772046e47489fe8143028c11180bb0142048c227811a8143028c11180bb0b060b2405080a30446350410f8d6713a631d4477421f843e13742d089d30b221f4a2d0ca1109bb0f344f740a18146088c05d8583059202844e985f90146350411180a10b4224cc26e45a18a26266c24d89d30f3a283410b83611a05028605080a31a7e28241e389130b4102860518d41007a028449984dd13a502861e489ff13a602844cd48ef9a8202ec2c084530fa716044f98925133917e605d858108a628222c7c5810b061eaa26ec06f0b76183c2e3803d09ba0a740728591013a240226ec59111dd028614e821700de13742c785bb0c1e171c05080e4869b02ec1128583058a0b5c669893e8147028c05d82251989028e4e980bb0b02028c1db84530b020d346af8a1507820ef44b08916869b0edc2c085fb18fa25ac50440a381460d3401e85810a9215042c1807b07960f3c1e385a1043e25fc4ff84bb094a1ec426d82b309f2266c3e9887b027309640ef40a3824617e405180bb044e143c3cc897f1336086c0b581388bf317e4051cc751411028605180a10a6917e609183c9079a27fc4bf89ef05da086c03785bd0c1617e449389190681249e2518a0c923b088403e40e38182038a48bc9f30b2227ea3ccc58303be096e12d807c824b08cc3cc403d824a160405d803d08a51e7617382ed06ea27fa08dc58302360b244a0444f99a6274a1bac581073100f601e8125079e274c2cd80bb00f6160c01e89d3058a0b5c4e0403d824a02ec01e843f1a35087e1e589ee807b049410f80850102231c04389ad12420a7403f80bb007a16042a485410b060cf448e844f125217ec4938a1109760e544a5897f07521184252891706ea1e72494c22300f9247609283c71239249e19e85fb13fe136c5084921918e13f44cd45fb8a9215042fd491d843e020404381250b4227fc4d688c709fa136c4cd491986c2283248bc35f06b6279210fc581024a02ec66a821e91d316041cc82f1072a161411188e900f924561188d6a91f3114c1e583cf13f5087e10f88f91227136c4ff49118b1a14d22fdc22719b116861e78a10843f049410f85810176335210fc125017616842fd8d3f043d0d3605d8ce8843f23e4092899b069a0494091821f11b702ec2c08ca112f5087e10f806f01761604663858303c605942de860b0bae087c0d2434d843e048c03785bd0c16175c19e834d12fa27ac0d4434d80de02ec2c082ed069a331c2dd860f0b3a160c0f1816502de2554010800b013a236a1a6c0bb0b02160c252845300f60d3247cc1250b4228422fdcd150bf523be2de860b0bae26846a08989056216fc6ba8167034922de108821b12e5226e2c285ed845a267a2d0c581017616822f0c5810b430f3c2294125824a282227ec2211a95082e26c8534824b13f40928c75041617b44e9420b89fa31d44e98ccf1381049627e889b18ea049404389d3044a26b2092c4fd0bc2226c63a858100f60e6417882e70416357c092806f0b7a182c2fc8d0b09fa28442d08977116e273244dc89b0176160c16489d291d3023c1da48c98946286244dcc7509fb13f450447998176331227ec4fd044e082c03d8429024a16044ff8c7d07320bc44d689ef13c2021c1df89a489fb02ec2c085850bc20f241ca839900fa0bc427e83b48bc310a44ff44fd811e2302122c08f0a4d04e628980e1893607ca05dccbb126209142c185810f5613f403b8079017603846b38951027204bc14e88e913b513f603b8079017603846b38139026204bc6a08798848b01e40708951027204c409780bb00ee16846b388c9122204e4214892881c304e409780bb1a82266c07085810b06274c09fc29d0f55038605d8d41133604e409789d3053a04e4070807902620cf4040803d0b02160c50488c7141a10a41b089ff0f360e541d48376827335bc070c0bb1976) (q (ReplayFast.packedGroup 6 0x31dc0d345bb846614422dcc2ef06a516de2308c9082e705cc0d045b18aba155c14b45a38026029c14481a08b4332141fd459d85de0cda2cdc2f505e615522c7c1ff0b1113760c384dd0bc516361e9830707d515fe67f83408afb0844677457b8aae31aa2bbc583190100f601e88948a73155c2bf44fd8c16180a26ec60b0b9d13663068974897717c430344998bfe1812005c60f0015125e30785f2892b183c2e6400b8b3a002a249cd0f198912462b38c9c889f155c2be443d8ab2124a145c55d05150aae2c182aa87ef156c1fb44398b0210e221dc581087510de2c0843c8857160421b43fb8ab212421fcc55909310fd62ac8494870f156424b43858ab60fea1a6c55b07e90b062ad83f885131574144428d8aba0a32143c55d050d0ab62ab857a8553160c156429b8b060aa210bc5671921082e2ae8c7082cb0bdc63741638066058a092c03d114d03ee01e889e81f300f444e40e5807a2292071c4ed0b11038609680c4817713c41d7409d8262114a04dc461013304c4228402b8bfe17ba012c025137a00ac01289b480570274012812505be00ac0958cdf0b0a0ecc070402b804a26d404e8125004a04e416f80e3070a00ac6a081b501ca082c07289a3127e049c04482cd19ca32da015c09d004a049416f80e3070a04e42c188b7013200ac03b81190136268c49f8cd70b0602241668cb70e4a074406388dc813732e4483890f011234c2015c0e101f614e42c0854d0a9216142c18cd101fa004c08b8289011601840d08491063e0112012c125013a00f401288a713a226a40dd81c1116e25f44b38167034a176c2ff85b7005604ac66f8cd1118603fc028c08303da009c026402b813a0494012803d114e06ec4be81c112ce059c4e888b7034a174c30685e71352160c171894701120b34392824103a207946848996804b32e429c85810a9a16142c1816b0376070404d812b19be024466880fd041203fc0068d090516011405d8025005622d402882cb01f216040938165196e0e1434141658106231a028c5390a82058414b84190aed00ae05d8585041216044b988e1117e25744c6802b03d6059c0d286830bb60e0c2ff85b700a10096485890f123e242445788cf116a059c0418025009a16cc2d8860b0c1e173c2eb85e90312069c25e82428137274c04cc2e3116e038c1c283870416026410b8937126a257c6b285db0bfe168c469809b02c9026645b820b0b02160c07e8099042e24dc49a88d302ce00ac0d2824d801634cc2ed4217824e22dc65c821701120b3465b81e51a12031c46b81e711b9085e06388e0841732e4483890f1212047c04482cd196e07940f38d0912190596015800a827f160c6a14139807a228a070c0e101c504960b581c3138103ee2c0858301f503861c180e10e71027604e816b03762702051c3cd12290276498809d13a502861168512813b028404e80a281c30acc09c40a38b0a148c2a48541142226b4259888f09fe1e3a04ec0a10b0a160c092822d03be078c0b78209013a023405185850142049411689dc814701f41e685490a8216142938216813b04942c1822d03be079405088b70246028c4d48947059a022404e8cb681470284092822d014601e446040a38b0a08b42c181df03c605bc104816503ca22dc091803d013a028c1e7807d011604fc44f40a392fe048c45b80e10b7a182c2eb85850146069a09fc03d1132248c1668cb6824b049403c80770a1e02844b2412593fe17844cd829d141210a42c740e1935a252c50480891aad02864988125014200f445381c31379028607084fd0a8202842a484b3041502864ff80a100f201dc28785830b8a038605080e113360a7403c858502720ebc177816b06da0d2a09cc5810b061cb41c1872681c30384092c03d049903862a080a100f217ec2a484bb00ee160c0708a0513d60492070c0a100f217ec2a08549097604e4098813f01c213f4089829b1a3a27dc14dc5810b061cc43bd80dd0c6904fe2a08549097616042c1898913f6286425187310ef6353c06e84fd022618d209cc0a100f217ec09f41258e620a7415984f9132e1d1409c878e81c3136c07040a1824a028427e82c113fe082e2c283b3142213fc2c0877b07061d6a09fc5410a9212ec2c0813f131225ec4c08985085212743bd413f8b021db42c18429085628544fb873109b20a6c48841259262028409f83cd024a274a09fc2210f32143a092c0a113fe04942c1822103be2824214825301c5028601e813f115a082c050824d0b020d345028591194228021a6c33d053a16042c1872d0852136c47c8a14814300f4050824d889e2292050c541027e152425d820b115a160c14e80a1140a27ac39840a1841604fc456829d0a82152425d85830e62136c050420b827e22b42c08991132e26840708ca1139503864d085810a9215042c1899509760384398877b053610ac2c6820a827f24c4126834d079a3454113813f012601f21a6c125027e0d34227c1c313690d362c18608827f00f42c08583114a225409f424d844e00f444e8997012609341e6807c849b1604092899d08521db2123c24d00f9087e127807c842f12dc285416b807a22aa05dc0bb042e08544bb40bb817626420a7c07b059104961e785fa8237089416440e59ae2053c4c640e1934212944b840bb843625c201ec03d126232e448d80c911e5) (ReplayFast.packedGroup 6 0x25d400c83b500720954104410987160e341d4805f00b2042406d8581039e0dfc2c4855912ea07d42f687ab0f4517b606d81cf11e202e43d5863a83eb1cb438b410983ea07dc02385ed143e0fe40e7837f021228aa31fc7ab115a1e9a084c63901b6073c1bf81090a4e18fc3d587970f2918e6115813500f9042606d81cf05c60504084863894571cb437e4a1f81e6075c00c45ed83ee0fe40238a1f0bd9289e1f68533050118e63d586388c7f1eac456863e943f036c0e7837f12ea1ee43d5872d0c7925d60ea80f100f91b46116850e8bdb16042f642a589ca14c423682a50da11b2e2c485230aae1b2a2f6c1f50bda16242918557039e0dfc365ca27143e25d436384c90d95289e2008a1e8bdb07d42f64a1f915a1c8a49fc14908bd00061088000924b12fc492493b927e24ea50ec30912e1013e013804e935f0d844d7497789f225da404c4bf1011286e27485268afb02242be48bf851e22fa504c26f053508a61148c5a80d313ac27489fb141201d40348067140200441cb4a0989d613a44fd839507262804008806a93f727ec50480669433077411682210a49285617882c0941b070c2924a09801e00440ee807b07252816077843a940303bc4ffc4390aa60aba4fdc07300ea077400b839293ef0f3c116807c93e70f2c30649ef8826118a4f5c15708c927a607789e093cf159c2bc49e5869a151464845a58aa212da037c06f0b492706186891a9363132c26284cf111120c663c89c11361202e428830d1061201625e84cb0992202a401c807100a200a357c167034b086c0d246a18d5e0c3435049e187b210e24eec5550b36276e23d8018817f05d464140a5814a02fa285c16d035d1426284807b0a15275e01b8062924b158c2b7421d894a08722f2c3d307d5074e0e985e51249274e11e82d493a3308c1b38c36939f32444e6c54507ed272e46d82c0809f07b402749c989ce25ca4e2c4f104c927061af8361188116d624f85b4937b085467d49bb89d616224daca5f073a289a4d9c52d050126c66198369186d26be1ac8a5a897311cc21e435b86b630aa25ac4b90a8612d24d6c9ad1666041454449ad820e040453f49a98ac2164a4d3c4f100c20ed20f9c16703e526964d28a2d1436040c51549a5934a287c0828a3c934b041c0808a1c80df0024001806e9347139c1fd49a18282116a4cfc4ef0b11267605b83f0933729540678a36932f031c51b4995932a03340698ac0932b2b440648b12932728e40638a30922b03340698ac28b9711cc25b41f3841e07ca2d2c5a5034d172605581108b6b059c10ec21d034d0a76017808b0089037e03c807502c1001e03a80730a25000614e81e90b6a037c0008007122916d62e585c90bca16d46a28003009924561068914932302340878062931f0bfc2aa40bd824e02f24c6c5830b1126261ed8334930b0c2c4c0c46d090925fe18484cd090925f6294856e92f704bc489497792d614bc26f49758ac215b21f3c52f07ce12224b9c47307f525c6260896f88d61212465c43d07f600e4465496b888210b24b3c4f100c208124b2c315064e00624b0c03700d5257e0c9828c92bb102c2b84955976a2ab40f48bc492a713a41d9495183da2a5a4a6ca79073a2c9a4a5c5671929251e2738588928b097c2934943816e0a024a0cab503d62e1a49fc1eb03ce2a8249dca8f03d22dca49cc46d090d24de200889c9263074415242ed87720bb2496c931125a2b4c0828a84926324c459749358aba1622499c441085d24c6563810714f524b6080810314d524ae01b8066925313fc653429f83a20a7a493c17b02fa1552492c20d1a55248e097807c874f0e9c2c44921879a0d42018c0310089202626684c91011201626184c7097e201248fc3d3085d246e2368488923308f4167491783ce074a48ac1e9009a34f40e941218242027c06f4913845601f2488c2ef006e0eb403384ef0671243e01c8018921b05a40f581d2921701d4039850e92130164102424392c6090a099c133014a0302483c4e112030ac40e7829a91f3023c03348ef80c2045a474c29518c923860c9828691bb13e42ca48db8a9e0fea46bc22b058d234e14a82df192a0ac42af85948677139c29343318662004419d48cf8a921622465c2f1066523261ec83f6918f0f6416042a385660a8a461c0ef0229230612f85208fa715843e948bf83360a3245bc09508c604c463448b5831e0062457c3fd08c522b627c84e29157055c17048a781de10e2452c477003110c62208430914715842b8489f84be0b9244ec3ed113714ac2b84899829a117a12dc47708ea0062125c24b04b52256232888f82aa054403e47d387fa15c23dcc0b902151ec60cd82868f5709a4152479d82de07723ccc28f05191e5e0a481088e5b11b4272443387a610ca392c22b054e3442307c08d00f91836177836b0695182e01b806486830e541cc82f107690bb6176836100df0d04037803e8c13008c04382b986ce00fa015c211059a34ac01582b88c0f020c1ce8029009d1816055826f01e9180e09781608bff008401f444b884e112a2fdcc3d077e30b22fcc55b0b1117d617d82f90aa917ce2cd83328be331a423145ef80ee056a2f0c4e90b11176e15e807c8baf04f41198c668ba70bbc2e7c3cb06951736177834a8b8f0bbc19945c5802e0cd22dfc5570b1116f6107849f0a2e)))) (q (q (ReplayFast.packedGroup 6 0x24e448d830306c62cbc3f8423b8ac215bc11d8a79056b211426687ec847715842b784dd0a2a0d540a282d105aa0ad415b82370476149427a8cc313522114268844309fa341249fcc3d0a492126451893f109125ee6a48526870f147c6a9852680af0e2c0778a010872153c2a9857705560e1c1d4811300ae25ea642c5510aed1006569840098eb10143fa4b73865a22d2597c3b512060df2378c98d0a7a330c21c84f50de128f61da8237008e07c2200c4011906160c59746db84be286a200c6db021a10044c7c7d308c510061c5837f131e10045b98a008803228c2008652931f32cc0778a010872154c155805712f60442460c2610a49015e02b8114915f061451e46db915e0dfc36d89fb01720dfc3c684dd18ee1e2236dc8af01721b6c299c283050214cc29683ef090615ba36dc8af0c7f02e436d863f10bd22be64186c68f7308b414d46f181e20944291421f84c2087a36dc8af1139193620c8c90821b1bc4086864c8cab2304661464d86fe27ec3b3464b998607c427a82370a49188636d8525096a06e41bb41ef87fa085a086c6f10f2e32c4500810d03de0dfc3dc862106fe1954484837f0c9a19246388cc309ba0e4c27a864b05fe2a22310c37f0c411ee650087b9131e195634c8654931f19240c28c7511460fa448d47b9940218864fd861883df24241bf86110c421e9c1c983c903de1374313462186fe1882312c5470af1188631086250d330c3439683a303d62702271c2fd131d0436378810c83df12e425a81b10a4904360f78797021a1a6405c8c850096138c3dc4c8586fe137463a8c81905a31dc415469981720dfc4fd86b309ba31dc358410d8d3202e463a8561104e012c3dc810d01b6050421c846507a2316c1f648278d42209a63ac1850505209e05c863f0506061441346998ac21a64350c8af0ae11a66350863f0d311a8605c863f05021a8464241ef83de1bc63d38c7489bb11c427f84de8433086439641ef92121e5c14c837f03de263426e853b0a6e086437848c189ea2302378cc81198613d425844dd8de219cc02583a084330c34661821907462704025804902d213744864c8386fe27ee6418cc289c7036c65741ef8e5a138c378867309ea012c65681ee918727ec4614cb581de263429e8438996727fc32d4cb18f2e31c41c980170c7b18f40ee4caf88720bf463a4cad846e148264ec281190b14cc1f74c8389ea147a640c6f10de631e627f8cc298ef085c1fe8a2688fb0bfc23e4c75872631c61e4851e94f7060413f4a3987c203cc21c49ff8802228a484c2f7078a0e4a318c3c90a25042608489ff18e201e41cc82ff05e228e2084c0dd021211944c68c790a7e0a6c53d890882131d8406e8c7113fe01e41cc82f1076a011c2c185bf06fe31d463b8631026a0abc133885507a6042423685350ac21e1a63cc12b025e0aa263bca6b0ed918c615480db0f7210cc3184c7593fe0dfc3838a6b0d8931c606e8c71055e14fc4c64c7193fe03dc00a8975073127fe06e838b13fe03c4079838d18e12426125890904661492638c24b0406081402f818b0031096612c85269213092c484807c94f70f2453d4c6f98a20fda635c55b131931a60a3864298cf01e4163432b86560b02550c15b08c907d630684b481eb16042fc40dd81ea037403081f51542319c07e811498cf004c00a81e300f60e62550c07700f22a82477c15711dd316e200885e987b08dc16a4b73839e1cb2599c0b71a592cbe2df886a964f036c2194ad18a6609fa43bc1610225212e21980db0229037607a81f5039e0dfc593887715a21cb4456884b0cc203743da4877839e0dfc568872d115a21da593c51f079208b45504ad182fa078c03d83990f4f0bfc568463d84421e9a0bec17d0c79037606e84329543078c00b83988df32a8437c41f583ea2b4e2c186ca95a30bc41fd41f58f2e073c1bf81f4958f26cc2b74aa18e0225dc37d4a978aae2632547c41d18c92a262b384b0950b0ddc20e484f89f213fc4274a7f888220ca53dc2570a4529e620587e894d70f4c4b547df8fbe1c1a4bac3c904ae149212ac3c90a4503d612a80f4923b08ac44a425580c204541c5838d01da03a403089750412095448e497582de23fe0ca801891ef01dc0b047af85661eba473c4f913511ece0b7838681eb03d431c47a38832118a31fc0b9126d18f60b7843c8c7310e429e82a58b0216220fac72d115a21a2084c85f10d6195420080b907d903d608482a503ea16041bf81cf01b60e2c07a87a30c721b442c485590e5a18f43d980b90c7d1ece47b88e70b2223fa27dc4fb194d03d63d18465025603d400981e3123a1e9a3d5c12b00f90a961bf81cf0b0216240fa855901b60a920fac38b071a03cc0eb89750032016423283b5012a07d22f6c32d076907d601c8208821304242c085ed0d960dfc0e780db03ea1cb43d587b2947b02e41414a39832e0e1a31ec7ab0c7928ae2658984943f1b4425a41098bda1e8c08447df87fe1b723d3c22d0a411e8e039807103c6004c07a41098b020424365c5590b1105260a487de8c770ffc20087fc82130e2c08483b50bda160418180db039e0dfc2c4863b0d9618fc3cbc2570a4d1b2e05b88f08c7716243658221041218ec0c0891b0df91b2e03e812b11e223144a481070c3d18ee0e7837f0a4e1b4436545ed82120e2c1c680f303ae) (q (ReplayFast.packedGroup 6 0x165a11dc4eb1319042e289852480930124085823b082a118a11dc23b0092042c3258395072e004417e82f1069a105c00b83c9080231c427581a100f60bfc63e8a89035e110c1ca807b072e0bf403c837f058e323406d86730b16140c21885328b1711b43588c790b1610c40c286aa8d6331e443046738d62137421888748cab110442b423b8092042c1ec8a150caa24241c983c90ce6159c25a823b0a4919ce02483d90caa28541c983c9080231c4275837f07b227a43398cc309fe1dca339c4dd0ce6197a363c18512351ac626e887e8d3711c4444469988820f5a34bc44110c919f61578c7f0555042e0858655072e0bc417e82c100911956024864b8ab618ce274898c8c3b0d8c1ae8c22874701e4319410b8092156c1bf83d913d2263427584e90c96042c31486f5074619da085c64b00920f642ad898d09ce13ac4f4810b0c3a19f4331410b8c960124085855b131a13ac354410b8092192c32a83d90872156c4c684e909ce13ac06d86b3105a012c059810a8cfb11b40c2858b8b161222339c82b07461ac2334c9b30ae119560c283d90b16246a325c04907b21f4c1fb463380ea2a821d1c04b0746162e18182c0856b02240f9410d80720b02034c4e70f4d012602484e9152e0432024c049056a01a2221c29504be0712200c4e70a3d01a6024839500f6043403c8397058e0f2463e82f1002e01a44ba81dd0536151c2008465028224fc3e04401992a32445068a8484fb09f40ee42db89ba1bfa086c10d0db6043402482b5872a0f24308410d809204340248069056a0b6c3e5840118fa0dfc1ca839707920bc463c87c70f7e11b429284b512fe06e41bb87ba873f0b1c14d42db809201a416d82b5073e10062748c82873f0dfc1ca83c9073d0ad615a8069131e213215ac0690092100441e858b06fe31f4221846d09ca330c0e784f50c66228c64f83fd056a149425a81b906f518ce22084311936036c311c2b10551162e41f8535881e228a221c925107110060348836873f147c22184eb030a19fa16dc0690ded060e274851e821b139c0c140dd89d216fa034c04901ba14d42c5840109d20e5c0088015072a0bfc1e48c7d15121194275807b002e077427381a100f201a41bf82db021a045406d839f0866137443a440189d20e541cb8c7d05fe0f24544837f09d213ac27384008b17162c02480dd09d601a427384e90a6a0e54232807b072e005c0ee8011034200541e4807906fe18cc16d839f821a045406d839f016e188a1cfc433073d18ce02480dd09d601a427384e90a6a0e54232846307fa01ec1cb801703ba00541e4807906fe0b6c086811501b610cc45188788b170dfc02480dd09d613a41ca83c9072e01ec00b81dd0a6a01a42738465002a01e42c582db93d603dc64682db0a49162e00a810d109618ca2b1c30d0bc914d602480dd09d20e5c1ca83c909d601ec00b81dd002a01e403a80690c2204340b081168a671bb43888a1d0dbd100626e84010ce90e7e1cf869684fb11dc3d940dd952e037413e804908ca31c41cc8341002202344c6899100c614fc157891d055509f6024818304f9140e26e871887cb158c2b843d789fe15942c943a1860e0ffc2f2427d80920dfc1eb83e507a609f4281846d19861cb40e7842d0866162c06d83a10a6909f61e985610c9611b4299827d1145192e62d88a287cb1dfc2b0864b08da14cc45183e504fb14d41f4827d1235192e4ff887287af192c1eb8a6b0e390f5e1e9856114d61c5c23684e50a6a073c13383d68c971c344ff87148c671c3c37686990cdd04261638c8c81bb012406e89750729037608480dd0c6518fe05b889c8c67095c4b34623830a2b8a310c0db055118660ee829a8a07220c535887887df14dc29d84b087af2c9c15743a184ce0aba10cc5470aa212c2086c0f70219060e3d38c710731043616382a88093043427584e90caa01243178183021a0124273837f0ece08640c283a109d21d4a1d0c04b0c950866275867e8307043427584e90caa012433586e90c46012c27386fd09d21ba4484837f198613d427f83a30dfe0c0c184862080930dfc02481830d32043427384eb09d2195431981830092012c1bf83a08307012410c810d09d613a432a818309ce13a4324818507ab02dc14141838432012408684e909ce22bc05c837f09ba32042b08826809301240c1837f073f0c341cf4183821a13ac274867c8093043427584e90caa086402484e70c3202e431f8c770d650126275837f0cd219cc30a830d05320dfc05c83a300920c34661872d0a0627041f78183121a0f541eb8d348ce713a42758c790d3519a627384eb09ba1ac2308c25f0a49086610c810d09d2139c1bf86bf0d321b1a10cc10d09d613a432a810d09d60dfc14c84e709d2184433982190cd119564618a0088031bcc34c871e821b04342008cb50c9d08ee0db8c94821b08ec0868a39071a13f407f85271a722dcc1da44fd87f210f419688a4888709fc298826709ca137c0e784f5053614941588c98856f15844ae423b8802160c11d85bf08c60ff41bf88a313f6213211dc5830b7e0dfc3cb810d080208ec15b837f08860dfc27e456f84be0b7a27ec4fd030a330c48d84f5060628f429244fd8db61f12221c6a30caa1a2a15bc37f0f2e0434200823b07161bf437886d284771bdc424869d07fa03fc11d884d030a) (ReplayFast.packedGroup 6 0x1efc220840d047d0b6e0f7881b03de01a435f840104de09ec4ba423f829a116a0f7c069080207bc16d8835065a1ffc1838407047d0cb61e987f5060e101c1f542db8802160c16d832d0742103453f845887430e0c4bb87110fdd0cb6200839b00d207bc137897501b624cc16dc40102ea0b6c23887c285b70b6c3f9419f833e0a2a16dc40100d207bc18383ff047f09bc2ac858307d60f44145819f123a11742aa41ef847e1b8437d870d060e0e0c2f281ef0a0508fe3d3870482eb01a4200867302ea08fc37086ef0df61c3418387df0bc908fe11f86be84f7036c499423f8e0a08fc1d083830df21e1c16d423f870625dc26e86e50f0e1b8a0bac291151d01a613d80690ce605d4077805710f203bc1eb4175865a100413d802b00d208fc3128431121a15e414a88e90a8e15dc33e82af07ea05d41b881c88863036c2998833070610c2299c0db0a65189620086730ef609ec01585830e22189237fc295113d189606d840104f600ac034832d047e14cc34c86ff0ec514ce4b385790a8e11762b3871710b10cb6200827b005601a411f8673065a279c31280db08ba13e440d84410a66157c2c9432d8ce60cb427380db01d618944b984b90f0e159c01c83150e3a00623c3c4e70ace27243bfc4b911363252312c8150c4a1dfa34cc7a7108111764128699105d0e061c080ef08b91df605b8a268ef724344ba826704fe06041fa873f92d6139601b811488e31ecc3f5406980d203bc02b862302e21bf41ebc553086e0f1c0e7c393002225aa034c23f0056100445680690ace1e1c0e7877d09f21cfc3258682839f211406d853280d308fc034840107ae1dec2b284ff08e2165427082b1039e0aa406d885687af1394220838307ae1d6a40ac4e5088224cc1c183d7102901a60b888af063203ac27685ed00d122be2f684ed124922b601585830e21226e01c847306660bbc0d984b690af21143b648558a8e3252422c4e512660e0c3a94533888232441fe85328f0f11cc27685ed115e0fea3abc2ab10ae1bf615788d70555146e11e8518864f0c9c1fa445d8aa621ca1c0c0ef114e188c3f6432d89ce1894456423f847e0e04196845d00ae10fc3c284f90b26166429482b11135117622e87570dfe1de222ec863065b243427388ad087a099c53d417189da1bf41968170870303bc06d8401047e20d442a83d318aa207213ec23d123a13b41d9843d008e06040f8423f8056160c27685be80d3230c422402b8ce610043a6806900ae10fc13e878705321e4c3af868709f211742cc85930a36047c294823f00560e0426f471989f2164a13ec74d00ae10fc13e80ef0e3114ce299845a84fb1d34200867300d2218c02b843f11cd01a607784e71086015c13e8553086e01a4483c3c7072509f615782ab045609f202bc0ef00ae10ea44dc2a9039e13823a6c74d0d851ba63d386e890eb1bbc43a86ff01b61c6c421c4e7115a1bf413a827712c91d363a68776904706ac25b474d8e9a1db23bfc717104518fe204863e8e9b19cc599874c8ecb139c25c474d8eca1e9c3a647658802203a16ac14d05a91d362008764856f19cc15b440b91360faa15bc401056e102c4ff877f0b1b24fc3af440b88020adc3c389070eae1d342c68778856f1d9420587eb056e210a205c40b0f4e20624bfc67d001e25aa4bac90d0aee19f4007801706660fd24b5c111022a0234033496787a6315213ec27d03ba257600780170665251e01981c68817228c20587e10f4e1faa49fc38314d524ce1e98932924b0fec48ec47708ea2112457c319115d05c648684ed07f610f418c8171108922be457843c8bdb13b402e85ec921b154423b867c920f31d43b2471d80260f8c38e48d3904e0a6a0ecc17f03b201f231dc8d30c76236e207883c91a720d463a886482fb05f442248c3831e13f2457c18f108922b633e817d055d2296137819b0515227623884f709c1220e1e3845090ff12dc25881ad0a1d21e633e8111022a003c0a9806690eb1c3462a86ee90e71fb41558857825e0442425c4cf0dc5212641382aa908b209c00c883f81d619f2415c4110fe9115e6098457169d209e13a827700311fb60888115011a05823e9c29b191215523e5c559128d100620083d913d203bc3e2c437078e188c22847bb85e20e4a3d3c38309c91c762ac858304ea11dc2aa471583663252200c71508021bb438e87a7064610343f947a78f760c0c1d287a708bd1eee194881a8e3b110427283830e3a0ca440f47b3881a22623d3c0470282045a38bc47109fe241c65347158e2a1c5c376885b09f22174353851b046e08f446987cc8e2b1c54200471d89f2164c2cc85290c4314ac15884e1085e073c310471588821c5421780db0e3314cc22e47178a6a100238ac3d105811c4627385be8803100442a470f8a8a0fcc648440188020ca4376870e88031bb4200870f90c6207437fc4f90706316435584df039e0ac429782a901b6315237ec3fb190a0fe237ac383115a073c14d82b10d551bc61fe83848ddb139c56946df896e12cc36dc3cd0695188e03b813d19191396220843112d6036c297852b09ca165c0e786228d6313b419489728d5713e426f85290b2919ce2ac84ed1319192e11e851a8b1711cc1fa45338282044202bca01118613b402b44438b06006413a89dc88030b0427688da872f13b41fd42fd8882))) (q (ReplayFast.packedGroup 6 0x54437e828b01de0b6c03d845308c50b6e163879d1411067e45184310056067c16d85bf02ae11a40158413082a1ff4354818512360c2441045bf805619bc20a86a90ab618cc209841507031ff40c2838110e10b6e218866f0056067c16d85be8cdf323c01545bf882a1c2a218c66f086216fa337c2db0d850c7618e83848c4703bc21b45bf85b616fc311829717d5188e0cf89cf0b7f067c01584150eed16de0398071058d1636391867707421b9a2bcc02b0dfa188c2b6c15108c915a62a983f68ac70bbc1a74471839600c40e244598982223216dc19f08b2160c015855b04de0a2c2bb80ef01ce0a2416d8293036614cc1ed82c10b360bbc2b484b50a0a141c229889488b311640cf445d8706208222cc55b0b061624279826f05160b6c22c818d0b1a14ca15bc15704fb0a3c44f419f9146067a13dc4710ad908fe2998286839f0c34338419f833e073c13782670e16250c41e41cf84fa00ac2c185bf09e61b5413e802b0b0616fc279827b08ba073c2a3864d04de0adc11f445d8ac6036c088802b02a211722b1c02b0a8e19340e7866f04de1afa13dc02b04fa151c32681cf04de1d8411f83d307d60c3413d445d8212093c2928233045a0aa20e7c553005603bc4538437088a073a13ec53f005618cc13785470ec211742b1864d04fa0ade15b85b68ac71c142bc85630d4d16de2f2830b0d2109f613e86dc8ac71d2c18586c688bb160c2df85470aa603bc4538437075616dc08943a1899613e422e419f833e0e8436c8563033e1b5a36cc19f074220f22b1c85d0ac6208236bc0ef12fd0e8601585830b7e13cc1d086d582ae1bfa1d0c75701de036c1d0823f0d7e158c3aa46bf901e1a7437b818515a2315211fc8330d4e206c11f870487431d5c077802b07421afc3b0856304fa1f8a35fc2930a710e8641983a11035067e0cf87768d5b039c311468189d200ac0778cb505560abc6458445088e244a2bcc57909fe13e40f8887a8af31e8c369813108a60f3c20c8c4283e3159c326419f8056067c0ab86d30b0603740f885790ace1a043fd830b13021a7e260886c8d0328ac34885ed0ff107c641d84f90d3a1fa4265845c833f160c01580dd0d3e1ab40cf81f107a61e8c369843f02621bf4219c0db085d07c613e87fa833f067c2b386810bda1dca0cfc6ad1456109c2ab802b033e036c32684f908661ef434881f108ba120c2f246ad8b06037441d86ad0ace1a742f688388d5b00ac27c869d08ba132c64884190fd11a7e2c1802b01ba1ab434f85790ace216c35f86a68da7106423446bf89f217b422e84cb052a14e4400469f81de0aac15d82bd0d3d1ab634c876c8d3f00ac0778c8b00fa0e2c2228a048d3300ac07786fd02a20442338c30b0fcd19be34f88110fd60614184891a8c970c2c4b8462587a61a72310c3d3107917b625e84f708b90ade13382b68b33153c1ed86de805700ac3b7459388f2276a141c185050511ee23d88228b1b314429ac317058100ae29a802b0eed14ce0c68199003114ae1638233045e12d228cc4e90769140e137828f05111376137828a88e314a424343a18742270222ec9390a32079c16c445983320a2a0e9c20d03a510c662781850d010a0e48d83e90505100627985888703132c49c432d861a0c2c3f2402b80561dba16dc013107d0b561fe8c9082fb0eac08a402b80561dc40be85830eda0cb43d3877501ba1d520bec2d501de0b6c2a28553055605f464a42d585aa0e043d3875487030e043b643a183020a2a196c44108da13e42cc86210b250ab6201877c847b0a4c15641f186fe08f40f8804712360c0c1d842d58d020cb406d83810b0603741d082d50ee90ffe220885a85ab08f416a43a18b0603743e783a10f9a10bc295871887af0a740e343a188821f32196c7ed022201dc0978c8c85b703bc3e288a685b311b427042b7830a09fa13ec30b0bc909ee18586d8847f06144e041ef816e1baa0cfc5830cfa0abc009801707c6249a0b8c5830fa501a620687e880af101c3fa402b82e201a407780570c4600ac37e8553110610da015c057005603bc311845100f60f1c6468111086e0b640c8c545192905c603480ef04de05c20bec0ef05b204420b8c577051502a605480c280d319cc034856b0e9a05c40be81910ef20644034856b0e9a09bc200819f10261bd4423419f80d215842048570832319cc034856b0e9a05c40be840100d215ac3a68191033e09bc27c89ff0d3e192c65287c2833f27fc4204191880201a44ff844111ce1a6440b4069833e05c4034874d0d5a06440be887c832309bc27c864b194a1f52034c06903221c120cfc673033e05c40f7874d105205f413786f5110907be200817100d2064437d83d310e9067e33981710802067c3a681ef10320e0c4bb817d10a507be2c6819f80d210040c886e907a6110462e86ea832309bc0c8417d84de067c48e84e71086268c0be843c83230a4c3d8417d81d6317a0bac19b07e905c615b80690802160c0ba81ef0bda1c44457831902fa064436b86fb0ce21c3438d817101b610cc1bf827c832305d40f785ed0b061c44457831902fa01a420081910cd61c0411f86d2832305d40f785ed0b061c44457831902fa01a40c8866f0e261b5411fc4f90c95064613d817082fb13b40be826f055e03ac0c884fc83df07bc40e840103de05d416d88110fc2) (q (ReplayFast.packedGroup 6 0xc7618e867a9057142c0e64829969a29040688b12904b034406b80d9157d208e41181eb03ce29da411ca7303d22c6a40dcb05073a29ba40aca1713ea12944c1481380720ce23dec0370ab2156c17887bc9023204424f84a313f120464c3849d12f1194601b8650901f0abc09a829a885b0f4c21648018a4e024c3ffc03300891fd60078017066d1fce0cd87648fdb104c2344669816619a23f5c41307ed1f9e0f581e915c11f96149894a8fc72d240668b1e8fc3032457847df86c227423bdc9ad0ef51f4e3e987df1442079c51247df83d207ac52447d5837612da2d2c5470b491f4e5118a4703da293227ec4ed09f90fe61da83f91a72286a3e7c017002a09e2032c08f00c909ae0c98202816309ac05882808f9b024401847cb8b0e149a3d9c08713551ebe3d780b70f651f164be84848f67155c2ae84090e151ebe3d785570ab6236a3d7c55b106a1ecc3d785570aba03544e3894f02ae0a5a3d9c55b0aba1ecc204864f0def02cc37b47c382ce1efe10781a68f7b0ea419c47b38aae157438585570ab620f405c86588ca315642ad859c8c53194405b86288f5f155c2ad855d0f5e1c2c05b883c8f5f10241fe85590ab620dc264883b0f5e1ec620788348f5f161c29388b708d11e9e147856e8f470dbc1a545c5801e17120cbc1970f4313bc21e46d7826e1b5a3cdc5590b120eb4277892a8117005c00788d2805f00bc04546ed8d320bc4012446f89f21382182c4ef0dd900261e78756800b07b400480050baa347c24a804f031211bc1828484845b08b40f14787882a3242083c7af0f9d0416083810502022a1a083ca7d020e2cc23bdc77b14d9040e564810315a91dee56b810315951de656e8a7102062b3a3b1c107020a2cd23abc2330a1d1d364cd80d9019a2c8a3a5c22f038d076e49381da81ef109c07b424183d20834120474785223192037c4a300dd1c8e10d84d88e3b003438e413b8276031238ec01506691c6e00b801504f2166a38cc033008a0dc423446658cca128c5c1848317ed19965b38483172d191e32384cb0cc91c5e0488713825a058222bc45718211c463f6812d02211c3604881608e0b03140618071001a01121e2c3c505ee0d4a320c14d028e1902380c2310a151bfe01c81a08df70a4c0cd8855050d09ee264827a8d4f02440ae43c180721afa10ec3c102ce0872150c269054109360b3824d0d5d15fe21f86a6809f020c027421d894a15fc10e46ed832e12e2318c1ad0965048666d812084c32bd452a80c91645085603b80790a1d02062ac84e70102066c2d0408181020984194821484c3139c4bd851f139218c41d7421589ce1bb4293826108420852376c08109ce1bb419489ca8ddb1b2c21282970c762faa127c24f0a0e1492365c4e71289020627385590102065c2d0c8cf0879022e04580668273055c44f400181060002040c4e70a4e139c04084b9037e06f409c86ca8103020423bc1bf037a04e43e54081849e098412f808109ce0fe421e832f08ee06bc14b80450391020627380810b4117ce21084688103139c04085268be312ac2aa433382ae045a040c2610df61bb427385f3033a12340df81b1037a0ccc46582ef01020ff410ac46902a217c2040c92b0da610845f98be717662aac52a8be9172a0ee41b084a30102085403746fb867617cc0de863b08362faa2f9c25f049e139c2ac84b9087a15242a8854308ee17cc0d78033052e072237cc07311ed1bd609580fc8ddf006407588488547074415146e9932a29044cb8a2e8dcf280c07d46e384aa0092370cba712a22da236ecbb3178607a455546d992762ea454c81ed16d51b5e09e82aa8dab1b545d68aa503d62dda36ac6d503ce07b454e46d5952607a45b7431d856619e2076c0ed06391b4e11081de8d8f00e41fd416f82de0782362c26f05111b0609a80fc88bb117442e46bf85e20062356c6ad15b628cc0668ac48d5b1aa451d80d3162d1aa606380c914891a9e1dd85fa845708ac0f1469986ea009234bc69710b9144e11985128d230acc1684683871a0eba310c62110b91a06074843884ab09541ca46718b7e0a22218c4310e8d19be159879a8c67103c41542c580e601c416245db887a154414545bf84e209cc00c438987121fb22c6ca7f106915e6159872a88670acc3d042cd97be2f0c1668b4c80d3100c034443185661cd21d0c5610eed0e26098811087030acc27d434180aa045a18ec3e108710b6e15d85da8213067c1fe866f02110b561e5837a850720f420387fc8213067c1fe802b021213a4319846908c614fc0a886810dfa043c1d98341071231b2084c19f02120b541fe831d05050b56084817d033d0a0e208874882fb10243b04109833e0b6c141868707fa042418e83810b1904261fe802b08c610fc356817d08a6217403d8621086604220bec58301de1bf42a9853f0c4605f42c44283833e0ff414189cd05a90a0e141819f08620e84015864d0f46151c21f857901b619fc48f8682886300ac34c85470c9a0e86218869c8507067c1fe89cf05b6067c1d085bf0506101c36e45bf8056193436987a30a8e054421f85790d32036c0878453078e0ec418186c7123e1b121d0c5bf07421fa22dfc02b0c9a1b4c3d1854702a215e434c810f08a60f1c1d883030d8e1b0216dc19f07fa0b6a218c4070d210e861d0883a85b700ac234826f0056) (ReplayFast.packedGroup 6 0x66433845db8f62228a164c25f0ade0b94097824f0591054e039807100ea054c16487ee8a070c44270c34906ed131e2c984b687af131c025856b114623fc20983d6898f228c208c40f0edd0fe6138828a87cb140c16443d791921fb44f789230fd6027465085450a9e26ca025c3e509860f5c02587fa87cb13843fc83d7899e012c26384e10f1d012e3a4804b13920e96273819b0bb501a6275826b0326095c62683d70411012e3a4806909c215ac26684c707f21a8438f8081099a131c38f862d098e189c33a83e50de6012c451836307490f9626384cd07ca1c7a1fcc4c7099e138443683f90ad602044e443f989c2131c31a84110cd10f96273832907f101a603483e50e9f104445143e589c20f943a744e18e92133c3ba84e1060a27223b2c7df135e2972336ca5306c22f92270c9c90fe61044336855b09ce263428f84f509c21d924e6c13708a1272626687709097085416444b9833612e2367cc4f03021b3c2c54135941215dc09a852a8d9f0c0c205466d80d2228a2b8c593096512362ac848d139114a60178116872f01d4132431986320e5a270c18109c100d601a811689c3313c2b8852909c21b3c0e8866c8e4311cc2e582ef0dbd1b9619184130ac11a8635084c310951a8637284c70e4115862b0834d07b60f74350493784a6345a45ac0b7126d1a860ce88b48ac30fd42a7834c870f15841c383cf0d41272e03c83cf154127261f98554920f241c02449c1843e071a4dac037022d26ce28284b09363075c10149478072251a44dc3c506ed05660ac889a84fb1e9c13e89ad825e32a40ae4997993e265c3fb47378c660fda337c66f0e6d26a638e89388f2f13ac3cb45f98bf200aa378c3030de102be057832b003126264da8a5a8deb1bd408a438592fa0e141fb803913110cd638d83348e2304cc38849a38f9e21f24cfc16313370a7408b41fd853a07f40e3424784ba091a4cbc4c90ff517ce0ab85f2839f073c6134995914e0422236c46d03a213824c8c55d0bc1263e147895e930f13c403082068fe3258416041cf8fe2073c40346f58dea045a4c1c31706992606174821c92ff15a4144497d8ad20a2a4bdc0cd018e22424bcc787082a27321c8c427072125de0c984dc92eb154c160496398422e742518c0a908f0184423495d8582154c144495187b2314a1adca6506b630da4a7c0b118410c7e18f8396929b02b44b549459922150c1fa49039842303c26d8bbc817702ec48149439552020c5e0493f86da158a25cc4ed097124ee1ac8c32873b2aec616839d184521e643c8b5c927331441604933869208621f0c5810aaa0f841ef8018924f2534594492596ca2d642528b44924711a40988462905320a4012491f94ca145c52747e18fc2294248ec3c90725243e07983e1015d24360b3874291ff1d8420487768fcf1f9c53748e79886145c5eb46b78d6e1ae425e86b290cb107c1b946338aa60f6c1ee85330515103631987fd078f10344324375826e0f1c651801506e9236e2a38551096522161d989d7075d1d8e03a807902b51c0e02789631a1904063b18a8d02022a02316c2570675033e0678a288c5718b4315418b831623fa316c2b30c5905de0bb82790be1198e33184cb0ccd18a631480b501661c0a35dc2b30d751f6e13489428f6b2d1c28b8b6084831f6c12087b4829322140a486668d2315442a3854d0aa6249c69b822d09650afe03c807b104e0afa120c14d0d21067e0418240821311fc084412388fe067a000c1230001235e1e486d091a715042a48509096e0f342c08c7d0eae00920ecc27503b1233e04382ec8b4700342d146a981961aa2141c069050520fe177883e919705941d9482b9056072a461c20f0e85090e01b82f107520cd2026c083048601322fcc4eb0bf122de453802a915f09740a982e4915b159c25c81b30b9516e61be85b906f51c562b3847309721c5436f48a789e22632411c559133d1fa620a88e884b7063c12d47e3902e313414d418786620cdc01b83b2816313e427f888c80171f8c528400582ce07b401385d5000a347c24a800b00a202c40c34069882210243f4405780d2015c41a4047808e208c53a489d812a05822fac7cf0be9205e11781ae8fdf094417144ab8956129c0bb8278865b0cb43f78309102d226e12e82e4912b114c07782c8910f03bc22948838a3a1622023c04710462c640f68b1c90fb17d41a545ef80e617ba27ec013002e257427e833690f70e74606451383a22272050c0a10a260a6a07ac4eb01e921e6546839d16a921d642a828890bb09cc061485b8bea0d3a401c55d192a0a142aa45798af21cf222cc8031362116426684c7110d11664d8888b08fe26c422c4857802e078212dc25b07e909662758258864f11cc1934849828a0b42423c4f10411211642287b188121ec241cc409107120164028aa7152a079c54f484590ca100c41e484395e6032452948418882218a130c26110822b0406b8a36908303440658a2e90530024508474d8e9a20a2406c13d08a120261198922900b20145d781eb16f520160f681e916e1200e4018809100a203241fc2f90581088e11181ae8be312a42578554894f129c2f84833924e078a1a9c3cd06a520be1e6850c807f332401f411f823e084426c459b8b36243a3a1c4a3034d09ae275825704d51cbe3a182b30e5d1cc63a282b30e61))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc341826f04160a6c470818d03b91a0e0ed853500d6105408d85b704e210c45ee41db8d8a076a147c077051e20aa130c9970ea1076e14481db10ba09820edc1db0cab0a3414485530a9a151c2a88803084110ce219873a87cb1cbc39883e508d6121450e830b0ea516fe21885a381622f820edc97f00d6046c0bc8415051209cc061827108621b9a035c95f0d8a01ac0ed811b04e2319431d817908622f7a0edc41d00d71b1408d815f02f2168c632828d051206642a9854d04e616fc4c1806b018610340ed45a38512151c64a842289bf159c211439780f60e5a049c55d0a6a0a7404980730dd910063378bde87cb1cc4260872e83b70a242a385530d8a15743748535037e01cc16681db0dba19ea180c5a301850a3e03b807104c9054e1d088dc829f19541ff411b851e046c2b7889f025e097c292823307c9046e147814f02b208fc2ae88bf12be0a3414486c5033215342a385bf02363254031830108020c441d8837f05ee0dcc1fe88a30162054a180c5510a8e0d2425885a50eca06c416f427d8742165a0a9ccc30d36137a08dc8ab1a2e055c08d813d08c9053e14786c5029e097c44f856f02a609f20a7c23f051e0a242a38c9504e61e640c981990b7e15442a685530d8a157434187a50d22053c3d385bb0e8e0c9420f88450f360c0417b86f308561e4c1ff804b18910c06180878308550c06360896b0dea162418883008e8f1e9414786c50f321a0c4d68747037e1ba23d3c6910aa2151c1a4887e8f4b0a3c341823f0512151c64a8799064a107c16f879b837e09823cac6b312621eda0a9c1530d2220242924379839612bc1bc430187560c0232ac7950c6a12f432a47958c6a12f442f478385e20dca376c83304010d961b282b68dcf1f8458f46b98d66132c35c43b58b02161401286ed076903ee2c18d2501f61d9445d43658f060cda15bc365056e0da41b18a5a8dc7160437141cf8662073a364c81b15f90d9615b8c2b06ca29922b6c015066d09763e6828c847f0a3c12e823e894f04f42b6423f8d9208fc147868304c10b2639b8330839f0adc4cb81ce856f309c5308367188108fe11f8421056e108a11fc28f047e097629a825d01220b92148c8b105bd08fe14682910f2a1e9c12f823f0dce072c12f87a7031a157440b82c904de205c25385248f2b263c148879500720a242a685bf062e24d418d84f28f2b2574148464b8a8a0c02148c7990c960a440e0878f8f9a227a148c28f0522192c12f81cb0a4a1e3c41887488f1f12b449042918c961084148894b0a150ed61da83948c97192c2b582830842012c1478bf28f070bbc41847818162142462547658466212a00ec01f003a29ba3a7c1cb102e0b7a1adc76506b51d1e17289ad05bd1d160d986de8e3f247c53446d38da621c229ac03105190c5e18b8534800b059c00287be8de7239c62044f989f21fea364c29110e90ffe1ff88628d6b1544180466799e61ad2325c64b07fa1d1c141464b8c961ff4333864b117e1b24369c4cb10d51b2641e898510d5199e3258421051e214c33380b515e9192e148864b0d92252c28484f917ea0a444a586fb0fee12f43fc46c98c960a444f386fb0a121b2436986e58996131443346d397ea28ac367c4f710cd1b262848837099613e45fa46a38f4a0744351464b8ff620ec4f386fb10da192c43446a183a21a92348c07b19c1053e09e814f101919b63368bee8a5f0c2c242852f07d51a360a3845e868b2cfc1a28b408d17005c12b818b09d626c229ac535051119d60a3868c8cbb05142ed465b98da0122322c76b0ed20e0439445138d161f243e385130f2918ce2f7860e889b139c226412d818a04ec09684648bf318cc16045db8c8a053432e4327864e051463487d68a6b154c2ed44fd8b0617e223ac53f0d210c6623a8318840f0f6c29a413f8b0a082409f820680df0d84037411f801e13f2044c089023d190e41c886e811b02343cd43278c86053432d42b7917e0a3c33a82b7064d1a0e061827305110e7e407839e83c7261c423824903c508b611684b48ceb18cc29a86268ce3017401d46698da6071231fc74f132d176e19585be88170ff42348844870f1f541bb423f851e154c1ee83db047d09c60258c9e82fb16144a685548097012c1c384c30bb609c4372840b02fa1da431f86c882fb05f402585db04e2102c372867082fb09c402585db0dca05f2205c38709861dcc02585db04e21b940be840a84e30e1c261866904e219d43b48783116a1b2233ac66904e2176c3d886718d861b3c3b042718cd21ec402583870986176c3388783033609c463d88990e8919c633485db0f62102e23981750606102c3b04669870e130c3b985db00960c8c2c5819d031e24e22edc38709921dc2193c28f02ae345c455862704a6097400a801109e6019c49a8ccb022509c62a8827104e625940ba41fb83f623e20cec19d064d12fe204883a881f21b425f8868870f0e1c3ba40d1963e034452843d7989a080a078c0f107ae10ec2a986d687af03c421b438787ae176c2738387081d18d642c844110c1176e1eb8773097e1dc22b0c4e906220ebc3418c7d06ed147e25f8730870f0e1c28f440f8096176c45183fd081e0c8c2b0440f87ae228c2078783097e1e02316c277121d142e12f81cd0396142c11782de864b25741448313864a0c4c2df4627851a) (q (ReplayFast.packedGroup 6 0x5e413e80810306319464a83fd0a8a151c2af8567050e2f840c0800b01a203a418683aa81d324a443340d189fe1d6a005c0150186005c0f081790b2e10fc2c6842b0d020e3c0b0807d043e08d40da800a81270c542264081823605e406e8069002e078413e808104e21e34049830305e20bbc068879108d6121424e8c0309b62ee2068c1791842302c3c884a10b29024e08d80dd00ae01a413883250f1a05e413e801703c20204460835505ce004404984e90ac214941d781bf03720bdc10e86650f21024e0bc878d00ce024c074879108d61d7c1868bb709122abc0c0838081273004653880a81030c9400a8349126612d414381b50186107c068406980ae0204470826b08ea01a2040c11b00d6015c43a80810e920374138843102f2024c18182ef05ea053c3c689710f21053e00a84b5043212c414384df036a030c0684093802e078408d827102f225742268a8f0e9210c43c6863b08362fec0498bba81d313fc42840938616078a02bc0dd0236024c0ba831901d20c0c18b8311029e082c0e284f900ae132c34f414f8e621cbc0d884c10cdd03a606e809300d60c640ba811b04fa08f4074814f038b1b3c3c5414f82360374049806b002e072418c817910ae09f40ba823d01d209c4058814f038a0be41a38903051e31920a7c31905f611240a78c1d17fa120c2408486829f0ffc27d863481d30c640bc8c21029e0e341ef843705f610ac074834708a1053e0a78449183d0bee1c683f0847b046c0bc8319047a1e2c3678be0847b257400b81c910ae046c0bc823d09f2213c1858bff176e13042658666847b046c105c17917c1026e06f809a80af13e442780570a5d078e35087a88393064c0f141b18e5e25bc39841758126037423c817506220d242368a8906f105d606e80930972046c13881790fca1d24218817505de257431d841b0f261e342658c1882eb12d410c828703620f1c2118bc91836306428b88708127005c08d817904160c4c049827d02ea064c0e485a282eb005c10582ef05f605d41898093023603740e2834704fa0be40bc81e1047a1d64481828f06fa00bc5fc82c990f62ac211ec11b02f2082c17d82ef02ea005c1898093038a0d1c13e895d05f20cb416681c903020a3c11e855f12360b2418688dd103d0b263228512851f0dbc147845108560b220e4c1c9050d0cb608d8179182909f608d85788393151c0e4836f0479024e189820b05f60bbc0ba895d023605e40e2802505f2005c06e827d065a23840c98092865b05e40f083e112060cb4372878a865b132c1968bf884fb046c13e431384160bbc4ae811b02f20d2413883130c76106c30e431386920c4a30ec4311821082e105887502360b32105c20b05ea046c13880dd151212c4218855f0a6b23743c9420b84160fc61f882888917127c24e8b9888db11e432584b0880301cc41543f18aa61ad21f0c17909f2305a105c20b0c3a0f8210ecc2118122e1c10e8b9a87c3037417f820b15121bec279855d054a0f82049c54701260722105c2f105fe046c06e820b059a0de6178895d05fe12d449984b1050e107c0da81b106f10f86224811b02f215e460a82c9829e304a105c95d02ea106c16440dd8c4e03740e28875023609c417c843107c2082a189c2ef12ba107422741c585ee189a06ec11b02f2071406e802513220c4a1f3c7a908da1a921d5c3f107ce0faa189c3130fca1422189c11b02f2037401281c5126a09c4485821508620c4c1d6806b01ba046c0b086270226005417983e101f90c4e4ae841f062503760e283ab080203742a08c948803046c0e2862704e20bc44ae8431075621942748179084a18ec4ea8934875701ac08d8627071a00541e4850f1216085411883ab11a624d21d5c0fd075621da0e2c87503890f862158437079e27321abc07300ea1442164c2c907c107164af81c484cb09c43e841c58236195439b81c5005e0a340c681bf04e20784218884504bb05e43418bc9156607a45dd41c5823601ac32a81c506f61cdc31d808108020cc41ab41c58236195439b853506f600bc0218373060609940e28181033606d4422811b02f21a5c608825d09151a5e2d28288838b046c39b88450d06071411486d484cb089c132468382f20c7460845358236195439b863b080220c448585348917122c397465588460c9420f461d90aa23821f0c37306ae1d221cac011002e0f841ca440182f21002202c6d708a10d5e202861d06ae30aa202cc411276309a1abc357186d0f9622c894e84471cbc219822306160fc21c0c271086205e45c081eb0d0d0b4e3db888b0fba0e0444442cd84e202c42188ca704f5088e2188405086507260e68223039109f61f2866e84f709c43c8420b8d2e09f2083cbfb1776041c3518307061620b2083c30906162062035c6c500d60b3429c82cd020e046c13884310742165c13d843f09ea1494232823702820b4c3e8415384e2054c438410782360a340c0819b0416041c0bc8bdc84f70e842ca41078e5e10c447f827b020d168e13885090b4503460688bde859b21d41664487890e053c2b2c5970a3f15943b942cd8d8a0a340c9811b02f2066c0af820b0a3e0c043a68845037e0b3439e451f8416107a189c84517bd0976397851f0861082e144806b062625d20edc25704d634dc0e2406b80d6076c12e84690caa076c29a811b0b6e) (ReplayFast.packedGroup 6 0x21f425882310a8a1e1c06f815f07ba0f6408a86f50f5613f448541478bb6051c32e87d884a300ac0ef424180160a5a0cbc8230a92065a012c179004908f64d1834a81c71564071406f810e083c037423986c2134a00fc01f05d908d606f835711ee1442067c6ad104a033c35480d51469033e41280cf1459087608b821d022908b6006856c84472b6452180c9162905be0b78668843f1ed45af421d825622720c5c18b040108560f58baa828b0514329420b8d7e0eca0ffca6f0fce07b457541fd8d160062045c1d7011507ee44d83ae82c3012c0b041e38826323a0b0c57302c20ff46478410814b029408841cf981212945cd41618096002c0e786c303c605843b041e38c5e10242b941db84d21cca0e7c5730de21f120e4c00b0d850716007825a82ef002c0bb40af840e02ba0d8c00b0955066e0ff81fc82e7002c0b941998e4a044a0c9c7cf09c5063612882db05bd05d62ac85a082c302e4563415b9002071a082c2d50b71040e082810314dd052e48a89928287120c435413590e221ac25e886e82371f9c56f40e5843e286a031c14d00c50286264840e80c7051430b400b80c60e9408d800b01420394149827108610396031879700160a4c0508271026a046c0bc806302b603fc07284e90ebe1cd43c6868705a2050c0a581d1059e0b6414f872d0472140413683830b3e0a8a072c93501ca070c293415b826a002c1498271109218da050c9770141054e1e784628143056c08d816104de028403d819b02a60fe20b0c00b00c6053c005811b00c628340ad826f07f21f8c0cd81491381056e031879700c609bc08d815b0a0e0e7c3ce84dc82b7018c00584dd029f06f4292414980ee0774407406380160a4c1388871023605240058293059a018c08d800b052609c40a48431060a099448c86868293229403141358236002c149826480c7046c005829300c609c4058813508620524653888c8293018c08d827100160a4c058813502f210c4284814f029209ea0a7c27105a5052625e8c20826b046c005829300c625dc1388793020e09c405882710f2212f409a851b0d0d04d62f6868e8103130c20740638236002c149827100c604d2034cd370459018e4bb811b00160a4c13881350016052414281b3038206640c6818100d20a4c08d8577033604cc0a98077010212d41a485330c5a02b422980eb096a31f403982710bde018c0a7836b07620374410414f820e053c1a683031235053e233814e82a71e741cf414f82be2114356414989ba046c005829304e204d62188152820f09c43c640dd8d922624064892680d712fc438406980160a4c08d806b08b209c42848069016209bc26e8b110382064c2bb8a6902660324596406b80d6002c06e829d038206ec0838117051605542a38551008a004436f41078236002c14980dd038206ec13884dd086205e43a8829d051609cc46d8215121618140ad80c1125a198c57d8b25018e2d4a06ec00b0526046c06e819309ba05e43a4827102e903760058293023609c406e817902ea1d2206ec0dd04e2002c14981070e6e0ff40a4806b024604d4403410781ba046c0058293020e09c42188179029d052600582710bf20a4c0a487fc820f09c400582930506048c3c640dd823601ac06e81b10326041c4be828b0a8e15440b0821910fe242c4e541b180d6037431f800b0526046c3a88107026a05e40bac43102e905864f983a30c1904d6005811b0b0609bc26e8161031a06cc0cd860d0269066e03d80570c31041e08d800b052618fc3a8806b01ba0d6c41f81070695060e0d581c6808f011c06487d282eb1b4c60a40dd823605d40bc800b052603741304135943e04d20bac00b052613740cc826108420d920b0c55d07ee20c42a28553058621f206ec0dd029f10841418c108293108415b410787960e8a035c00b052601ac2118459081a09c43c0406b8016046c03581c10376041c14e828b11b6045c10a870c820f046c005829300d6070426e81070516108c2b4410782be1d240bc863b084a03745a88c19064e053c0a4406b80160a4c083806a829f133c266824111010526265814880d7002c149811b029e05e43a482710f1a10c43c984cb00d5053e00582930c7610940e7811b0aba09bc45b84dd0326057c212863b0aee04cc356410788461cda074c941177901a6284827102f201a206ec62b086602d411140d18e4e0acc39c40938f6e0744359406b884a18ec60c406988620f92005c6c502361574034827102f20a3400585e10a82325421880e5037e286a005c28d0336064c005806b00d20c040b78199023605e413880d10a720c9421880dd01260a244b580db0dce06fc29284f501d223fc12e40e982f210c4373826706e22f6c3ca83e7061a1d7a06ec11b001609c4068853908620a340cd8193060205e41448627069216940da86e681a301ac146819b03260c040b7811b10ea05e4138843101a225741c2899f0dcd0346198874908420a0c08340698d8a21d40348509023609c40bc85be812707ec033802f080101a63628068810301ec3ab87b880d30a2431387e5023601a41a4883f010101a614687e50b4a06d40344081850610840bc857917bd01a608d8271086209cc06181790dcd002e035800b04de2384015405780f6319a005c62700ae002c0c981da8017015c034809300d6037419288c10236))) (q (ReplayFast.packedGroup 6 0x14dc2ab836d096e0334437415b82ba1d2413889bf0096017c2ac85570ab6161c2ae81c1053a266c10486290546235446f81ed037605b4139815b0d71057613889bf0096017c2ab855b0b0e157404881c1008a0a740078033041205b41018c8702b905b62c3805f041215642ab827311aa237c4758a6f090607b4359404b8096017c3e5404b9152012c47880d31291012e02585570ab623c40b6841f108a281a0b6c5570ab61574120815703fd012e02f804b039505862ad85590662161c32888ca8097058402f89ab04de012c0f38c4d1331012e02f8161141605b40d9858707ae15642ab804b0d6d05b60b6805f039905b60d9816d02c2017c29f85570e02205c3f1874f04e2098a0b0ca0b00be26ac24d88a902c2145c50784ad13da0d843a4837700be1ecc13780210bfe0bb42d489fd1a3e0f243de88c5009e0e6c3dd41619152126c1098355137e058402f87b3097616b42ff826e82c31354268855d02c109be4b481b3137d084e2ac855b0e9209bc1b089ed13be167425683310ca200e4507839b118a25a41098702850712f415b415d80be057445e88b303ce22e213dc8111029033647684a311b1017e02f828b1151017e066805f0b0e0594141827b11950a0e2ac855b00be0cc414140cd80be1d242ab855b052227d41af80cc8523156c02f87490aae0da41b0842113e10a0e02f87490aae156c141842113c60d9c509428b838626fa13dc651075d09be1b388a8819b1084509405f8aae156c2ae805f04f6070c14581ff11a2224406680d904de23d420f813b08c90a2e02f827b03860a2c44b8291026625ec449429180be0442146c4a30ee50a2e02f828b11a20444064813312090a2e02f80cd01a6044409988cc84f7017c13d89c70a7614dc0dc8b93051626e425184b70ee50a2e2ab855b06de102c4e1427b927a161c45080d30585017e4df855700bd09be2ab855b0aba07fc4664263886202c44ec425d8b06159c18d882704c2123422741298252170212ccb0b052e29920e8c1d10519088e12382e283d725b439341cf8ee6073c4b141d18516127c24e8ba0800f0a5400341cf8916073a0d7c1bb04ed067e16283b480b7016c137418d81161bba0b7c1e903da2db20aec15d03d607b44c5415d92ae07a44ad403f86aa00fa011c023057105661b38748815316c4054413997e2145c5e040a189821d2204ec3ad022d024e05b8834800f097c049889f0ade0af404e86cb04b21494015815d0d4e001c0e581cd035612b437f866d06ee1d2204ec093013a056444f825f1296325429c850b0a8e097204ec093027202740ff8af2813b097c292809d04be14940ac856f057a0aec23880a1008a06340078505035d028612f852502b215bc15e850b0a0a0632049c25f0a4a024c12f85070521024e285809304be227c29282df0086088a049c26304f61e3c14e825902de098c12f82cb0676067c02580a10dc2024c26081d10f3d067e5e28aad176a25540cf85e91a3e2dfc13880510cee02cc57b42639296097c131861105ca0b7c111c691101105be05f816e804b160c012414b8296088a00fc01f17b1022e045802a8587238c4728588815302a41528554816b02d431780b70c3d06660cc820084c701cc03a82630215054e41f834a826b011401982c0813b1fb44f787eb0826054c1ec809c81431a4c26086b2810304d4050808110cd0ade264886e80c7018c33a861285672d5c1dc8b5a855f00e40b942a7816e3272106c20d02d2245a0fec1fd021e1d8a13bc47304ed07f609581fc80930124483411b85e6046a152c0a701850a6e23987a0838b004c0e24177895e05da14bc0c9165509de2b3872107e9092e12586470cbd092e26084c50cc108163368748840719dc05b86a483fb043c31940498092196a0fbc41911d1075e0eb83bb078630c20ebcc2f077a30ea0bdc3070e9105d61b0874881e31b1c21e405989ce149c23b805881cb05e43a48579052d017e16e824080b3139c0ba401f97a22f54577801f149d012602f80590b0213a449a8049086a162429f82ae80b313a402f80590b0210d42c4855d00910166274805f071618e402c844701c9016602c805f09d218e431e838b02f6101202fc4e9054a13a41d9853d0c460164274824511090166274805f03ae03c412b81f70412080c02c89f70a4507de0eb84e90b02162402f81fd03ee0eca0fec2570a7e13a4102829b00b2175c29041d780be13a42c08435071607f42c4853f04ae1b5c15582af122601640eb41fd80be0e2c13b86d70496286a02fc2a7147210ac1ef895300be07f20ebc4e9040a082428c81d707810a9e0058048854718a45374227844e220c28740b5816a1bda14fc13d11290a5e60a8c0506c2295a0d0c47307f618344564017802e00440d042938ace1dfc4b9428f906e100c42f428d9746311c2528c3685172e942518c3884570a9c11540898afa02242f34289884e0e62143c1ed0426145c0264285875a0cc205dc0bb076109f602584d484e723f447d858884df010401d426d896612dc1e686d084d704c444e42698ace10820ffc2710c510416082846282370fcc19b4047808e07fc08d41618ad6058414b4265884e1122130c4730ace1d1212ecc73001e1f8c23842318a8a08c4648425b97222e2c5258b8d119e2de2118c5450f0e037c1ed85530a9e152c2ad84170dbe) (q (ReplayFast.packedGroup 6 0x5ce53181591851056e0b0815b192a1514160415b82c20a540b088e9082e252c45787ff0ac6081207cc0f90cf905260b282ca826f01dc64b41258aa2151c25983cd0b490426077826e820f14c4133852d03c503e60a480f681c704ac07b40cf967631142148c3e813b28c458382871615023e5188b0b02ea2c02029ca5f0852298a021c0ef04a900260048160806b020c5774009852a2bcc0ad8009001602d2004c15708ca014c0ab811100120ccc0ad8137006a22ac1718223052a070c0478c8f0796108407c8377013a24aa01ac157022224bc09c80430266002419980e3005e033c092815b084200bc088803505760a7c03a83cb12560dda01ac02f19563444033822f006a071a071c1390086002c004815b03ae038c0848107032e061405b896d02e504960ab8111125e04e40218133026e0024199824705ae1a443748109005d010e0048333052a23a40fb88af00860a74033892b04b903e66848375105203e426d812480a70ccc0ab89eb04be0b94692817700a6175c6494177866600240ab811113d6097c692817704f6019c03a8cab026e221a0bbc1370925056e0bb87e90016056a0bbc465027605da0becb5716be05d4521417782fa052c14e833302ed05f62098c8f02ed056e0ab815a82ef1fa4005815a82df2aa45e081ed16f9031e5798b21018e2d2a053c1770e1e11cc2b3832906360cbc191830512c205f40b683050ace1c8441382290356006405380ab13ce252c13081bb036e05bc1a586db057e011c0af8063063a087c496861a82df057c16a816f0c2905f62c2871482ef0c14387832902fa279c16e84730ace05dc0b642dd921200920bbc17d06360cbc413854d13ce159c18d832306961c8406f85c902ed05f62b3832906360cbc191847b003205f4055873e82fb11cc2b3817d0e2905be3e9817502dd0b6e52c8175180d03ce0798212828f0c9c141814685ab26940ba877a8307063c0c142d3819a1dca167c14307ed09a6210826919290b36098844a8597050c05242c586aa0c3a0cdc355033506661aa819885870d5419f42bd86aa0d0a13ec35504f90ac61ac87488547101c3a4428786d21d22141c4cb0e9109c621383e281fb109c07e426f88721db212ac43b0ed9065621b876c81e703cc3b640ef81de1db2094c3bf0251016e0ca805a8473009c14340078016001a0bec00d02f9067e251819e842b0bfc15141e388de240446e416f83c605bc54d81e7154505be0b7821484170c243a440498092254a101c71d04dd07a6160841c83c72db454881e916e9056e138815a83af09c4101419f84e208e20cdc27109a5066613884d6832f09c4366417384e21ea2084c271021219cc43540ed81da1db20a1c3d90ed904f627981fe81f725b433c40f580ea160c0cf40b1918e1db2052c42b0ed901564f0876c80871d242c28157013a266c0b9403d8bf60ee40eb4009832e00240f1803d04a63494348823b126e0a5413883a1056214d201ec157068200241298d2502ae23bc4cd8043052203d42758255125e124c3b6813d0079010e0ab82531a4a266c07d8139094e01f4117819b0665002649b82950be609c40ab879704a6002407d820b1a4a066402a89eb027a010c222874b00f9010e49b829513d610fc477876d0c42010c62e881880871db422e842c801327ac49b81bb03821e5c0ab82531a4a029414a800902ae010c38c8c8f06aa055c1b784b504e221ac43780b102860a0c4384143828624940638b2c8327004c4d4417388ca052c1aa8d51002a064a08dc947038e046c0b9420b8396045a01cc331007208b4278820a8497092c3a4429b86b61d2212ec4190e9200440c9c5cf06b503c62778473053625cc078825d0b8e22b2025c04b03250abe02582ae8573012c19a42b7809617d2113c04b044d08f6025823c8547012c1ca42978096216a0bec04b02f905ce02581728523012c4dd4177809605da145c04b10f909ee02585e08363012c0d84273809617c2137c04b0b35098e025871a8483012c62b4171809605c211dc04b0475084e02584428413012c4ee41ff809626320e6c04b074d072e025858e82db012c2aa416184e21dda0aec04b116d056e38580b30cb1050e57f8ae916062b944c08b108273012c2c4410d809604340b9409d809616240ab809c819b13143a4408180962652035c30b0e91017e453804b8096056c066805f0aae156c2c3852301020ff442284631246010c035855906e60f2c03e816d028501ae025815b019a0db41f7805f0b0e148404085570ab601ac321827b037604e44e3415b82ba0334025853b0a6e056c0dd84b282bb1d24040815d13720d744e3415d8e9202040b089b706c6271a040c0cd00be161c29080cd0096156429d85370aae072c0ae8a13138606ec259808082bb057402541cb8aae156c21080cd0096156429d85370aae284c22c84b30376270a0b6c0cd0a7614dc318415b819a017c2c385230ab2155c22c8a0a819b012c4df81c102b6012c066805f0b0e149c0aec5590aae26fc29d83710a6e0dbc1c381438102282a066c0cd0f5e284c0a189bf00be156429d85370aae161c293815d096e02020aec1bb0095050e066815b04e2012c1b68a0713be25a42ac85570ab60fa4241884c819b155c1388559019a23ac0ae814311a905762c38272819b161c139804b137e06ec0ad82710a76) (ReplayFast.packedGroup 6 0xfa00bc00700062c04010801d15de00bc00b85b9076e0f3406f8057161a2b6457c85170111005e0b0802f003a2bbc5188003160200042ba806d06d62bf430485a70b56177c66e8499006a005c57381b3025e120c5714017803a2bbc51886090b52347c0018b01078a2c1400588f30346127c0e38b0d06a6005c0f28607039629ba01ac00316020074577800b11e6066c13e84830a2a145c5718103161a2b9c1e68353137a0adc00b8aed03aa1432017c01d15de28c40018b010002126c016836b15fa18242d385ab19ba12640cd848315c606cc573820f035100b610b816080070074577833d005a000c047402d804200745778001037607040138ae715c6083c251890d0bba17f425d827d0a2a145c58682bd076e0efc2878137161100860b08001004206ec5858ae7004e07c4016828d160100b60b08021004e07c400081bb15ce0704571816716160f1449f8b0515fa120c175802d006a175424b8495058a06241cd881b03ca00ba01ac1610042009c0f8800103762b9c0e08ae302ce2c2c00e85b5161a0f340d28af90466042c2dd4027800206ec57381c115c6059c00e8aef041e2c2c14e8a6f006a07b42de8b0d00461f0c461849b12422c02011c02703da17544ac84950bd606241418d0c804305840038a3100421064585808f02b22bf417789f30b9a1b6c5848057161a164457c40218046058200ec1610002070c00e80210047027410b8104804305840038001003a25e40e18a31161601b420c808f02b2059457e82ef0b9a0cc40c3807b00ea13a44e2401d82c2001c00081b715ce06f457180210b4e337400e8167038628c44798023018a030c09d8cf90232004c5848af90e46086c02883bb034e15d403680a9160a126c23e4023800206dc57381bd15c600842d38cdd02ce070c0d28af9029602540494021800e007400081c3146206f457180211616349c011808f007f2bf42e6807901be03140a5401d800e00040db8ae7037a2b8c0e18a3100fe021456c80c701be1be404987ab15862be456686af013e17642e180bc800705841bd841700da2c2c1bb8b01146208dc043800315ce071c10784a300de0ee458282f110260ea40d4801d007d000e5858b010006021c00081b315c6008469385a70bbe04bc081849b04fa0bb428b8cc2820700040d9810315c504be00081b315c62c2c0cd849b020707246268d29041a2bb2036c05900da2bbc23f8b0b146204bc580808f0006066c24d849d0205000e04380010c0212ec66e85ad1a4e000c01088c315c606cc573412f82c228c40008b0b0aea04bc0ac816515fa2c142b18721060a12b405f8b0d09b62bb2097c05900da2bbc23f8b0b14620dac57e86090b5612640cd81990936145c081c5091619014658380e100a101b60b08b0b000201b42b381030252070c51881590e422bf2094c1b70001040e036800101af05842b381b7037a0c142e5858b02420dac1a4857a80db11fc585800101ae036451881b7037a2b9c571802102ce040c0908c61161a127c036819a8243001c1cb4103800206dc57381bd15c6059c01081e5049206242e884bb0336067c24f8b01105e2c3206cc1c30001035e00081c3020503560b081c1035d034e0b081b7037a09da04dc0070135032e07782a8818f001c04a87128127001c301405181b2035c56c404d800e1aec35e404588ca02940228165180900c60008c1503860a740188bc7156208e45c24045982a0ac40ba8bf902c6295a014c3ad027100060008a5300522c8457980d301c22d2a014c843000300040638161000e002c5798001169600a438285390126053439e402982c200a420b8704805300045a58beb01aa2bca000c1610122000429c80e1008a1ffc5908af300222f8c0658beb082a00a45f28269069d00a61588bee8003001c048815f01be1be4386871701fe1eac098812f16422cdc5f68bdd00020a7457980cb17d6058c1b78be317ca0ba41df82c30af217dc14c8120800305840488aa90002006c0148027008a2f8c5be837106da06d45f7844f17ca0a345c94001800e2aa4386812f17ba04c45f680df01221be43d58b370232057c07f8129172606d40dc8bef16fa2f044a1816f00a208e41088001009a16bc5f88bb10a2a136411a84ad11ae15fa094c16118ca001c38b8b210e1a04bc5ee821b01be024437c87ab166e027c0988bed02c62f8c0ab8b7d037e00c44a1836f02522f920abc24d05ce0ba43d18be48293174c0a440e3800e1cf2067c97902c100262e681650696004417c8c7301c60292003c161052a058400388e907fa1df406781570c9e05840678009106a23a41fe868c8207023c5858a310ac6056457e410182061dec15881010ef1055e0b881570ede05840b9817111d20ff44d0843f088203bc0c8826e82e7001c0b987db0e5505ce0678760823f047c0e2417182220b94129813302e214a4374417182c20b84172822502e207dc0ae8d110221001e0b0800702c2002c38481730ee613dc14a850917e105ce4f3816082e3058406788e900121072049c0930e0d01b630084bb19ba16b40d3806d1a4d033e0b08295019d029e0b08059014d033e0b089e711d2033c20b823f000e2bcc0b882d317dd05c638480b30cad038e0b2834b00a60054071415b8a9e05c2067c161052a056a029c0cf02e605dc0ac8053147d05de61284291671)))) (q (q (ReplayFast.packedGroup 6 0x51a013c08303e50076028816105921b6434a401b8002005400c8051002e00b423080850206055c004816502de0a6c03481bb0386070463984b5096e00441e4854f0512006c0b08044803701440228bbf17122f340f3815e8033000400b801502a20214081801902ca0a6c06181bb096a12dc2d2815a8033005c016801508c2021408180430036006463980528037000400a81ff010a005c004810f01d60ec4279824f111e14145068525029e06dc01d8570802f0054042810302ae002400b87f5066209040308039027d005e042801502ae002408183310036005c014401b8036021400a81570206002411687f5005a058c0a88ca3003a02fc0ee8221023500760008085002a055c0048103066208b40a88ca304f600b40e68163025a11840a0801d036e048411381f4803b08b400583310fea1bfc18183fd003a010c017401d81fa179404088368037021400a81570012040c00d82850229006e09c8115002f090c0124015802a00b406f841d002e026c020819b0581005e013802d002a00ac20e80df035e002c004808502c617143dd871d0c1a0fcc0b5801702620074307844b032a03bc09c826300d2062c2794017805a037c00a802b083a0fcc3dd802701fe0294000802d01be06bc0b1816b0c1a002438e87bb0b8a0384042849b0a1e21fc10c84b50b26080c0db801b006e011c00b8841050604ea023c25b008e2cac53380c9161d011e01f8abd17a608e461d403f82ea298a013c02d002a107406f84fd0132009c016841d01be01040cd81e880570054016815d083a037c0428093013200ac020803f016101060d1829d036a0a6a01fc00b076a0ec40258288805700b406f801502ba009e0b1860d01c900666838052802b005400c8093004e13ac14882570dc5009e01680df0132024c00a8019035e0ff40a0850f004e0dac1a4845f0016023c38387db0f5a016c0c6402780020ff404284b1096a153c23c81bb07260ddc052830308be179404740198056090200ac015003200ac13d4019800200b4037815d01be026401f81af07fa02140a081730a1e009c22d8047008221fc259836b06de06cc0d58671003101062c9805d064201041bb83b109520dfc0e3818100ce01340ed83d500da03ea026c00b0099019e005827f009b01343558708808f1104076403f800200ac005808508f2098c1a483868057000406f81af010a15240128ccd0d320bdc25b81bb0a05005600080df035e021400a854d004a333410a8698802b00ac00a800d002600b406f83fd0282024c04c86ef01da019c023402b805a037c1fe8141007e153c23c802b0726026402380a500cf110422d40478016023c38387db0f5900fe01680e1001201bc1fe8085027200fc00780110082019c181836b102600dc27284b1096e06a406d84f3143200ac0d883d100160fac023812f0d120a843354067807e0104016806f010a004400780e10016037c015839304f205b404c827104aa043c046803a807f00b409c80e1001201bc042896b0256043c0cb814d007e1494015806706ee028c48481c7011b060400580dd03d61baa033c00b04c60ce201fc4f300130004016808508e60c1400480c7063e067401a80df0342161401f896b00ce04ac0a640678002067402c80d7030625942708018807f02ac4b5400980b200b42398085028a118401f8179001221fa01fc001005a02140a28157033e161406a80d3025a0c1423983fd02a2055408f80670dbe06640d680bf0b1600fc0658303011a06e2033c00109da035406983050022019c4b580ef031e162c0d28303017e06e6023862507d61a720c7c00109da03540d9848f031e05940d3c0dd0ea6002c1e981ef07d9067e0cf8319034d047e0008145010a055c08f830503c2055406a80d3025a05042c281b9031e0a6c0d9808d005d06e60008585023e0c140f0800b01aa034c04282b70332162c488802f808e057c168802e828b0004182800b08e601640168085006a037c0d08585005608f443f406d93a601b2013c0270f0a274c342413b96162cac064871e811f023c037883481c7038c09d8144836b059430680f780a60952050c0a100d625ba049c137012502b603c80f6815702b4055816c831f02142e541778312073a08fc18f023d05be042847a82c304bc035816e8227044c39282010055051e0bb8c28800f001c0a340f5800e03d2078c0f102c106be00386f88353001c10e4025800e00920d3c71502c1069613b81608347001c0fe4063800e018a0d0c1a102c1039600380e4833f0a4c0b0419b82c2001c118419984c205820cbc00711390646003871080af001c02b4189800e15e2068c00701a1061e003832682f3001c3b14173800e318a0b8c8ad02c105be003872e82bf001c18e41578f0e05820a6c0070e1904ee0038640826f001c2db40df800e037a097c007086504160038388820719340b040c783e20582061c0070a5502f6003887281531c3c0b0409f800e1bf204eca8902c102562488160811f10640b0408999220582043c57502c102162b3816080df105c0b0406d800e1f02028c00702f100fe00382c6806b001c0af402f800e19ea013c0070e81008620a8160803b001c13540178882217a001cb0b02c2008400080031602005c0e0802706da2b8c1b789e515fa2514241828f160d005e003800316020084518801702b2) (q (ReplayFast.packedGroup 6 0x2400886b1000a0b0404280010b06017c1578095000e0a7406c82070656084c00988270ffe01cc0ee80230006006c06280af01e60a24159800f093634044ac87c30689001e00a800500220b0400480850d6200042c1805f055e008400c8157012a000c0be81870392001c0318185171d006e00a800500220b0400480850d6200042c1805f055e0cac04a8019040e0084001807b00ea048410987ff13ae004c0be81dd0045005600280110582002404286b10002160c02f832b0112025410380210b9a01d409088270ffe09cc08d40118012025404280050002160c160801105de0054390832f104e09ca00ac009012a001416080110b9a01d43ff80030e3a03040a54011800a0b0401080190012021404a81570936000c00085830532004414e87f1006e182c00a817d03ca072c0c980650b2601fc1218187000e030404e8b2b09ea047416c8cc3186e2e3c00f81690772074a008c005058200640048085012a055c00180010b060044411871d004a006a008c0110052009c0048095017e0692008c0050582002404280010b060434247801080530014160802700320024042809502ae000c0d280a702522014007806302f9009e010813d000100960048085000a00042c180330412002400785a480470064004808502ae025400380268043008401180590012021404a8003000a0004160823b0e3a171401280290a4a1414283815300fa025c019800f098d00a600480950032000428e8129096a236c07c8148804b00240108023012a016400282c10e3a0304001852701b2052a011c00b0002081c024402180320014000802100be0b04274824513ad008600c8001004208ec4b0401980060444004808502ae00040128191000603ac00c8023024900960018111000a0b0400480850112000407580190aa204cc001860d096e008e007814a803300240428001000600142c182c1136a0822004c0030056006406c802501c6006401c8009053a00a41a88003005e2cf45a38b571516003c011402f80062d7a011cb43041e059c0118742805300e400c800500ea04d2012c019000600046358025006600a40378c6f011209d4045854301b204dc02b8009001e07640bf811300ee07e412840298032000c4cd4025800a0d3403781e8804300141604019800600040a58cf9054a04cc155400d8036000e0028001005200640108003021203bc08240038052000400c806f0042009400180df06a20b34006819109fa1dcc42080cd04b100a600283f7004200d2012c0390122005e09a80058002160c2a285530152055c044806f002e000c01a8297017a039c0a68004802f009400b81430a8a055c132808900de0f7405485530002160c0028165051602b407b4025802e15140ab81910295005e2a2808900de0a7408b80170a8a02240378025001e166403b807901b2042c288814302ae099400085830aa60a2c1ed802f072200f408c854f015200241fa829d04962e3c0148ba317b2074415a4017804a01e42a2808900de02a40a183db005e0e440ab80010b06154c145829d07a2072408080db085e005c05986c8805f0f6c0a180a9051202ea012c545011201bc14e811712a2154c04f80008037038c0be400d988a00fc61a400180a200ec22a80010006062406f809900720d4400d800d08820154095814d01c9006e001851f05fa0b3a006c045180e30740b182b117f90006000800d012a10fc0c48564801b0004037803b00a2062422b40018032003402880010a96153c2a983f307b6062400d800f0dbe0a5c0188c148003010401281890936002c00c800d00a2010c06c829d0012003c000802f096a00c414e80330ffe01cc03a80f50572286c287402580320034005803b08aa0594012823d00ea01e406281e90ffe052a020c019001a002c02083c5069e009415b404180a20b0402081890085011616d8c1c8087301460a817514ad010602880d90ffe003c03980750216143c0bb403b819e1dba01cc06f003100ae0108468805309945b18879002d009e4028062803b05ec151899c80330fdc2a28088802f110440e400181aa000200ac0f1000100460b88000801f06ec000400d810e0002004c1c1000100161bb829a8007001401a808502ae002c05a8002800b0004004802d010a126c00a81570206005c00c89a70f2e007414e81bb038607046398201002209b42a7800502ca247425a400580020a7408a8c73001e070c0e082010456036c00681bb0f2e269c230815502a204b407f80a501fa075444783b700520f3401c8027171e00ac5cf8ab9000a2f3a013c0270eaa0ac41ce4039805e00c65fc82b1180900a600081c1038606ec14e80290062305a017cb9b156a2e1c0028bca805300a4015c75502f6082c41b40299856009e0148759124e049c5e68ab7173e009c5c4402985061dac4b3875c803b00640168085002a040c2308017025a0ff414d816501ee043c04281030536059400e8043134e055c0d3401d80a200a400dcbf914ae056460a4019800200b404280150206118400b812d0016002400c80510036009400e829b047a0f3403d81df01ee04e4087802907622fe427982c9029e1a54074815914ad00a61d880dd01a10076000801b002a006400b8151005a1184042810302ae002414e81bb0386070463983b1001e003400881e10dbe153c05280fd003a) (ReplayFast.packedGroup 3 0x722003c059000b072400280b70005001600586c30eea000c3ed8281020e1caa001c7610003002404a800100f2054c0018019001202140ab80950019000e00080710012025400b40018012021404a800500220b0400387ff00e60a7406c86b10002160c02f82af0656081c01080030426004c0ee8023002a003c59e40158042002400886b1000a0b0404280010b06017c1578095000e0a7406c82070656084c00987ff00e607740118003168d003e010800900221ac400282c1010a00042c1805f055e0254003829d01b2081c195821300261ffc03981dd00460e6c0018299001e16cc2f1804f041a2a0a007c0150042))) (q (ReplayFast.packedGroup 2 0x441a401580021da2009c0010ecd0046000867e801f0004394400d801a000c004c06b00110036000800d03921d84007801d0c91003e0008761039202e41518a26801b001450d80d902d609ea005c00b000e1dc2005c00309360284005800d06060022006c0051436036427481fa80171d541868009854e) (q (ReplayFast.packedGroup 1 0x1600381c90012001401683fd0ef90016004800d000a021404483fd0392004c3cb8123002206144b6800e8013002400580148013002c00487888003) (ReplayFast.packedGroup 0 0xc00480050392001c063802d07fa1df40004009855a0722003c00b0ee5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21800 : (runProg 6 (evenMask 217) (s21800,get4 s21800 0) p21800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u3 := (R (R (R (R Z4333 u27 27) u43 43) u91 91) u107 107)
  have u67 := (R (R (R (R Z4334 u27 27) u43 43) u91 91) u107 107)
  have u5 := (R (R (R (R Z4335 u27 27) u43 43) u91 91) u107 107)
  have u69 := (R (R (R (R Z4336 u27 27) u43 43) u91 91) u107 107)
  have u12 := (R (R (R (R (R Z4804 u27 27) u43 43) u76 76) u91 91) u107 107)
  have u53 := (R (R (R (R (R Z5477 u27 27) u43 43) u91 91) u107 107) u117 117)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),Z6664,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2254,Z7775,Z2254,Z2254⟩,Z3793⟩,⟨⟨(R u7 Z335 7),Z5840,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6930 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2563,(R (R (R (R Z5213 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨Z653,(R Z6168 u74 74),Z653,Z653⟩,⟨Z1706,(R (R (R Z7153 u40 40) u74 74) u104 104),Z1706,Z1706⟩,(R u63 (R u53 Z2839 53) 63),Z5379⟩,⟨⟨Z864,Z6440,Z864,Z864⟩,⟨(R u53 Z1874 53),Z7531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5488 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5723 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),Z6717,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7796 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z4941⟩,⟨⟨(R u1 Z404 1),(R Z5990 u28 28),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6983,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2621,Z5270⟩,⟨⟨(R u7 Z716 7),Z6232,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R (R (R Z7252 u28 28) u40 40) u104 104),Z1751,Z1751⟩,(R (R Z2926 u116 116) u128 128),Z5409⟩,⟨⟨Z915,Z6492,Z915,Z915⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z7613 u40 40) u104 104),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3322,(R (R Z5542 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5765,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1203 u20 20),(R Z6783 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2404 63),(R (R (R Z7844 u40 40) u104 104) u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R Z4982 u43 43) u107 107)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6068,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z7043 u28 28) u74 74),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,Z2669,(R (R Z5317 u27 27) u91 91)⟩,⟨⟨Z758,Z6316,Z758,Z758⟩,⟨(R Z1788 u3 3),Z7417,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u121 Z2954 121),(R (R Z5436 u27 27) u91 91)⟩,⟨⟨(R u84 Z1010 84),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425,(R (R Z5608 u43 43) u107 107)⟩⟩,⟨⟨⟨Z293,(R (R Z5797 u43 43) u107 107),Z293,Z293⟩,⟨(R u84 Z1227 84),(R (R Z6874 u40 40) u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2487,Z5044⟩,⟨⟨(R Z621 u5 5),(R Z6128 u74 74),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7084 u74 74),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),Z5356⟩,⟨⟨(R Z809 u76 76),Z6368,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1828,(R (R Z7482 u40 40) u104 104),Z1828,Z1828⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R (R Z5464 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z6612 u40 40) u104 104),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2128 121),(R Z7740 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3519,Z5653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5699,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1128 u94 94),(R (R Z6680 u40 40) u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2258 12),(R Z7780 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3823⟩,⟨⟨(R u7 Z342 7),Z5855,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1337 u74 74) u94 94),Z6939,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z5225⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6180,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1724,(R (R (R Z7164 u40 40) u74 74) u104 104),Z1724,Z1724⟩,(R (R Z2872 u117 117) u127 127),(R (R Z5387 u43 43) u107 107)⟩,⟨⟨(R Z887 u20 20),Z6448,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1898,(R (R Z7541 u40 40) u104 104),Z1898,Z1898⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5494 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5736,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),(R Z6731 u74 74),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R (R Z7809 u40 40) u104 104),Z2310,Z2310⟩,Z4950⟩,⟨⟨(R u65 Z428 65),(R (R Z6010 u40 40) u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u94 94),(R (R (R Z6996 u28 28) u40 40) u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2655,(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),Z6260,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R (R Z7278 u40 40) u104 104),Z1755,Z1755⟩,(R u57 Z2939 57),(R (R Z5421 u27 27) u91 91)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u27 27),Z6512,(R (R (R Z942 u3 3) u20 20) u27 27),(R (R (R Z942 u3 3) u20 20) u27 27)⟩,⟨Z1957,Z7634,Z1957,Z1957⟩,Z3352,Z5549⟩⟩,⟨⟨⟨Z265,Z5772,Z265,Z265⟩,⟨(R u84 Z1209 84),Z6795,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7849 u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z5006⟩,⟨⟨(R u12 Z548 12),Z6092,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7060 u74 74),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2677,(R (R Z5322 u27 27) u91 91)⟩,⟨⟨Z774,(R (R Z6330 u40 40) u104 104),Z774,Z774⟩,⟨Z1794,(R Z7444 u28 28),Z1794,Z1794⟩,(R u121 Z2958 121),(R (R (R (R Z5445 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z6564 u28 28) u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2019 71),Z7701,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3446,Z5614⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5804 u43 43) u107 107),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1242 57),(R Z6883 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z5197⟩,⟨⟨Z629,(R Z6136 u74 74),Z629,Z629⟩,⟨(R u1 Z1663 1),(R (R Z7105 u74 74) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2812 126),Z5363⟩,⟨⟨(R u1 Z817 1),(R (R Z6382 u40 40) u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z7502 u28 28),Z1838,Z1838⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z5468 u27 27) u91 91)⟩,⟨⟨Z1079,Z6628,Z1079,Z1079⟩,⟨Z2151,(R Z7755 u28 28),Z2151,Z2151⟩,Z3546,(R (R Z5663 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5709,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R (R Z6688 u40 40) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2262 12),(R (R Z7787 u40 40) u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z4921⟩,⟨⟨(R u71 Z365 71),(R Z5958 u74 74),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1433,Z6952,Z1433,Z1433⟩,(R Z2607 u116 116),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z6196 u28 28),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1739,(R (R Z7172 u74 74) u116 116),Z1739,Z1739⟩,(R Z2876 u127 127),Z5392⟩,⟨⟨Z899,Z6460,Z899,Z899⟩,⟨(R Z1919 u69 69),(R Z7564 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u63 Z3231 63),(R (R Z5501 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5745,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z6743 u40 40) u74 74) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7822,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R (R Z4958 u27 27) u91 91)⟩,⟨⟨Z446,Z6044,Z446,Z446⟩,⟨Z1553,(R (R Z7004 u40 40) u104 104),Z1553,Z1553⟩,(R Z2660 u116 116),Z5298⟩,⟨⟨(R u71 Z740 71),(R (R Z6276 u40 40) u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1759,Z7299,Z1759,Z1759⟩,(R u57 Z2946 57),(R (R Z5426 u27 27) u91 91)⟩,⟨⟨(R u84 Z997 84),(R Z6528 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z7647 u28 28) u40 40) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3373,Z5561⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5781,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1217,(R Z6839 u28 28),Z1217,Z1217⟩,(R (R Z2452 u107 107) u127 127),Z5019⟩,⟨⟨(R u12 Z555 12),(R Z6110 u74 74),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7072 u28 28) u74 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2689 u20 20),Z5334⟩,⟨⟨Z788,(R Z6344 u116 116),Z788,Z788⟩,⟨(R (R Z1816 u67 67) u107 107),Z7457,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2962 121),(R (R Z5452 u27 27) u91 91)⟩,⟨⟨(R u53 Z1032 53),Z6580,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,(R (R Z7713 u40 40) u104 104),Z2083,Z2083⟩,Z3496,(R (R Z5623 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5814 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R (R Z6899 u74 74) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 (R u53 Z2518 53) 57),Z5201⟩,⟨⟨Z641,(R (R (R Z6150 u40 40) u74 74) u104 104),Z641,Z641⟩,⟨(R u65 Z1692 65),(R (R Z7128 u28 28) u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2818 126),Z5367⟩,⟨⟨(R u65 Z845 65),Z6404,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1859,(R Z7510 u116 116),Z1859,Z1859⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z5475 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6638,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z7762 u28 28) u40 40) u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3613,Z5670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5715,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1145 7),(R Z6712 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2285,(R Z7792 u116 116),Z2285,Z2285⟩,Z4931⟩,⟨⟨Z387,Z5972,Z387,Z387⟩,⟨Z1447,Z6973,Z1447,Z1447⟩,(R Z2612 u116 116),Z5261⟩,⟨⟨Z705,Z6212,Z705,Z705⟩,⟨Z1744,Z7203,Z1744,Z1744⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5398⟩,⟨⟨(R u84 Z904 84),(R (R Z6474 u40 40) u104 104),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7598,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5518⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5756 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,(R (R Z6759 u40 40) u104 104),Z1184,Z1184⟩,⟨(R Z2344 u110 110),(R (R Z7826 u40 40) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R Z4970 u43 43) u107 107)⟩,⟨⟨Z459,Z6054,Z459,Z459⟩,⟨(R Z1574 u27 27),(R Z7014 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2664 u116 116),Z5310⟩,⟨⟨(R u71 Z748 71),Z6304,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R (R Z7372 u40 40) u104 104),Z1763,Z1763⟩,(R u121 Z2950 121),(R (R Z5432 u27 27) u91 91)⟩,⟨⟨(R u84 Z1002 84),(R Z6542 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),Z7653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3382,Z5578⟩⟩,⟨⟨⟨Z289,(R (R Z5791 u43 43) u107 107),Z289,Z289⟩,⟨Z1223,Z6853,Z1223,Z1223⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R u12 Z564 12),(R Z6118 u74 74),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1638,(R (R (R Z7077 u40 40) u74 74) u104 104),Z1638,Z1638⟩,(R u53 Z2731 53),Z5352⟩,⟨⟨Z804,Z6356,Z804,Z804⟩,⟨Z1821,(R Z7472 u116 116),Z1821,Z1821⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5458 u27 27) u91 91)⟩,⟨⟨Z1060,Z6598,Z1060,Z1060⟩,⟨(R u121 Z2115 121),(R (R (R Z7725 u40 40) u104 104) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503,Z5635⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5826,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u91 91),(R (R Z6912 u40 40) u104 104),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u121 Z2547 121),(R (R Z5208 u27 27) u91 91)⟩,⟨⟨(R Z649 u69 69),(R Z6160 u74 74),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1700 65),(R (R (R Z7140 u40 40) u74 74) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 (R u53 Z2827 53) 63),Z5374⟩,⟨⟨(R u65 Z853 65),Z6422,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u116 116),Z7519,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z5481 u27 27) u91 91)⟩,⟨⟨Z1112,Z6650,Z1112,Z1112⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7771 u40 40) u104 104),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3645,(R (R Z5675 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5693,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),(R Z6668 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u12 Z2255 12),Z7776,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3795⟩,⟨⟨(R u7 Z337 7),Z5841,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6934,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2576,(R (R Z5214 u27 27) u91 91)⟩,⟨⟨Z654,Z6172,Z654,Z654⟩,⟨Z1712,(R (R Z7156 u74 74) u116 116),Z1712,Z1712⟩,(R u63 (R u53 Z2840 53) 63),Z5380⟩,⟨⟨Z873,(R Z6442 u116 116),Z873,Z873⟩,⟨(R u53 Z1879 53),Z7532,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5489 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5727,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),Z6719,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7798 u40 40) u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z4942⟩,⟨⟨(R u1 Z405 1),(R Z5992 u28 28),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6985,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2623,Z5271⟩,⟨⟨(R u7 Z719 7),Z6236,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R Z7253 u28 28),Z1752,Z1752⟩,(R (R Z2928 u104 104) u128 128),Z5415⟩,⟨⟨Z917,(R Z6496 u28 28),Z917,Z917⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z7625 u40 40) u104 104) u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3325,Z5544⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5766,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1205 u20 20),(R (R Z6788 u40 40) u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u63 Z2409 63),(R (R Z7845 u40 40) u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z4985⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z6080,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z7048 u40 40) u74 74) u104 104),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2671,(R (R (R (R Z5318 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨(R u12 Z764 12),Z6320,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R Z7418 u40 40) u104 104),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R u121 Z2955 121),(R (R Z5437 u27 27) u91 91)⟩,⟨⟨(R u84 Z1013 84),(R Z6554 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),(R Z7693 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427,Z5609⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5799 u43 43) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1228,(R (R Z6875 u40 40) u104 104),Z1228,Z1228⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z5045⟩,⟨⟨(R Z623 u5 5),(R (R Z6130 u28 28) u74 74),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z7090 u40 40) u74 74) u104 104),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),Z5358⟩,⟨⟨(R Z810 u76 76),Z6372,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1832,(R Z7486 u116 116),Z1832,Z1832⟩,(R u57 Z3020 57),(R (R Z5465 u27 27) u91 91)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6614,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2131 u107 107),(R (R (R Z7743 u28 28) u40 40) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3521,(R (R Z5654 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5700,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1129,(R (R (R Z6682 u40 40) u104 104) u116 116),Z1129,Z1129⟩,⟨Z2259,Z7781,Z2259,Z2259⟩,Z3854⟩,⟨⟨(R u71 Z361 71),Z5860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z6941 u40 40) u104 104),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z5237⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6184,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1726,(R (R (R (R Z7165 u40 40) u74 74) u104 104) u116 116),Z1726,Z1726⟩,(R (R Z2873 u117 117) u127 127),(R (R Z5388 u43 43) u107 107)⟩,⟨⟨(R u84 Z891 84),Z6450,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1899,Z7549,Z1899,Z1899⟩,(R u63 Z3228 63),(R (R Z5496 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1169 71),(R Z6732 u74 74),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2313,(R (R (R Z7810 u40 40) u104 104) u116 116),Z2313,Z2313⟩,(R (R Z4952 u27 27) u91 91)⟩,⟨⟨(R u65 Z430 65),(R (R Z6012 u40 40) u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u94 94),(R Z6997 u28 28),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2657,Z5287⟩,⟨⟨(R u71 Z733 71),Z6264,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R (R (R Z7285 u40 40) u104 104) u116 116),Z1756,Z1756⟩,(R u57 Z2940 57),(R (R (R (R Z5422 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨(R u84 Z947 84),(R (R Z6514 u40 40) u104 104),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1960,Z7636,Z1960,Z1960⟩,Z3357,(R (R Z5551 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,Z5776,Z267,Z267⟩,⟨Z1212,Z6803,Z1212,Z1212⟩,⟨(R Z2449 u107 107),(R Z7851 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z5007⟩,⟨⟨(R u12 Z550 12),Z6100,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1606,(R Z7061 u74 74),Z1606,Z1606⟩,Z2678,(R (R Z5324 u27 27) u91 91)⟩,⟨⟨(R u12 Z775 12),(R (R Z6332 u40 40) u104 104),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R (R Z7448 u28 28) u40 40) u104 104),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u121 Z2959 121),(R (R Z5446 u27 27) u91 91)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6568 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z7703 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3447,Z5615⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5805 u43 43) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1245 57),(R Z6892 u74 74),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2509 57),Z5198⟩,⟨⟨Z631,(R Z6138 u74 74),Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z7107 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2813 126),(R (R Z5364 u43 43) u107 107)⟩,⟨⟨(R u1 Z823 1),Z6392,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,Z7503,Z1846,Z1846⟩,Z3071,(R (R Z5470 u27 27) u91 91)⟩,⟨⟨Z1082,Z6632,Z1082,Z1082⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z7759 u28 28) u40 40) u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3547,Z5664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),(R Z6694 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2279,(R (R Z7788 u40 40) u104 104),Z2279,Z2279⟩,Z4924⟩,⟨⟨(R u71 Z366 71),Z5962,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1435 84),Z6955,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2608 u116 116),Z5256⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6200,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1740,(R Z7192 u28 28),Z1740,Z1740⟩,(R (R Z2877 u117 117) u127 127),Z5394⟩,⟨⟨(R u84 Z901 84),Z6464,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z7592 u28 28) u40 40) u104 104),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z5506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5753 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),(R Z6744 u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7823 u40 40) u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R (R Z4960 u27 27) u91 91)⟩,⟨⟨(R u12 Z452 12),Z6046,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u63 Z1557 63),Z7005,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2661 u116 116),Z5301⟩,⟨⟨(R u71 Z742 71),Z6292,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z7300,Z1760,Z1760⟩,(R u57 Z2947 57),(R (R Z5428 u27 27) u91 91)⟩,⟨⟨(R u84 Z998 84),Z6532,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7648 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3375,Z5566⟩⟩,⟨⟨⟨Z284,Z5786,Z284,Z284⟩,⟨(R u84 Z1219 84),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2453 u107 107) u127 127),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u12 Z557 12),(R Z6112 u74 74),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7073 u74 74),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R Z2690 u20 20),Z5342⟩,⟨⟨Z798,Z6348,Z798,Z798⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7459 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2963 121),(R (R Z5454 u27 27) u91 91)⟩,⟨⟨(R Z1044 u5 5),(R (R Z6584 u40 40) u104 104),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u57 Z2089 57),Z7715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3498,Z5627⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5817,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z6903,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2535 121),Z5202⟩,⟨⟨Z644,(R (R (R Z6152 u40 40) u74 74) u104 104),Z644,Z644⟩,⟨(R u65 Z1694 65),(R (R (R (R Z7132 u28 28) u40 40) u74 74) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2821 u117 117),Z5368⟩,⟨⟨(R u65 Z847 65),Z6408,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z7513,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z5476 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨Z1103,Z6644,Z1103,Z1103⟩,⟨Z2164,(R (R Z7764 u28 28) u116 116),Z2164,Z2164⟩,Z3633,(R (R Z5672 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5717 u43 43) u107 107),Z35,Z35⟩,⟨(R u7 Z1146 7),(R Z6713 u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2289 u107 107),Z7793,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z4934⟩,⟨⟨(R u1 Z389 1),Z5976,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,Z6975,Z1459,Z1459⟩,Z2613,Z5263⟩,⟨⟨(R u7 Z707 7),(R (R Z6216 u40 40) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z7204,Z1746,Z1746⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5400⟩,⟨⟨(R u84 Z905 84),(R (R Z6476 u40 40) u104 104),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1924,(R Z7603 u116 116),Z1924,Z1924⟩,Z3318,(R (R Z5523 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5758 u43 43) u107 107),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1196,Z6760,Z1196,Z1196⟩,⟨(R Z2345 u110 110),Z7831,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z4972⟩,⟨⟨Z493,Z6056,Z493,Z493⟩,⟨Z1581,(R (R Z7017 u40 40) u104 104),Z1581,Z1581⟩,Z2665,(R (R Z5313 u27 27) u91 91)⟩,⟨⟨(R u71 Z749 71),Z6308,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,(R (R (R Z7390 u40 40) u104 104) u116 116),Z1764,Z1764⟩,(R u121 Z2951 121),(R (R Z5433 u27 27) u91 91)⟩,⟨⟨(R u84 Z1004 84),(R Z6544 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),Z7656,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3384,Z5588⟩⟩,⟨⟨⟨Z290,(R (R Z5793 u43 43) u107 107),Z290,Z290⟩,⟨Z1224,(R (R Z6858 u40 40) u104 104),Z1224,Z1224⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z5036⟩,⟨⟨Z599,(R Z6120 u74 74),Z599,Z599⟩,⟨Z1640,(R Z7078 u74 74),Z1640,Z1640⟩,(R u53 Z2735 53),Z5353⟩,⟨⟨(R Z805 u76 76),Z6358,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1822,(R (R Z7474 u40 40) u104 104),Z1822,Z1822⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5459 u27 27) u91 91)⟩,⟨⟨(R Z1070 u69 69),Z6600,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2117 121),(R Z7733 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505,Z5640⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5829,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z6923,Z1288,Z1288⟩,(R u121 Z2548 121),(R (R Z5209 u27 27) u91 91)⟩,⟨⟨(R Z650 u69 69),(R (R Z6162 u74 74) u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1701 65),(R (R Z7143 u74 74) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 Z2830 63),Z5375⟩,⟨⟨(R u65 Z854 65),Z6424,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7520 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z3120 u128 128),(R (R Z5483 u27 27) u91 91)⟩,⟨⟨Z1114,Z6652,Z1114,Z1114⟩,⟨(R (R Z2188 u74 74) u110 110),Z7772,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3649,(R (R Z5677 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5695,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),Z6672,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2256,(R (R Z7777 u40 40) u104 104),Z2256,Z2256⟩,Z3799⟩,⟨⟨(R u7 Z339 7),Z5850,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1316,Z6937,Z1316,Z1316⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5215 u27 27) u91 91)⟩,⟨⟨Z657,Z6174,Z657,Z657⟩,⟨Z1718,(R (R (R Z7158 u40 40) u74 74) u104 104),Z1718,Z1718⟩,Z2857,(R (R Z5382 u43 43) u107 107)⟩,⟨⟨Z882,(R Z6444 u116 116),Z882,Z882⟩,⟨(R u53 Z1885 53),(R (R Z7534 u40 40) u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u126 Z3197 126),(R (R Z5491 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),Z6720,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2294 u76 76),(R (R Z7803 u40 40) u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z4946⟩,⟨⟨(R u65 Z424 65),Z5996,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6988,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2632,Z5275⟩,⟨⟨(R u7 Z720 7),Z6244,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z7263 u116 116),Z1753,Z1753⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5418 u27 27) u91 91)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z6500,(R (R (R Z938 u3 3) u20 20) u27 27),(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z7626 u40 40) u104 104),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3326,Z5545⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5768,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1206,Z6789,Z1206,Z1206⟩,⟨Z2429,(R (R (R Z7846 u40 40) u104 104) u116 116),Z2429,Z2429⟩,Z4988⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z6082 u40 40) u104 104),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R Z1603 u127 127),(R Z7049 u74 74),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2672,(R (R Z5319 u27 27) u91 91)⟩,⟨⟨(R u12 Z770 12),Z6324,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z7421 u116 116),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u121 Z2956 121),(R (R Z5438 u27 27) u91 91)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6560 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2016 71),(R (R Z7695 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3428,Z5611⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5800 u43 43) u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1232,(R (R (R Z6876 u40 40) u104 104) u116 116),Z1232,Z1232⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z5048⟩,⟨⟨(R Z625 u5 5),(R (R Z6132 u28 28) u74 74),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z7093 u74 74) u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),Z5360⟩,⟨⟨Z811,Z6376,Z811,Z811⟩,⟨Z1833,(R Z7488 u116 116),Z1833,Z1833⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5466 u27 27) u91 91)⟩,⟨⟨Z1076,Z6616,Z1076,Z1076⟩,⟨Z2140,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2140,Z2140⟩,Z3524,Z5660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5705,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z6684 u40 40) u104 104) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2260 12),(R (R Z7782 u40 40) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3866⟩,⟨⟨(R u71 Z362 71),Z5866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z6944 u116 116),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2596,Z5240⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6188,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1729,(R (R (R Z7166 u40 40) u74 74) u104 104),Z1729,Z1729⟩,(R Z2874 u117 117),Z5390⟩,⟨⟨(R u84 Z892 84),Z6452,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,Z7554,Z1902,Z1902⟩,(R u63 Z3229 63),(R (R Z5497 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),(R Z6733 u74 74),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7818 u40 40) u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R (R Z4953 u27 27) u91 91)⟩,⟨⟨(R u65 Z431 65),Z6020,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u94 94),(R (R Z6999 u28 28) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2658,Z5290⟩,⟨⟨(R u71 Z736 71),Z6268,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,(R Z7292 u116 116),Z1757,Z1757⟩,(R u57 Z2941 57),(R (R Z5423 u27 27) u91 91)⟩,⟨⟨(R u84 Z950 84),(R (R Z6516 u40 40) u104 104),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1969,Z7639,Z1969,Z1969⟩,Z3359,(R (R Z5552 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5777,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1213 84),Z6818,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2450 u107 107) u127 127),Z5010⟩,⟨⟨(R u12 Z551 12),(R Z6102 u74 74),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1614,(R (R (R Z7063 u40 40) u74 74) u104 104),Z1614,Z1614⟩,Z2680,(R (R Z5325 u27 27) u91 91)⟩,⟨⟨(R u12 Z777 12),Z6340,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1814 u67 67),(R Z7449 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2960 121),(R (R Z5447 u27 27) u91 91)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6572,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2022 71),(R (R Z7707 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3489,(R (R Z5617 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5808 u43 43) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1254 57),(R Z6894 u74 74),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z5199 u43 43) u107 107)⟩,⟨⟨Z632,(R Z6142 u74 74),Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R (R Z7113 u40 40) u74 74) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2815 126),Z5365⟩,⟨⟨(R u65 Z840 65),(R Z6396 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z7505,Z1848,Z1848⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R (R Z5473 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨Z1088,(R (R Z6634 u40 40) u104 104),Z1088,Z1088⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z7760 u28 28) u40 40) u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3550,Z5665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z6708,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,(R (R (R Z7789 u40 40) u104 104) u116 116),Z2280,Z2280⟩,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R u71 Z368 71),Z5968,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1438 84),(R Z6957 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2610 u116 116),(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z6204,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1741,(R (R Z7197 u40 40) u104 104),Z1741,Z1741⟩,Z2878,Z5395⟩,⟨⟨(R u84 Z902 84),Z6468,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7593 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5511⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5754 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1177,Z6749,Z1177,Z1177⟩,⟨Z2336,(R (R Z7824 u40 40) u104 104),Z2336,Z2336⟩,(R (R Z4961 u27 27) u91 91)⟩,⟨⟨(R u12 Z453 12),Z6048,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u63 Z1562 63),(R Z7007 u116 116),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R Z2662 u116 116),Z5304⟩,⟨⟨(R u71 Z745 71),Z6296,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,(R Z7305 u116 116),Z1761,Z1761⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R u84 Z999 84),(R Z6536 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7650 u28 28) u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3376,Z5574⟩⟩,⟨⟨⟨Z287,(R (R Z5789 u43 43) u107 107),Z287,Z287⟩,⟨(R u84 Z1220 84),(R Z6844 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2454,(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u12 Z559 12),(R Z6114 u74 74),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7074 u74 74),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2691 u20 20),Z5344⟩,⟨⟨Z799,Z6352,Z799,Z799⟩,⟨Z1818,(R Z7466 u116 116),Z1818,Z1818⟩,(R u121 Z2964 121),(R (R (R (R Z5455 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨Z1051,Z6588,Z1051,Z1051⟩,⟨(R u57 Z2091 57),(R (R Z7718 u40 40) u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3500,Z5630⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z6905,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2541 121),Z5203⟩,⟨⟨(R Z646 u69 69),(R Z6154 u74 74),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1695 65),(R (R Z7133 u28 28) u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2825,Z5371⟩,⟨⟨(R u65 Z849 65),(R Z6412 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u104 104),Z7515,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3107,(R (R (R (R Z5478 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨Z1105,(R Z6646 u116 116),Z1105,Z1105⟩,⟨(R Z2183 u110 110),(R (R Z7768 u28 28) u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3642,(R (R Z5673 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5718 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),Z6715,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7794 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z4935⟩,⟨⟨(R u1 Z392 1),Z5984,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z6978,Z1461,Z1461⟩,Z2619,(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u7 Z710 7),Z6224,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1749,Z7227,Z1749,Z1749⟩,Z2908,Z5401⟩,⟨⟨(R u84 Z906 84),Z6484,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,Z7604,Z1931,Z1931⟩,Z3319,Z5527⟩⟩,⟨⟨⟨Z141,(R (R Z5759 u43 43) u107 107),Z141,Z141⟩,⟨Z1197,Z6764,Z1197,Z1197⟩,⟨(R Z2346 u110 110),(R (R Z7834 u40 40) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z4973⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z6058,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z1582,Z7019,Z1582,Z1582⟩,Z2667,(R (R Z5314 u27 27) u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z6310 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R (R Z7406 u40 40) u104 104),Z1765,Z1765⟩,(R u121 Z2952 121),(R (R (R (R Z5434 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z6548 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),(R Z7658 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385,(R (R Z5589 u43 43) u107 107)⟩⟩,⟨⟨⟨Z291,(R (R Z5794 u43 43) u107 107),Z291,Z291⟩,⟨(R u84 Z1225 84),(R (R Z6864 u40 40) u104 104),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z5039⟩,⟨⟨Z609,(R Z6124 u74 74),Z609,Z609⟩,⟨Z1649,(R (R Z7080 u74 74) u116 116),Z1649,Z1649⟩,(R u53 Z2738 53),(R (R Z5354 u43 43) u107 107)⟩,⟨⟨(R Z806 u76 76),Z6360,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1826,(R Z7477 u116 116),Z1826,Z1826⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5461 u27 27) u91 91)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6608,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2119 121),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3506,Z5641⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5835,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1296,Z6924,Z1296,Z1296⟩,(R Z2556 u117 117),(R (R Z5211 u27 27) u91 91)⟩,⟨⟨(R Z651 u69 69),(R (R Z6164 u74 74) u116 116),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1703 65),(R (R (R Z7147 u40 40) u74 74) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2833 63),Z5376⟩,⟨⟨(R u65 Z856 65),Z6428,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z7526 u28 28) u40 40) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R Z3121 u116 116),(R (R Z5485 u27 27) u91 91)⟩,⟨⟨Z1118,(R (R Z6654 u40 40) u104 104),Z1118,Z1118⟩,⟨Z2242,Z7773,Z2242,Z2242⟩,Z3651,(R (R Z5678 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u94 94),(R (R Z6674 u40 40) u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2257 12),Z7779,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3800⟩,⟨⟨(R u7 Z340 7),Z5854,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1336 u94 94),Z6938,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z5220 u27 27) u91 91)⟩,⟨⟨Z663,Z6176,Z663,Z663⟩,⟨Z1723,(R (R (R Z7163 u40 40) u74 74) u104 104),Z1723,Z1723⟩,Z2858,(R (R Z5383 u43 43) u107 107)⟩,⟨⟨(R Z885 u20 20),Z6446,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u53 Z1888 53),(R Z7537 u116 116),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u126 Z3204 126),(R (R Z5492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5732,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),(R (R Z6726 u40 40) u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,(R (R Z7808 u40 40) u104 104),Z2295,Z2295⟩,Z4947⟩,⟨⟨(R u65 Z427 65),Z6008,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z6990 u116 116),Z1487,Z1487⟩,Z2652,(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),Z6248,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R (R Z7267 u40 40) u104 104),Z1754,Z1754⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z5420 u27 27) u91 91)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6508,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1956,(R Z7633 u28 28),Z1956,Z1956⟩,Z3351,Z5548⟩⟩,⟨⟨⟨Z247,Z5771,Z247,Z247⟩,⟨(R Z1207 u20 20),Z6794,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2431,(R (R (R Z7848 u40 40) u104 104) u116 116),Z2431,Z2431⟩,Z4997⟩,⟨⟨(R u12 Z547 12),(R (R Z6084 u40 40) u104 104),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7059 u74 74),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2674,(R (R Z5321 u27 27) u91 91)⟩,⟨⟨(R u12 Z771 12),Z6328,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1792,(R (R Z7439 u40 40) u104 104),Z1792,Z1792⟩,(R u121 Z2957 121),(R (R Z5441 u27 27) u91 91)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z6562 u28 28) u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2018 71),(R (R Z7700 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3443,Z5612⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5802 u43 43) u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1235,(R Z6881 u116 116),Z1235,Z1235⟩,(R (R Z2505 u104 104) u128 128),Z5054⟩,⟨⟨Z628,(R Z6134 u74 74),Z628,Z628⟩,⟨Z1659,(R (R (R Z7102 u40 40) u74 74) u104 104),Z1659,Z1659⟩,(R u126 Z2809 126),Z5361⟩,⟨⟨(R u1 Z814 1),Z6380,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,Z7492,Z1834,Z1834⟩,(R u121 Z3046 121),(R (R Z5467 u27 27) u91 91)⟩,⟨⟨Z1077,Z6620,Z1077,Z1077⟩,⟨Z2145,(R Z7750 u28 28),Z2145,Z2145⟩,Z3545,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5708 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R (R Z6686 u40 40) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2261 12),(R Z7785 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3868⟩,⟨⟨(R u71 Z363 71),Z5956,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1431 84),Z6950,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2605,Z5245⟩,⟨⟨Z680,Z6192,Z680,Z680⟩,⟨Z1735,(R (R Z7170 u74 74) u116 116),Z1735,Z1735⟩,(R (R Z2875 u117 117) u127 127),Z5391⟩,⟨⟨(R u84 Z894 84),(R Z6456 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1908,(R (R (R Z7559 u40 40) u104 104) u116 116),Z1908,Z1908⟩,(R u63 Z3230 63),(R (R Z5500 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5744,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R (R Z6738 u28 28) u74 74),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7820,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R (R Z4956 u27 27) u91 91)⟩,⟨⟨(R Z436 u74 74),Z6036,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1498 u94 94),Z7001,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2659,Z5292⟩,⟨⟨(R u71 Z739 71),Z6272,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z7298,Z1758,Z1758⟩,(R u57 Z2945 57),(R (R Z5425 u27 27) u91 91)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6524,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7641 u116 116),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3372,(R (R Z5556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5780,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z1215 84),(R (R Z6834 u40 40) u104 104),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2451 u127 127),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u12 Z553 12),(R Z6104 u74 74),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7066 u74 74) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2683,(R (R Z5331 u43 43) u107 107)⟩,⟨⟨Z787,(R Z6342 u116 116),Z787,Z787⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7456 u40 40) u104 104),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2961 121),(R (R Z5449 u27 27) u91 91)⟩,⟨⟨Z1023,Z6576,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z7710 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3491,(R (R Z5622 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5809 u43 43) u107 107),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z6896 u40 40) u74 74) u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2515 57),Z5200⟩,⟨⟨Z635,(R Z6144 u74 74),Z635,Z635⟩,⟨(R u65 Z1689 65),(R (R (R Z7123 u40 40) u74 74) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2816 126),Z5366⟩,⟨⟨(R u65 Z843 65),Z6400,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1853,Z7508,Z1853,Z1853⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z5474 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z6636 u40 40) u104 104),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3611,Z5669⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5714,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R Z6710 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2282,(R (R Z7790 u40 40) u104 104),Z2282,Z2282⟩,Z4930⟩,⟨⟨(R Z386 u104 104),Z5970,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z6972 u28 28),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2611,Z5260⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z6208,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1743,Z7198,Z1743,Z1743⟩,Z2885,Z5397⟩,⟨⟨(R u84 Z903 84),Z6472,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7597,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z5512 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5755 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z6754 u28 28),Z1182,Z1182⟩,⟨(R Z2342 u110 110),(R (R (R Z7825 u40 40) u104 104) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R Z4964 u27 27) u91 91)⟩,⟨⟨(R u12 Z456 12),Z6052,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u63 Z1563 63),(R (R Z7011 u40 40) u104 104),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R Z2663 u116 116),Z5305⟩,⟨⟨(R u71 Z746 71),Z6300,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,(R (R (R Z7357 u28 28) u40 40) u104 104),Z1762,Z1762⟩,(R u121 Z2949 121),(R (R Z5431 u27 27) u91 91)⟩,⟨⟨(R u84 Z1001 84),(R Z6538 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z7652,Z1977,Z1977⟩,Z3378,Z5575⟩⟩,⟨⟨⟨Z288,(R (R Z5790 u43 43) u107 107),Z288,Z288⟩,⟨(R u84 Z1221 84),(R (R Z6851 u40 40) u104 104),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2461,(R (R Z5026 u43 43) u107 107)⟩,⟨⟨(R u12 Z561 12),(R Z6116 u74 74),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1637,(R Z7075 u74 74),Z1637,Z1637⟩,(R Z2692 u20 20),Z5345⟩,⟨⟨Z800,Z6354,Z800,Z800⟩,⟨Z1820,(R (R Z7469 u40 40) u104 104),Z1820,Z1820⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5457 u27 27) u91 91)⟩,⟨⟨Z1054,Z6592,Z1054,Z1054⟩,⟨(R u57 Z2093 57),(R (R Z7723 u40 40) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3501,Z5632⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5825,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z6906,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2542 121),Z5206⟩,⟨⟨(R Z647 u69 69),(R Z6158 u74 74),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1698 65),(R (R (R Z7135 u28 28) u74 74) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2826 53),(R (R Z5373 u43 43) u107 107)⟩,⟨⟨(R u65 Z851 65),Z6416,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7518,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z3118 u116 116) u128 128),(R (R (R (R Z5479 u27 27) u43 43) u91 91) u107 107)⟩,⟨⟨Z1108,(R Z6648 u116 116),Z1108,Z1108⟩,⟨(R (R Z2185 u74 74) u110 110),Z7769,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3644,(R (R Z5674 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5722 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),Z6716,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7795,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R (R Z4937 u27 27) u91 91)⟩,⟨⟨(R u1 Z398 1),Z5988,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6980 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2620,Z5269⟩,⟨⟨(R u7 Z713 7),(R Z6228 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1750,(R Z7248 u28 28),Z1750,Z1750⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z5403⟩,⟨⟨Z910,(R Z6488 u116 116),Z910,Z910⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z7607 u40 40) u104 104),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3320,Z5530⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5761,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1198,(R (R Z6774 u40 40) u104 104),Z1198,Z1198⟩,⟨Z2401,(R (R (R Z7835 u40 40) u104 104) u116 116),Z2401,Z2401⟩,Z4976⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z6060,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R Z1600 u91 91),(R Z7038 u74 74),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2668,(R (R Z5316 u27 27) u91 91)⟩,⟨⟨Z754,(R Z6312 u28 28),Z754,Z754⟩,⟨(R (R Z1787 u3 3) u43 43),Z7416,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u121 Z2953 121),(R (R Z5435 u27 27) u91 91)⟩,⟨⟨(R u84 Z1008 84),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),(R (R Z7662 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3388,Z5598⟩⟩,⟨⟨⟨Z292,(R (R Z5796 u43 43) u107 107),Z292,Z292⟩,⟨(R u84 Z1226 84),(R (R Z6869 u40 40) u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z5042⟩,⟨⟨(R Z620 u5 5),(R Z6126 u74 74),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7083 u74 74),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z5355⟩,⟨⟨(R Z807 u76 76),(R Z6364 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1827,(R (R (R Z7481 u40 40) u104 104) u116 116),Z1827,Z1827⟩,Z3018,(R (R Z5462 u27 27) u91 91)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z6610 u40 40) u104 104),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 Z2126 121),(R Z7737 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3517,Z5650⟩⟩,⟨⟨⟨Z334,Z5838,Z334,Z334⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6925,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2560,(R (R Z5212 u27 27) u91 91)⟩,⟨⟨Z652,(R Z6166 u74 74),Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z7150 u74 74) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 (R u53 Z2836 53) 63),Z5377⟩,⟨⟨Z859,(R (R Z6432 u40 40) u104 104),Z859,Z859⟩,⟨Z1871,(R (R Z7529 u28 28) u116 116),Z1871,Z1871⟩,(R (R Z3123 u116 116) u128 128),(R (R Z5486 u27 27) u91 91)⟩,⟨⟨Z1121,(R (R Z6656 u40 40) u104 104),Z1121,Z1121⟩,⟨Z2253,(R Z7774 u116 116),Z2253,Z2253⟩,Z3756,Z5680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21800 ok21800)
