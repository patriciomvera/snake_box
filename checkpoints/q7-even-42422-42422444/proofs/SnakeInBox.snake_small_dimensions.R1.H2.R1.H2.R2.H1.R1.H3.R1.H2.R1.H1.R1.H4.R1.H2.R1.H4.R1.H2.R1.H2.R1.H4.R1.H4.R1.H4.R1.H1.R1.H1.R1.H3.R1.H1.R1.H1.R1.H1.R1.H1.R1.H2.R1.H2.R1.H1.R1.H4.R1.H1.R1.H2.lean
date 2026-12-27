import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28977 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855464061865049227292) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 8265123241897275113548) (lf 15503581351) (lf 15503581351)) (node (lf 131956429357200) (lf 134705074077790) (lf 131956429357200) (lf 131956429357200)) (node (lf 3277089) (lf 7969903257133114802212) (lf 3277089) (lf 3277089))) (node (node (lf 112711552868493) (lf 8412580087702768582708) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333661712) (lf 9150666050922397696102) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6510338139) (lf 7969669054559328321544) (lf 6510338139) (lf 6510338139)) (node (lf 3424613) (lf 999907975907491910) (lf 3424613) (lf 3424613))) (node (node (lf 98966516703364) (lf 125357211287616) (lf 98966516703364) (lf 98966516703364)) (node (lf 105015844126878) (lf 1103472078591655956) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642343) (lf 999900281742016524) (lf 66528037642343) (lf 66528037642343)) (lf 1026919680147488820)) (node (node (lf 12819112095) (lf 900825485704495168) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964745) (lf 138001058627616) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056371) (lf 7453277321781414592534) (lf 2056371) (lf 2056371)) (lf 1117019160485757030))) (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (node (lf 101166882259080) (lf 1008926169741606996) (lf 101166882259080) (lf 101166882259080)) (node (lf 5973270551) (lf 1071961172771455038) (lf 5973270551) (lf 5973270551)) (node (lf 3375413) (lf 972868785957175334) (lf 3375413) (lf 3375413))) (node (node (lf 1302663) (lf 8412634130898297126964) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 1103472077786349576) (lf 1466419) (lf 1466419)) (node (lf 15101321433) (lf 8191102041038283653128) (lf 15101321433) (lf 15101321433)) (lf 3457393)) (node (node (lf 1269787) (lf 125358016593996) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1103503964429336596) (lf 5033730115) (lf 5033730115)) (node (lf 199018786078794) (lf 828750302298767380) (lf 199018786078794) (lf 199018786078794)) (lf 15033171979)) (node (node (lf 87046201075363972919820304) (lf 8486511185782886891584) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 1103478676735262756) (lf 50032947060803) (lf 50032947060803)) (node (lf 1693419988130267224) (lf 882787997316579350) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 8412526031313100505116))) (node (node (node (lf 13221568645) (lf 1116987273641623596) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 1080990361923141716) (lf 11879686285) (lf 11879686285)) (node (lf 6510288981) (lf 1103500669518282826) (lf 6510288981) (lf 6510288981)) (node (lf 3522881) (lf 972885284000301124) (lf 3522881) (lf 3522881))) (node (node (lf 11879456905) (lf 8855419039062914973748) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740197) (lf 1103500665089097736) (lf 101716973740197) (lf 101716973740197)) (node (lf 13134604255219359170628) (lf 882780300735184904) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391869)) (node (node (lf 981886983952629915) (lf 125359358771296) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55530505183301) (lf 1130507970141470742) (lf 55530505183301) (lf 55530505183301)) (node (lf 16108085478) (lf 999900282278887444) (lf 16108085478) (lf 16108085478)) (lf 1116998268757737483)) (node (node (lf 3422871587) (lf 8486421118188385828936) (lf 3422871587) (lf 3422871587)) (node (lf 182524098199564) (lf 138001058676774) (lf 182524098199564) (lf 182524098199564)) (node (lf 25636487230) (lf 828753601236353050) (lf 25636487230) (lf 25636487230)) (lf 7084387479601361141788))) (node (node (node (lf 1122313) (lf 119858847760436) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1117012562409242714) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 138004682096744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490133) (lf 1071961172301643838) (lf 3490133) (lf 3490133))) (node (node (lf 12013756563) (lf 105565599039546) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 1130500272888872972) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143526599) (lf 7010429357724455305228) (lf 131407143526599) (lf 131407143526599)) (lf 85770967351324)) (node (node (lf 87971467575444) (lf 864793390150582330) (lf 87971467575444) (lf 87971467575444)) (node (lf 1026932878448541828) (lf 138001058578458) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 958547) (lf 828750302432985110) (lf 958547) (lf 958547)) (lf 9060565076)) (node (node (lf 125906229436579) (lf 8486529204579442917448) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 1103490772168654896) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 7231979448788838760480) (lf 3260681) (lf 3260681)) (lf 8412634117704157593628)))) (node (node (node (node (lf 286731) (lf 1080949679992946716) (lf 286731) (lf 286731)) (node (lf 11208532105) (lf 9150566957436944203852) (lf 11208532105) (lf 11208532105)) (node (lf 745555) (lf 138004682702958) (lf 745555) (lf 745555)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559))) (node (node (lf 774704907479523460) (lf 7527172400960118521908) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607919) (lf 138000521404464) (lf 132504104607919) (lf 132504104607919)) (node (lf 123710025195679) (lf 6051252706886319079432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424615) (lf 8781623067663315697738) (lf 3424615) (lf 3424615))) (node (node (lf 10134634630) (lf 136352327729216) (lf 10134634630) (lf 10134634630)) (node (lf 175926223028256) (lf 1130500273425743892) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129454227529) (lf 1071933684510949388) (lf 62129454227529) (lf 62129454227529)) (lf 1080962874132037643)) (node (node (lf 14966579355) (lf 8412634137495366893632) (lf 14966579355) (lf 14966579355)) (node (lf 57729259970569) (lf 1103489671583268896) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056518695862450) (lf 891813891356016662) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94568469331996))) (node (node (node (lf 872488965) (lf 864785692092792876) (lf 872488965) (lf 872488965)) (node (lf 102266259734690) (lf 1080983764853276756) (lf 102266259734690) (lf 102266259734690)) (node (lf 6510288981) (lf 1103503967650562116) (lf 6510288981) (lf 6510288981)) (node (lf 3522869) (lf 1071947978162110502) (lf 3522869) (lf 3522869))) (node (node (lf 1187857) (lf 9150503893848021368884) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 1103478674856214536) (lf 3959840787) (lf 3959840787)) (node (lf 123709958062240) (lf 855785093397463048) (lf 123709958062240) (lf 123709958062240)) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 15033172052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1130534358286712852) (lf 14161584323) (lf 14161584323)) (node (lf 15906676941) (lf 7969714097152671875092) (lf 15906676941) (lf 15906676941)) (lf 1106026)) (node (node (lf 106113677893777) (lf 8855464081656258527296) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979607107) (lf 1103489671851704356) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905708437720) (lf 891795196571336726) (lf 136905708437720) (lf 136905708437720)) (lf 9150395794262824747036))) (node (node (node (lf 11074183301) (lf 9150593961442522431532) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 1117024657037197396) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769417) (lf 1130534361910591562) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227975) (lf 999917876880851032) (lf 3227975) (lf 3227975))) (node (node (lf 1450129) (lf 1008905279691817012) (lf 1450129) (lf 1450129)) (node (lf 1098979476296319140) (lf 137997836943368) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 130307497435301) (lf 8781541966586139164680) (lf 130307497435301) (lf 130307497435301)) (lf 3506557)) (node (node (lf 18143888236565) (lf 126459138850916) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 1103492969447112726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040902830) (lf 882786897804951572) (lf 16040902830) (lf 16040902830)) (lf 1035937874518523976)) (node (node (lf 15235063971) (lf 1026930672914825288) (lf 15235063971) (lf 15235063971)) (node (lf 13758980237) (lf 1130512369261789222) (lf 13758980237) (lf 13758980237)) (node (lf 3195139) (lf 7969732118148251156512) (lf 3195139) (lf 3195139)) (lf 9150422815860589019164))) (node (node (node (lf 13490069641) (lf 12080463924) (lf 13490069641) (lf 13490069641)) (node (lf 1564847) (lf 9150612004428334268512) (lf 1564847) (lf 1564847)) (node (lf 1558297154224209946) (lf 6124985639985762959368) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391835) (lf 8191327254005001420868) (lf 3391835) (lf 3391835))) (node (node (lf 29139004465171) (lf 119859250413626) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276699) (lf 1103490769752735756) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805726941351) (lf 7969660049559096819724) (lf 135805726941351) (lf 135805726941351)) (lf 85770967531548)) (node (node (lf 1302559) (lf 1080966172667183162) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1130514567479771162) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1666395640378834994) (lf 8191075027137100775446) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 1035947770123173978)) (node (node (lf 12148056197) (lf 1035937872572366920) (lf 12148056197) (lf 12148056197)) (node (lf 13758963857) (lf 1103500667773452336) (lf 13758963857) (lf 13758963857)) (node (lf 3244301) (lf 8191237162221244547104) (lf 3244301) (lf 3244301)) (lf 1035913683047972892)))) (node (node (node (node (lf 1106053) (lf 810742496564248620) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 9150593979034708475980) (lf 12416589989) (lf 12416589989)) (node (lf 48933972254741) (lf 1130512370872401982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375405) (lf 972878685722574886) (lf 3375405) (lf 3375405))) (node (node (lf 918828892453707908) (lf 8412616116499787612212) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751766673) (lf 1130480481410842632) (lf 106114751766673) (lf 106114751766673)) (node (lf 15034212510) (lf 7305631303900850290696) (lf 15034212510) (lf 15034212510)) (node (lf 3391851) (lf 1071978764487688286) (lf 3391851) (lf 3391851))) (node (node (lf 5972877333) (lf 125357748158536) (lf 5972877333) (lf 5972877333)) (node (lf 106115691323553) (lf 1130507970007253012) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282160193960349040712) (lf 828744804740546580) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 12886007872)) (node (node (lf 8191210140627843104918) (lf 1026926274868314176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512009) (lf 1130514567882424352) (lf 13490512009) (lf 13490512009)) (node (lf 958549) (lf 101165136936982) (lf 958549) (lf 958549)) (lf 9150359765465805717532))) (node (node (node (lf 1409392645) (lf 9150485875051465343020) (lf 1409392645) (lf 1409392645)) (node (lf 12483674274) (lf 123152416637012) (lf 12483674274) (lf 12483674274)) (node (lf 6510288969) (lf 1130514570432561222) (lf 6510288969) (lf 6510288969)) (node (lf 3506491) (lf 7969903263730184568880) (lf 3506491) (lf 3506491))) (node (node (lf 2214731785) (lf 1035926877187506228) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 1103486371437723656) (lf 12550824099) (lf 12550824099)) (node (lf 6778806339) (lf 999900281473581064) (lf 6778806339) (lf 6778806339)) (lf 3424633)) (node (node (lf 102814874558611) (lf 16107044948) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 1130491477466808342) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 738671709728833556) (lf 1957999) (lf 1957999)) (lf 16643981323)) (node (node (lf 864779649745649808) (lf 9150620994035402981440) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119860459299010) (lf 1103500666968145956) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056411) (lf 909809595080851478) (lf 2056411) (lf 2056411)) (lf 10469670940))) (node (node (node (lf 73735) (lf 1080958476085968940) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 8855446081551400173658) (lf 1433647) (lf 1433647)) (node (lf 136904298930377) (lf 134704670769240) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293515) (lf 7305793463174249873470) (lf 3293515) (lf 3293515))) (node (node (lf 1812127763) (lf 1026919678201331764) (lf 1812127763) (lf 1812127763)) (node (lf 12953526453) (lf 1130484879725854732) (lf 12953526453) (lf 12953526453)) (node (lf 9003074083391570215076) (lf 1071931485487693832) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408255)) (node (node (lf 1279039888305635348) (lf 15435907174) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1130525562327777302) (lf 125907840311491) (lf 125907840311491)) (node (lf 1657386792662138928) (lf 891794097059708948) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1008918475777507404)) (node (node (lf 1351717) (lf 8265123239698251857992) (lf 1351717) (lf 1351717)) (node (lf 13758931085) (lf 134701315325990) (lf 13758931085) (lf 13758931085)) (node (lf 3416479) (lf 747685506053357600) (lf 3416479) (lf 3416479)) (lf 8412580074508629049372))) (node (node (node (lf 614411) (lf 8412553066105004310580) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 1035953265735155812) (lf 16040583343) (lf 16040583343)) (node (lf 120410684874907) (lf 7969660047360073564168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 1071964470836527172) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 12483117114) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592315) (lf 1103500665357533196) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846502) (lf 7305586270103599759372) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 12080701492)) (node (node (lf 2080595991) (lf 1008908578226700346) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 137999044902938) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007251) (lf 7453223278585886048278) (lf 2007251) (lf 2007251)) (lf 1117015861950873696)) (node (node (lf 125906229502117) (lf 1117002666804592712) (lf 125906229502117) (lf 125906229502117)) (node (lf 16175079625) (lf 138000521297968) (lf 16175079625) (lf 16175079625)) (node (lf 3244303) (lf 8781541979780278698016) (lf 3244303) (lf 3244303)) (lf 8412697168098940895260)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (node (lf 101166882275492) (lf 8855473095452583051340) (lf 101166882275492) (lf 101166882275492)) (node (lf 12544308434414017740820) (lf 1103503967247908926) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211569) (lf 7453376409769309945894) (lf 3211569) (lf 3211569))) (node (node (lf 81605370723245044590002182) (lf 9150485879449511854132) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174817457) (lf 1130485978969063432) (lf 16174817457) (lf 16174817457)) (node (lf 1585320401457315872) (lf 7969732104954111623176) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539307)) (node (node (lf 2214764553) (lf 136352864600136) (lf 2214764553) (lf 2214764553)) (node (lf 106115624206496) (lf 1103492969312894996) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076801099) (lf 675621314945531924) (lf 61030076801099) (lf 61030076801099)) (lf 1106004)) (node (node (lf 6509830173) (lf 981890278997311552) (lf 6509830173) (lf 6509830173)) (node (lf 119310502109321) (lf 1130525562998865952) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007221) (lf 855766399552307222) (lf 2007221) (lf 2007221)) (lf 7527082315773431414812))) (node (node (node (lf 4630814725) (lf 981879282807242796) (lf 4630814725) (lf 4630814725)) (node (lf 164929965760524) (lf 125351439925332) (lf 164929965760524) (lf 164929965760524)) (node (lf 729161) (lf 134703462809670) (lf 729161) (lf 729161)) (node (lf 3408193) (lf 104465953521726) (lf 3408193) (lf 3408193))) (node (node (lf 10805715085) (lf 8265123228703135580212) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 1103490769484300296) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15369789603) (lf 7969849198544423469064) (lf 15369789603) (lf 15369789603)) (lf 3539321)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 1103478675795738646) (lf 1613893) (lf 1613893)) (node (lf 7449960551) (lf 855785094202769428) (lf 7449960551) (lf 7449960551)) (lf 1026926277217255488)) (node (node (lf 1008911880453079184) (lf 918844280784126024) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14631395522) (lf 1130534359360454692) (lf 14631395522) (lf 14631395522)) (node (lf 2007277) (lf 8781623039076013375510) (lf 2007277) (lf 2007277)) (lf 126454307012636))) (node (node (node (lf 1122439) (lf 105565196386356) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 9150612001129799385178) (lf 4228243495) (lf 4228243495)) (node (lf 16644776136) (lf 138003608305758) (lf 16644776136) (lf 16644776136)) (node (lf 3375445) (lf 8191246185913173721150) (lf 3375445) (lf 3375445))) (node (node (lf 14161191059) (lf 9150620987438333214772) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261812) (lf 1130491476795719692) (lf 136352328261812) (lf 136352328261812)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103)) (lf 3539327)) (node (node (lf 88521223397525) (lf 16643981418) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878649893058) (lf 1130491477735243802) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175194289) (lf 999880488116797460) (lf 16175194289) (lf 16175194289)) (lf 1117004866834595916)) (node (node (lf 11611185315) (lf 8412724213885960978504) (lf 11611185315) (lf 11611185315)) (node (lf 5302214727) (lf 134702523875376) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 972878685319921696) (lf 3383707) (lf 3383707)) (lf 900805693018800156))) (node (node (node (lf 81000833945388945089052676) (lf 7527136372163099492404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 1117018059967381604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1126020317460381850) (lf 6493929528659879837704) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490145) (lf 8781560015069509140550) (lf 3490145) (lf 3490145))) (node (node (lf 85771907383428) (lf 112163071557696) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935583406) (lf 1130534357749841932) (lf 105565935583406) (lf 105565935583406)) (node (lf 9076870067985174806694) (lf 8781343810401557757964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918833285130780683)) (node (node (lf 6375596055) (lf 8855473085556978401338) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 1130494776672829472) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 7969741119849947774998) (lf 2023635) (lf 2023635)) (lf 1080989262411497483)) (node (node (lf 1324083581831888902) (lf 1035940071327039564) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 131956429390024) (lf 134703463465030) (lf 131956429390024) (lf 131956429390024)) (node (lf 3293467) (lf 1071944679627227168) (lf 3293467) (lf 3293467)) (lf 1008892085552283676))))) (node (node (node (node (node (lf 155653) (lf 9150611967044938924060) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 8486484170782192386124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 138003608961118) (lf 1728595) (lf 1728595)) (node (lf 3178789) (lf 8191327236412815376420) (lf 3178789) (lf 3178789))) (node (node (lf 95118293049477) (lf 864790091615698996) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 1117024657037197418) (lf 11879702701) (lf 11879702701)) (node (lf 794719) (lf 8191029983444245594120) (lf 794719) (lf 794719)) (node (lf 3457381) (lf 8781650087062056714310) (lf 3457381) (lf 3457381))) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1103473178103300116) (lf 1581121) (lf 1581121)) (node (lf 62129454243913) (lf 7969885229540465754124) (lf 62129454243913) (lf 62129454243913)) (lf 1026919677798285323)) (node (node (lf 14966595743) (lf 9150485886046581620800) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 855771897982861344) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859795) (lf 7969786155846221561878) (lf 1859795) (lf 1859795)) (lf 131950455947370))) (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (node (lf 12550791341) (lf 1026940568519524436) (lf 12550791341) (lf 12550791341)) (node (lf 6375923735) (lf 1130534361105285182) (lf 6375923735) (lf 6375923735)) (node (lf 3391797) (lf 8781623047872106397734) (lf 3391797) (lf 3391797))) (node (node (lf 1433735) (lf 8486421107193269551156) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 1130493675550572552) (lf 3959857203) (lf 3959857203)) (node (lf 123710025179297) (lf 747672311913824264) (lf 123710025179297) (lf 123710025179297)) (lf 3482023)) (node (node (lf 50029725442067) (lf 126457528238156) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 134700107366420) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 7010483405318030360596) (lf 16175177957) (lf 16175177957)) (lf 15301927012)) (node (node (lf 106113677910173) (lf 1008911876761583680) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829979623499) (lf 134702523777060) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307144808) (lf 7453376400973216923670) (lf 206716307144808) (lf 206716307144808)) (lf 8486313007608072929308))) (node (node (node (lf 10000375941) (lf 8412697176895033917484) (lf 10000375941) (lf 10000375941)) (node (lf 15906250925) (lf 1117019159478976596) (lf 15906250925) (lf 15906250925)) (node (lf 66526426865737) (lf 999910175803162698) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 999906881764573252) (lf 3547567) (lf 3547567))) (node (node (lf 1187977) (lf 9150566944242804670516) (lf 1187977) (lf 1187977)) (node (lf 101716973740181) (lf 1130522262853320712) (lf 101716973740181) (lf 101716973740181)) (node (lf 13134604255219359170596) (lf 7969885227341442498568) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3416479)) (node (node (lf 981886983818403986) (lf 15033253984) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042054213) (lf 1103489670912180246) (lf 55531042054213) (lf 55531042054213)) (node (lf 131957436235950) (lf 101165002719252) (lf 131957436235950) (lf 131957436235950)) (lf 109960223162440)) (node (node (lf 11208532131) (lf 9150503904843137646664) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 1130507971215212582) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 25636356158) (lf 882806692369694746) (lf 25636356158) (lf 25636356158)) (lf 8412553052910864777244))) (node (node (node (lf 1140924421) (lf 123157382692916) (lf 1140924421) (lf 1140924421)) (node (lf 12819243183) (lf 9150666044325327929434) (lf 12819243183) (lf 12819243183)) (node (lf 50033349713947) (lf 5460866824533992112136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3539285) (lf 7969885260326791331908) (lf 3539285) (lf 3539285))) (node (node (lf 14161240211) (lf 109963645616186) (lf 14161240211) (lf 14161240211)) (node (lf 172627486793754) (lf 101164465954828) (lf 172627486793754) (lf 172627486793754)) (node (lf 131407143526567) (lf 7231790286609372577804) (lf 131407143526567) (lf 131407143526567)) (lf 981870486713761803)) (node (node (lf 87971467575436) (lf 9150503897146556252218) (lf 87971467575436) (lf 87971467575436)) (node (lf 1026932878649892996) (lf 1130507970409906202) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811091) (lf 7231844335302459260950) (lf 811091) (lf 811091)) (lf 136348502523988)) (node (node (lf 12148121765) (lf 1026930673317609544) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 1130512369932877872) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 7969849211738563002400) (lf 3293449) (lf 3293449)) (lf 918820093004709916)))) (node (node (node (node (lf 548875) (lf 1116978477548781596) (lf 548875) (lf 548875)) (node (lf 12416589991) (lf 8412724216084984234060) (lf 12416589991) (lf 12416589991)) (node (lf 14698569923) (lf 1103489673596534846) (lf 14698569923) (lf 14698569923)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943))) (node (node (lf 918820095555379332) (lf 900818887158333492) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953460909) (lf 138001460928574) (lf 12953460909) (lf 12953460909)) (node (lf 15034212570) (lf 6493974564656153624584) (lf 15034212570) (lf 15034212570)) (node (lf 3309929) (lf 1071967769371410506) (lf 3309929) (lf 3309929))) (node (node (lf 10604437638) (lf 112163608428616) (lf 10604437638) (lf 10604437638)) (node (lf 175926222913568) (lf 134702523645972) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500738633) (lf 5903633724897170210836) (lf 66527500738633) (lf 66527500738633)) (lf 1116991672695062580)) (node (node (lf 12819095703) (lf 8486421113790339317824) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 1103490771094913056) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007157) (lf 909828289865531414) (lf 2007157) (lf 2007157)) (lf 8412490002516081475612))) (node (node (node (lf 1409359877) (lf 864785693569187884) (lf 1409359877) (lf 1409359877)) (node (lf 11678351522) (lf 1117012562409111636) (lf 11678351522) (lf 11678351522)) (node (lf 5973385289) (lf 1130525565414785092) (lf 5973385289) (lf 5973385289)) (node (lf 3359035) (lf 855785096081817648) (lf 3359035) (lf 3359035))) (node (node (lf 1140957193) (lf 981883680853753908) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 1130500272620437512) (lf 12550840499) (lf 12550840499)) (node (lf 1859683) (lf 891813890416492552) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 87421711769747) (lf 15301640276) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 1103466581167652886) (lf 15235326147) (lf 15235326147)) (node (lf 15906676909) (lf 8191075026037589147668) (lf 15906676909) (lf 15906676909)) (lf 16107233392)) (node (node (lf 123705863938193) (lf 9150611986836148224064) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 1103490771363348516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708437688) (lf 8781541974282720559126) (lf 136905708437688) (lf 136905708437688)) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 8486529189186280128556) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 8412724223781565628506) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510288969) (lf 999917872384557144) (lf 6510288969) (lf 6510288969)) (node (lf 3293511) (lf 118759604682840) (lf 3293511) (lf 3293511))) (node (node (lf 1204243) (lf 8855446060660679245876) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319124) (lf 1103512759717183496) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1099008066820260036) (lf 8191327221019652587528) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539325)) (node (node (lf 18143888236557) (lf 15301689444) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 1130514567211335702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974385) (lf 7453376399873705295892) (lf 1974385) (lf 1974385)) (lf 109960223342664)) (node (node (lf 1368227) (lf 109958277005384) (lf 1368227) (lf 1368227)) (node (lf 112713566560397) (lf 1130514568285077542) (lf 112713566560397) (lf 112713566560397)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619)) (lf 7379562406379015110684))) (node (node (node (lf 900799099506311300) (lf 131953475846196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1958063) (lf 9150621011627589025888) (lf 1958063) (lf 1958063)) (node (lf 1558295504352788506) (lf 6493920521460625080328) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440987) (lf 972885278631592004) (lf 3440987) (lf 3440987))) (node (node (lf 3557007381) (lf 123157785346106) (lf 3557007381) (lf 3557007381)) (node (lf 12819325083) (lf 1130512367516958732) (lf 12819325083) (lf 12819325083)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191)) (lf 1116978477548142603)) (node (node (lf 2214846491) (lf 1116994970223018042) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 1130522264061280282) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023669) (lf 720658410730946582) (lf 2023669) (lf 2023669)) (lf 1117012563415990362)) (node (node (lf 15369412773) (lf 8855473093253559795784) (lf 15369412773) (lf 15369412773)) (node (lf 16175079629) (lf 1103503966308384816) (lf 16175079629) (lf 16175079629)) (node (lf 3293453) (lf 7453376406470775062560) (lf 3293453) (lf 3293453)) (lf 85769021194268)))) (node (node (node (node (lf 1204357) (lf 810742498040643628) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 8486529206778466173004) (lf 11879620745) (lf 11879620745)) (node (lf 12544308436063486623812) (lf 1130514569895690302) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3457325) (lf 999900283486847014) (lf 3457325) (lf 3457325))) (node (node (lf 647185) (lf 8486403092794760036404) (lf 647185) (lf 647185)) (node (lf 132504104607917) (lf 1103463281693196296) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967062686) (lf 7969714090555602108424) (lf 14967062686) (lf 14967062686)) (lf 3441003)) (node (node (lf 2214780937) (lf 126457259802696) (lf 2214780937) (lf 2214780937)) (node (lf 106115288670369) (lf 1103489670777962516) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196222757368004680) (lf 7305586274501646270484) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 12885426187)) (node (node (lf 1318945) (lf 105560230494272) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 1103500666699710496) (lf 119310502125705) (lf 119310502125705)) (node (lf 958517) (lf 1071957876451164182) (lf 958517) (lf 958517)) (lf 98966515908636))) (node (node (node (lf 2483134469) (lf 8486421102795223040044) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1080987063388209236) (lf 1417261) (lf 1417261)) (node (lf 8120967257) (lf 1103500669249847366) (lf 8120967257) (lf 8120967257)) (node (lf 3522875) (lf 1071953475720249392) (lf 3522875) (lf 3522875))) (node (node (lf 3288473609) (lf 98963160727604) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 1130507969201946632) (lf 12550824083) (lf 12550824083)) (node (lf 7181492323) (lf 101164197412872) (lf 7181492323) (lf 7181492323)) (lf 3449251)) (node (node (lf 120407060603027) (lf 16643981396) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1103472078725873686) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 828753600833699860) (lf 62129856929895) (lf 62129856929895)) (lf 1116994970222805003)) (node (node (lf 1008894837821505680) (lf 1080969471202246720) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13691871426) (lf 1130525563267301412) (lf 13691871426) (lf 13691871426)) (node (lf 2056379) (lf 8781559988681230073878) (lf 2056379) (lf 2056379)) (lf 119857237147676))) (node (node (node (lf 188423) (lf 1116987273641803820) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 9150593986731289870426) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007624) (lf 1103512765085892696) (lf 136354476007624) (lf 136354476007624)) (node (lf 3375437) (lf 7969876249829001691198) (lf 3375437) (lf 3375437))) (node (node (lf 10134659219) (lf 8855464075059188760628) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184565) (lf 1103464381473275916) (lf 136902151184565) (lf 136902151184565)) (node (lf 1099008066820014244) (lf 5534689831825006821388) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3441023)) (node (node (lf 1279039888305635340) (lf 131956831289446) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 134700241584150) (lf 125907840344261) (lf 125907840344261)) (node (lf 202317723713584) (lf 7969903248337021779988) (lf 202317723713584) (lf 202317723713584)) (lf 1026932871938015243)) (node (node (lf 55528894341157) (lf 981894677043822664) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480269) (lf 137999850209318) (lf 15906480269) (lf 15906480269)) (node (lf 3449251) (lf 7969786161343779700768) (lf 3449251) (lf 3449251)) (lf 8486367050803601473564))) (node (node (node (lf 1155085) (lf 837768493851426868) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8855473108646722584676) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868874) (lf 8191020976244990836744) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375457) (lf 7969903275824812474438) (lf 3375457) (lf 3375457))) (node (node (lf 99516339626131) (lf 131953878499386) (lf 99516339626131) (lf 99516339626131)) (node (lf 11732417495893935505438) (lf 1130525561656688652) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1071983720075411622) (lf 7453160222693544607756) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 12080021515)) (node (node (lf 4228112411) (lf 8855464078357723643962) (lf 4228112411) (lf 4228112411)) (node (lf 126457260597382) (lf 1130534358689366042) (lf 126457260597382) (lf 126457260597382)) (node (lf 2007219) (lf 7969732112650693017622) (lf 2007219) (lf 2007219)) (lf 1035953267681312868)) (node (node (lf 125905692565637) (lf 9150666034429723279432) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101141137) (lf 1130534360165761072) (lf 15101141137) (lf 15101141137)) (node (lf 3293455) (lf 7969903254934091546656) (lf 3293455) (lf 3293455)) (lf 981870487788011548)))) (node (node (node (node (lf 1335431) (lf 112161729380396) (lf 1335431) (lf 1335431)) (node (lf 96768164659336) (lf 9150621000632472748108) (lf 96768164659336) (lf 96768164659336)) (node (lf 12544308436063486509076) (lf 1130525565012131902) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244337) (lf 8191246172719034187814) (lf 3244337) (lf 3244337))) (node (node (lf 1187975) (lf 918833285667848244) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 1130488177992351752) (lf 16174686353) (lf 16174686353)) (node (lf 193520556818464) (lf 828753600028393480) (lf 193520556818464) (lf 193520556818464)) (lf 3285391)) (node (node (lf 5972959253) (lf 13690896460) (lf 5972959253) (lf 5972959253)) (node (lf 106115221553312) (lf 1130514567077117972) (lf 106115221553312) (lf 106115221553312)) (node (lf 1630363545429098570) (lf 7010456383720266088468) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 688139)) (node (node (lf 53330676293661) (lf 8855419045659984740416) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270217) (lf 134700912672800) (lf 14564270217) (lf 14564270217)) (node (lf 16712130791) (lf 7305793441184017317910) (lf 16712130791) (lf 16712130791)) (lf 810733700471226396))) (node (node (node (lf 9463472261) (lf 1008900880974118956) (lf 9463472261) (lf 9463472261)) (node (lf 164929764360204) (lf 1080989262411497556) (lf 164929764360204) (lf 164929764360204)) (node (lf 991321) (lf 138001997692998) (lf 991321) (lf 991321)) (node (lf 3440961) (lf 1071961177267748926) (lf 3440961) (lf 3440961))) (node (node (lf 11879456909) (lf 8412697181293080428596) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1130512367248523272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1035953273856082082) (lf 7305793433487435923464) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3187075)) (node (node (lf 120409073868947) (lf 14630600794) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505150531) (lf 1130500273559961622) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449960527) (lf 882806691967041556) (lf 7449960527) (lf 7449960527)) (lf 1035933476472012864)) (node (node (lf 1008911880453062800) (lf 8043699260418551283784) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1679437) (lf 1103478676869480486) (lf 1679437) (lf 1679437)) (node (lf 16779215084) (lf 1071939182069088278) (lf 16779215084) (lf 16779215084)) (lf 10469851164))) (node (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 1035947768177016922) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007624) (lf 1130534363252768862) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391829) (lf 8191327250706466537534) (lf 3391829) (lf 3391829))) (node (node (lf 10403111059) (lf 1080962874132480052) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1103472078054785036) (lf 1531963) (lf 1531963)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903)) (lf 810733703893778460)) (node (node (lf 88521223397517) (lf 136355548954736) (lf 88521223397517) (lf 88521223397517)) (node (lf 918844288368394372) (lf 1130493676758532122) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175177905) (lf 1071938082557460500) (lf 16175177905) (lf 16175177905)) (lf 1117004865827602443)) (node (node (lf 12148056227) (lf 1008916274808094792) (lf 12148056227) (lf 12148056227)) (node (lf 6375989323) (lf 1103486374122078256) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 999900283084193824) (lf 3178761) (lf 3178761)) (lf 8412616103305648078876))) (node (node (node (lf 81000834017446539126980612) (lf 864790090139303988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 9150666049822886068324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224371956382669815962) (lf 828744803935240200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 8191327255104513048646) (lf 3514795) (lf 3514795))) (node (node (lf 98966516703378) (lf 12885590080) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565935583390) (lf 1103464382010146836) (lf 105565935583390) (lf 105565935583390)) (node (lf 62129454243941) (lf 7010483400919983849484) (lf 62129454243941) (lf 62129454243941)) (lf 98965106884660)) (node (node (lf 6375858207) (lf 9150666026733141884986) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 1103478676466827296) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023603) (lf 8191102048734865047574) (lf 2023603) (lf 2023603)) (lf 1117018059967332363)) (node (node (lf 10847144907794593103878) (lf 112157300260940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123158994157712) (lf 134703731900490) (lf 123158994157712) (lf 123158994157712)) (node (lf 3391773) (lf 7969849213937586257956) (lf 3391773) (lf 3391773)) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 286725) (lf 1035913683316555804) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 981896876067078220) (lf 11879637157) (lf 11879637157)) (node (lf 696403) (lf 16443179112) (lf 696403) (lf 696403)) (node (lf 3195173) (lf 1071946878650482724) (lf 3195173) (lf 3195173))) (node (node (lf 112710479093893) (lf 8855301945472603127860) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460911) (lf 137999447662624) (lf 12953460911) (lf 12953460911)) (node (lf 6510338127) (lf 675614717875765256) (lf 6510338127) (lf 6510338127)) (node (lf 3506533) (lf 1071965570348154950) (lf 3506533) (lf 3506533))) (node (node (lf 86871553228934) (lf 12885770304) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356162593) (lf 1130494775867523092) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755017) (lf 8781541968785162420236) (lf 66527500755017) (lf 66527500755017)) (lf 98965107064884)) (node (node (lf 10671579287) (lf 918839882737614912) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745221) (lf 1103486373048336416) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859763) (lf 855785094336987158) (lf 1859763) (lf 1859763)) (lf 136347495776267))) (node (node (node (lf 873787397950718084) (lf 11543593004) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550774947) (lf 1035947767908483156) (lf 12550774947) (lf 12550774947)) (node (lf 1540282755513466902) (lf 1103490773510832196) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3424565) (lf 999890383721447462) (lf 3424565) (lf 3424565))) (node (node (lf 1433759) (lf 918833287144243252) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 1103473177297993736) (lf 3557187603) (lf 3557187603)) (node (lf 15101321377) (lf 8781397851398063046664) (lf 15101321377) (lf 15101321377)) (lf 3359091)) (node (node (lf 50031738724379) (lf 136353133035596) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 137998642249748) (lf 13356277955) (lf 13356277955)) (node (lf 16175177933) (lf 7231844334202947633172) (lf 16175177933) (lf 16175177933)) (lf 15436144742)) (node (node (lf 123705863954589) (lf 8486529200181396406336) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829174300739) (lf 1103486373316771876) (lf 58829174300739) (lf 58829174300739)) (node (lf 206716307144792) (lf 7969885235038023893014) (lf 206716307144792) (lf 206716307144792)) (lf 810733701947621404))) (node (node (node (lf 11074117765) (lf 981879283881033772) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 131948912394324) (lf 11611185293) (lf 11611185293)) (node (lf 5973385289) (lf 1130525565817438282) (lf 5973385289) (lf 5973385289)) (node (lf 3195205) (lf 108864000032838) (lf 3195205) (lf 3195205))) (node (node (lf 11879587985) (lf 8412724202890844700724) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 1130525561388253192) (lf 99517816152213) (lf 99517816152213)) (node (lf 13134604253569890156580) (lf 8191246156226359771144) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441021)) (node (node (lf 981886983952621714) (lf 131956428636256) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042086981) (lf 1103490770423824406) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108085422) (lf 855765300040679444) (lf 16108085422) (lf 16108085422)) (lf 1008916276754251848)) (node (node (lf 1351843) (lf 981894675970031688) (lf 1351843) (lf 1351843)) (node (lf 13758980293) (lf 1103489671985922086) (lf 13758980293) (lf 13758980293)) (node (lf 210014103650366) (lf 999900282681540634) (lf 210014103650366) (lf 210014103650366)) (lf 837755299711893532))) (node (node (node (lf 9740205138888510980100) (lf 125356405981236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 1026943867457142880) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275530) (lf 5534689829625983565832) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424599) (lf 891820485338775620) (lf 3424599) (lf 3424599))) (node (node (lf 7748434236364146507923) (lf 112162668904506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 172627285393434) (lf 134702523580428) (lf 172627285393434) (lf 172627285393434)) (node (lf 127008828350631) (lf 7305577262904345001996) (lf 127008828350631) (lf 127008828350631)) (lf 1008892087498440732)) (node (node (lf 86321998758028) (lf 981886979388637242) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 1130511268944838682) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 7305631311597431685142) (lf 811059) (lf 811059)) (lf 136347495596043)) (node (node (lf 11611185285) (lf 8855464086054305038408) (lf 11611185285) (lf 11611185285)) (node (lf 15101173961) (lf 1103492971191943216) (lf 15101173961) (lf 15101173961)) (node (lf 3178765) (lf 855771897110446112) (lf 3178765) (lf 3178765)) (lf 1008892084881096732)))) (node (node (node (node (lf 548899) (lf 9150666010240467468316) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 1008918473831350348) (lf 11879637129) (lf 11879637129)) (node (lf 14698569875) (lf 1130511271360757822) (lf 14698569875) (lf 14698569875)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 918828891648401540) (lf 8043681235024925491252) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 138003608412254) (lf 11879686289) (lf 11879686289)) (node (lf 123160269373598) (lf 828750301493461000) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342697) (lf 999917871512141912) (lf 3342697) (lf 3342697))) (node (node (lf 2214780949) (lf 13422461000) (lf 2214780949) (lf 2214780949)) (node (lf 106115691389105) (lf 138001058529300) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642313) (lf 6124994653782087483412) (lf 66528037642313) (lf 66528037642313)) (lf 1116991671687872523)) (node (node (lf 14966579351) (lf 9150503900445091135552) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 1130512368859136032) (lf 13490512069) (lf 13490512069)) (node (lf 991349) (lf 972878684648833046) (lf 991349) (lf 991349)) (lf 8486276978811053899804))) (node (node (node (lf 2483101701) (lf 900814489111822380) (lf 2483101701) (lf 2483101701)) (node (lf 12483674284) (lf 1026943867054456916) (lf 12483674284) (lf 12483674284)) (node (lf 8120901717) (lf 134703328591940) (lf 8120901717) (lf 8120901717)) (node (lf 3391803) (lf 972878686393663536) (lf 3391803) (lf 3391803))) (node (node (lf 2214731789) (lf 1008905279020630068) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 134702523547656) (lf 12148170915) (lf 12148170915)) (node (lf 6913040483) (lf 909828288926007304) (lf 6913040483) (lf 6913040483)) (lf 3375481)) (node (node (lf 102815008792731) (lf 15435874388) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 1130488178931875862) (lf 13624729795) (lf 13624729795)) (node (lf 15906480301) (lf 720657311219318804) (lf 15906480301) (lf 15906480301)) (lf 16643981319)) (node (node (lf 123708011454621) (lf 1035933474525855808) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291179273090748661770) (lf 1103492970386636836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1121531563521802424) (lf 7969903249436533407766) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 1026915280154820652) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 8486511200076538052698) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967257) (lf 1103503968992739416) (lf 8120967257) (lf 8120967257)) (node (lf 3162443) (lf 1071975470918910040) (lf 3162443) (lf 3162443))) (node (node (lf 1543675923) (lf 9150593965840568942644) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 1130534357481406472) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1099008066820260004) (lf 972852293282758664) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359103)) (node (node (lf 15944730714125) (lf 131956697071716) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 1103500666028621846) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856913457) (lf 7969885233938512265236) (lf 62129856913457) (lf 62129856913457)) (lf 1080973870792310856)) (node (node (lf 1466531) (lf 1080973869248577608) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 1103500667102363686) (lf 130305886871693) (lf 130305886871693)) (node (lf 3293443) (lf 7969741125347505913888) (lf 3293443) (lf 3293443)) (lf 864776895999770652))) (node (node (node (lf 106507) (lf 136351522422836) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1117015860944126048) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 828743704423596040) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473755) (lf 8781623064364780814404) (lf 3473755) (lf 3473755))) (node (node (lf 5704491029) (lf 125356808634426) (lf 5704491029) (lf 5704491029)) (node (lf 1126004372998078618) (lf 1103492968776024076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135805189808295) (lf 666609717644263436) (lf 135805189808295) (lf 135805189808295)) (lf 94565113888779)) (node (node (lf 2214846487) (lf 981886980462428218) (lf 2214846487) (lf 2214846487)) (node (lf 109964519030918) (lf 1130525562596212762) (lf 109964519030918) (lf 109964519030918)) (node (lf 2056437) (lf 8781370837496880168982) (lf 2056437) (lf 2056437)) (lf 1117012562409111563)) (node (node (lf 15369281669) (lf 9150620998433449492552) (lf 15369281669) (lf 15369281669)) (node (lf 15101173905) (lf 1130525564072607792) (lf 15101173905) (lf 15101173905)) (node (lf 3162383) (lf 7969885240535582031904) (lf 3162383) (lf 3162383)) (lf 1080949679992766492)))) (node (node (node (node (lf 1335429) (lf 9150395803058917769260) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 1026932872340865100) (lf 12416491657) (lf 12416491657)) (node (lf 12544308436063486623764) (lf 1103500668712976446) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3522861) (lf 1071957877524906022) (lf 3522861) (lf 3522861))) (node (node (lf 647199) (lf 900818888634728500) (lf 647199) (lf 647199)) (node (lf 132503030833297) (lf 1130484879457419272) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843297) (lf 8191075019440519381000) (lf 1843297) (lf 1843297)) (lf 3457387)) (node (node (lf 5972959255) (lf 13422641224) (lf 5972959255) (lf 5972959255)) (node (lf 106115624272048) (lf 1103490770289606676) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282196226605860044872) (lf 7969669061156398088212) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 13422878792)) (node (node (lf 4362346527) (lf 1116998268757901376) (lf 4362346527) (lf 4362346527)) (node (lf 14564270277) (lf 1130522264463933472) (lf 14564270277) (lf 14564270277)) (node (lf 2040053) (lf 7231979443291280621590) (lf 2040053) (lf 2040053)) (lf 6862999529118679597084))) (node (node (node (lf 4630618117) (lf 918828889097732140) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1117015860944044116) (lf 26941055082509) (lf 26941055082509)) (node (lf 794713) (lf 1103503967784779846) (lf 794713) (lf 794713)) (node (lf 3309887) (lf 972881985465417790) (lf 3309887) (lf 3309887))) (node (node (lf 3288604689) (lf 1080962874132299828) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 1103489669972656136) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779)) (lf 3473785)) (node (node (lf 120409073885339) (lf 123159932829786) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 1103473178237517846) (lf 15235375299) (lf 15235375299)) (node (lf 7584211051) (lf 8191102047635353419796) (lf 7584211051) (lf 7584211051)) (lf 900825487650652224)) (node (node (lf 1008911880453079196) (lf 1116998268758081600) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14631403723) (lf 134701181108260) (lf 14631403723) (lf 14631403723)) (node (lf 3113076) (lf 8191327228716233981974) (lf 3113076) (lf 3113076)) (lf 123155772080156))) (node (node (node (lf 319495) (lf 9150666019036560490540) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1026940568922259546) (lf 4228259887) (lf 4228259887)) (node (lf 15034163400) (lf 1130534362850115672) (lf 15034163400) (lf 15034163400)) (node (lf 3457357) (lf 882809987549134910) (lf 3457357) (lf 3457357))) (node (node (lf 10403094675) (lf 9150611980239078457396) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 1130485979237498892) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (lf 3473791)) (node (node (lf 1279038238836817932) (lf 136354877866086) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 137998776467478) (lf 125907571875973) (lf 125907571875973)) (node (lf 202317723664432) (lf 8191327227616722354196) (lf 202317723664432) (lf 202317723664432)) (lf 112157300195339)) (node (node (lf 10773132750418740527108) (lf 8855419050058031251528) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886822541) (lf 1103512761730449446) (lf 130305886822541) (lf 130305886822541)) (node (lf 3482023) (lf 855785095008075808) (lf 3482023) (lf 3482023)) (lf 864776897476165660))) (node (node (node (lf 42334217805837) (lf 9150422829054728552500) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 9150621013826612281444) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126021967331868826) (lf 5903633718300100444168) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3408225) (lf 8191264204709729747014) (lf 3408225) (lf 3408225))) (node (node (lf 99516339626117) (lf 136351925076026) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691405487) (lf 134699570495500) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108012517094375590) (lf 7969669056758351577100) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 864790093561856052)) (node (node (lf 6375596059) (lf 9150611983537613340730) (lf 6375596059) (lf 6375596059)) (node (lf 126457193447558) (lf 1130493677161185312) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056439) (lf 828753600967917590) (lf 2056439) (lf 2056439)) (lf 125351439925259)) (node (node (lf 125906229436549) (lf 981896874993287244) (lf 125906229436549) (lf 125906229436549)) (node (lf 16174882961) (lf 138001461477438) (lf 16174882961) (lf 16174882961)) (node (lf 3162395) (lf 8191327234213792120864) (lf 3162395) (lf 3162395)) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597575) (lf 11543412780) (lf 1597575) (lf 1597575)) (node (lf 101166211170440) (lf 1117004865827848268) (lf 101166211170440) (lf 101166211170440)) (node (lf 6376071239) (lf 134702925938750) (lf 6376071239) (lf 6376071239)) (node (lf 3260721) (lf 909818391173873702) (lf 3260721) (lf 3260721))) (node (node (lf 1302673) (lf 8043699249423435006004) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 1103469878763061256) (lf 132504104607889) (lf 132504104607889)) (node (lf 1585320401457315872) (lf 7305658325498614562824) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375473)) (node (node (lf 5972860937) (lf 119860458373196) (lf 5972860937) (lf 5972860937)) (node (lf 1597507) (lf 1103500665894404116) (lf 1597507) (lf 1597507)) (node (lf 199018987479138) (lf 6125039689778361270292) (lf 199018987479138) (lf 199018987479138)) (lf 14630469643)) (node (node (lf 4362346513) (lf 9150566950839874437184) (lf 4362346513) (lf 4362346513)) (node (lf 972888033719779464) (lf 137999447556128) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16645021926) (lf 7453367393773962166294) (lf 16645021926) (lf 16645021926)) (lf 8043591149838238384156))) (node (node (node (lf 10000343173) (lf 1026915279752036396) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510409228) (lf 1117018059967332436) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53332287332425) (lf 1103512763877933126) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473729) (lf 891820490707484740) (lf 3473729) (lf 3473729))) (node (node (lf 1187981) (lf 8486484157588052852788) (lf 1187981) (lf 1187981)) (node (lf 11363716796102272647188) (lf 1103492968507588616) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1876069) (lf 7969876220142187741192) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 837756402579759250) (lf 131956025983066) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042021443) (lf 134702523662358) (lf 55531042021443) (lf 55531042021443)) (node (lf 7449960495) (lf 891813891221798932) (lf 7449960495) (lf 7449960495)) (lf 1080969472745799744)) (node (node (lf 1335331) (lf 8265060189303468556360) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1130500274633703462) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449862207) (lf 7010483408616565243930) (lf 7449862207) (lf 7449862207)) (lf 131951865233436))) (node (node (node (lf 1368199) (lf 112162266251316) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 8855473103149164445786) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007624) (lf 130849736343656) (lf 136354476007624) (lf 136354476007624)) (node (lf 3424597) (lf 972881980096708670) (lf 3424597) (lf 3424597))) (node (node (lf 12013723795) (lf 1116991671688314932) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 1130494775330652172) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029808136231) (lf 6493920523659648335884) (lf 61029808136231) (lf 61029808136231)) (lf 10470088732)) (node (node (lf 86322065875085) (lf 8043645209526441345082) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 1130494776270176282) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507124990128) (lf 6051252714582900473878) (lf 132507124990128) (lf 132507124990128)) (lf 123154362794068)) (node (node (lf 15369281699) (lf 8855446071655795523656) (lf 15369281699) (lf 15369281699)) (node (lf 7449731147) (lf 1130507971886301232) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 101165808025632) (lf 3211529) (lf 3211529)) (lf 900805694495195164))) (node (node (node (lf 95118293082253) (lf 8043645206227906461748) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491191824) (lf 1080990361923174502) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1826911) (lf 7231799291609604079624) (lf 1826911) (lf 1826911)) (node (lf 3375461) (lf 972886378143219782) (lf 3375461) (lf 3375461))) (node (node (lf 98966046916740) (lf 119859653066816) (lf 98966046916740) (lf 98966046916740)) (node (lf 864796144299262110) (lf 1103469879568367636) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755045) (lf 8191075021639542636556) (lf 66527500755045) (lf 66527500755045)) (lf 98961684070411)) (node (node (lf 10805829787) (lf 7527172407557188288576) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 1130500274231050272) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 747680008495218710) (lf 2056419) (lf 2056419)) (lf 126452897759334)) (node (node (lf 1324114368627269638) (lf 1080976068271833164) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 131955087179920) (lf 138002266783818) (lf 131955087179920) (lf 131955087179920)) (node (lf 3490077) (lf 7969885242734605287460) (lf 3490077) (lf 3490077)) (lf 8486529180390187106332))))) (node (node (node (node (node (lf 548869) (lf 8855473069064303984668) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 8855419052257054507084) (lf 12416508069) (lf 12416508069)) (node (lf 6107603027) (lf 134706147819630) (lf 6107603027) (lf 6107603027)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407))) (node (node (lf 112711552966797) (lf 9150449850652492824628) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 137999850315814) (lf 16174686383) (lf 16174686383)) (node (lf 778331) (lf 828747002958528520) (lf 778331) (lf 778331)) (node (lf 3408231) (lf 8191327257303536304202) (lf 3408231) (lf 3408231))) (node (node (lf 86871553228934) (lf 131954281152576) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028272) (lf 1103478675661520916) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642341) (lf 7969903243938975268876) (lf 66528037642341) (lf 66528037642341)) (lf 98963160465419)) (node (node (lf 12819095707) (lf 8265060184905422045248) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 1130507970812559392) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 882806692101259286) (lf 1728691) (lf 1728691)) (lf 1117024657037197323))) (node (node (node (lf 1089541) (lf 136350985551916) (lf 1089541) (lf 1089541)) (node (lf 12550791331) (lf 119853881704532) (lf 12550791331) (lf 12550791331)) (node (lf 1777753) (lf 1103500669115629636) (lf 1777753) (lf 1777753)) (node (lf 3473717) (lf 8781650069469870669862) (lf 3473717) (lf 3473717))) (node (node (lf 95668115996806) (lf 8855355988668131672116) (lf 95668115996806) (lf 95668115996806)) (node (lf 3959840803) (lf 1130494775062216712) (lf 3959840803) (lf 3959840803)) (node (lf 15101272225) (lf 7969786148149640167432) (lf 15101272225) (lf 15101272225)) (lf 3424627)) (node (node (lf 85231410240267290920763402) (lf 14630469716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 1103512760522489876) (lf 13624713411) (lf 13624713411)) (node (lf 16175177901) (lf 7305631310497920057364) (lf 16175177901) (lf 16175177901)) (lf 15435874315)) (node (node (lf 123708011454623) (lf 1026926275271098432) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979639883) (lf 1130507971080994852) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905775325369) (lf 8191246163922941165590) (lf 136905775325369) (lf 136905775325369)) (lf 8855247889082935050268))) (node (node (node (lf 13221601413) (lf 9150566939844758159404) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 136347495776340) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901717) (lf 134703731245130) (lf 8120901717) (lf 8120901717)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439))) (node (node (lf 1319057) (lf 8486511179185817124916) (lf 1319057) (lf 1319057)) (node (lf 101716973625493) (lf 134699302060040) (lf 101716973625493) (lf 101716973625493)) (node (lf 125909316706469) (lf 891787499989942280) (lf 125909316706469) (lf 125909316706469)) (lf 3473789)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 1130512368188047382) (lf 55531042021381) (lf 55531042021381)) (node (lf 131957436235950) (lf 8191237155624174780436) (lf 131957436235950) (lf 131957436235950)) (lf 1026930675263766600)) (node (node (lf 12013838499) (lf 1008916274136907848) (lf 12013838499) (lf 12013838499)) (node (lf 15906480331) (lf 1103490771497566246) (lf 15906480331) (lf 15906480331)) (node (lf 3187075) (lf 8781541976481743814682) (lf 3187075) (lf 3187075)) (lf 8855274910680699322396))) (node (node (node (lf 13490004101) (lf 126455917625396) (lf 13490004101) (lf 13490004101)) (node (lf 1433767) (lf 8855464099248444571744) (lf 1433767) (lf 1433767)) (node (lf 1558297154224275482) (lf 5903624711100845686792) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359067) (lf 8781541999571487998020) (lf 3359067) (lf 3359067))) (node (node (lf 1220629) (lf 12482936890) (lf 1220629) (lf 1220629)) (node (lf 12819325107) (lf 1130507969470382092) (lf 12819325107) (lf 12819325107)) (node (lf 135805726941383) (lf 7453151215494289850380) (lf 135805726941383) (lf 135805726941383)) (lf 1026906486007955484)) (node (node (lf 87971467526284) (lf 102261695610938) (lf 87971467526284) (lf 87971467526284)) (node (lf 6912811079) (lf 1130512368456482842) (lf 6912811079) (lf 6912811079)) (node (lf 679987) (lf 7969714098252183502870) (lf 679987) (lf 679987)) (lf 1008926172358901850)) (node (node (lf 15369347237) (lf 9150611991234194735176) (lf 15369347237) (lf 15369347237)) (node (lf 16174915785) (lf 1130514568956166192) (lf 16174915785) (lf 16174915785)) (node (lf 3195149) (lf 7305793446681575456800) (lf 3195149) (lf 3195149)) (lf 1026906483659014172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98967589650476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 8855446073854818779212) (lf 12416508041) (lf 12416508041)) (node (lf 119860928987282) (lf 1103490773108179006) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326247) (lf 909828290939273254) (lf 3326247) (lf 3326247))) (node (node (lf 918828892453732493) (lf 8265042163909842763828) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 1103458883646619656) (lf 16174686381) (lf 16174686381)) (node (lf 123160269373598) (lf 7231844327605877866504) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359083) (lf 1071975465952804952) (lf 3359083) (lf 3359083))) (node (node (lf 1543675913) (lf 119860189937736) (lf 1543675913) (lf 1543675913)) (node (lf 106115691389089) (lf 1103486372243030036) (lf 106115691389089) (lf 106115691389089)) (node (lf 13282196226605860044900) (lf 6493929535256949604372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 12483354682)) (node (node (lf 14966841503) (lf 981890277923520576) (lf 14966841503) (lf 14966841503)) (node (lf 14564270279) (lf 1103492970118201376) (lf 14564270279) (lf 14564270279)) (node (lf 958565) (lf 999900282413105174) (lf 958565) (lf 958565)) (lf 774704904928591900))) (node (node (node (lf 4630585349) (lf 8043681230626878980140) (lf 4630585349) (lf 4630585349)) (node (lf 12483657890) (lf 1035951066443415636) (lf 12483657890) (lf 12483657890)) (node (lf 729173) (lf 1103512763743715396) (lf 729173) (lf 729173)) (node (lf 3473723) (lf 7969885249331675054128) (lf 3473723) (lf 3473723))) (node (node (lf 3288473613) (lf 1026919677798547508) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 138001058430984) (lf 12148170899) (lf 12148170899)) (node (lf 7181475939) (lf 972878683709308936) (lf 7181475939) (lf 7181475939)) (lf 3408249)) (node (node (lf 120407194837147) (lf 868436) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 1103469879702585366) (lf 14161600707) (lf 14161600707)) (node (lf 1080994217999302828) (lf 8781370836397368541204) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 16644104312)) (node (node (lf 123708011454609) (lf 8855473088855513284672) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410282221763) (lf 1130514568150859812) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905573990584) (lf 8191264178321450680342) (lf 136905573990584) (lf 136905573990584)) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 9150611975841031946284) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 1008926170412744794) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901705) (lf 1130525566756962392) (lf 8120901705) (lf 8120901705)) (node (lf 3195211) (lf 130854232637544) (lf 3195211) (lf 3195211))) (node (node (lf 1812111379) (lf 8486529193584326639668) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 1103463281961631756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1099004218327990436) (lf 999873891047030792) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707)) (node (node (lf 18143888187405) (lf 136354743648356) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 1130522263792844822) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713640) (lf 8191246162823429537812) (lf 202317723713640) (lf 202317723713640)) (lf 1117002667811340360)) (node (node (lf 1859747) (lf 1117002666804412488) (lf 1859747) (lf 1859747)) (node (lf 15906480325) (lf 1130525563401519142) (lf 15906480325) (lf 15906480325)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163)) (lf 8043645193033766928412))) (node (node (node (lf 221195) (lf 7527109350565335220276) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 9150666047623862812768) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 7305577260705321746440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490139) (lf 999906876395864132) (lf 3490139) (lf 3490139))) (node (node (lf 5704687637) (lf 126456320278586) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 1130514566540247052) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 8781316788803793485836) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116987273641295883)) (node (node (lf 4228128799) (lf 8412724206189379584058) (lf 4228128799) (lf 4228128799)) (node (lf 1035937878814244998) (lf 134700510019610) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 7305649325995941199894) (lf 2007267) (lf 2007267)) (lf 123154362876000)) (node (node (lf 99517413499013) (lf 1080973869248757832) (lf 99517413499013) (lf 99517413499013)) (node (lf 16174915729) (lf 134701986414640) (lf 16174915729) (lf 16174915729)) (node (lf 3211535) (lf 891800694129475616) (lf 3211535) (lf 3211535)) (lf 1116978477548601372)))) (node (node (node (node (lf 1597573) (lf 105564659515436) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 9150611993433217990732) (lf 12416589961) (lf 12416589961)) (node (lf 102762974708232082422267924) (lf 1130522266477199422) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178801) (lf 7231979452087373643814) (lf 3178801) (lf 3178801))) (node (node (lf 647215) (lf 8855337974269622157364) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 1103464381204840456) (lf 12953460881) (lf 12953460881)) (node (lf 193520556818520) (lf 720650714149552136) (lf 193520556818520) (lf 193520556818520)) (lf 3506539)) (node (node (lf 5972877321) (lf 131954818023496) (lf 5972877321) (lf 5972877321)) (node (lf 106115624272032) (lf 1130512368053829652) (lf 106115624272032) (lf 106115624272032)) (node (lf 13282196226605860028488) (lf 8191029990041315360788) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 13691314252)) (node (node (lf 4362346525) (lf 8412697187890150195264) (lf 4362346525) (lf 4362346525)) (node (lf 13490495625) (lf 1103503965234642976) (lf 13490495625) (lf 13490495625)) (node (lf 2007269) (lf 7969849206241004863510) (lf 2007269) (lf 2007269)) (lf 7379508363183486566428))) (node (node (node (lf 2483200005) (lf 9150503889449974857772) (lf 2483200005) (lf 2483200005)) (node (lf 164929965760548) (lf 1035953265466703956) (lf 164929965760548) (lf 164929965760548)) (node (lf 8120901705) (lf 1130525565549002822) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 999903583229689918) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 1116991671688134708) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1130511267736879112) (lf 1482805) (lf 1482805)) (node (lf 15369789635) (lf 7231979435594699227144) (lf 15369789635) (lf 15369789635)) (lf 3506553)) (node (node (lf 102815008776339) (lf 125358956118106) (lf 102815008776339) (lf 102815008776339)) (node (lf 8338874188302428700867) (lf 1130494776001740822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584211047) (lf 747678908983590932) (lf 7584211047) (lf 7584211047)) (lf 105562176651328)) (node (node (lf 8265006124671624773776) (lf 9150666030031676768320) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119860459299010) (lf 1103512761596231716) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056429) (lf 972859989864153110) (lf 2056429) (lf 2056429)) (lf 125354795368476))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 8855464095949909688410) (lf 7449485359) (lf 7449485359)) (node (lf 16644833497) (lf 134705073422430) (lf 16644833497) (lf 16644833497)) (node (lf 3490125) (lf 7969885257028256448574) (lf 3490125) (lf 3490125))) (node (node (lf 12013707411) (lf 8855473082258443518004) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 1130488178260787212) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616135) (lf 5903624713299868942348) (lf 61029942616135) (lf 61029942616135)) (lf 3506559)) (node (node (lf 1279039888305586188) (lf 16107044970) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311429) (lf 1130534358420930582) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194349) (lf 972858890352525332) (lf 16175194349) (lf 16175194349)) (lf 1080976068271767563)) (node (node (lf 10773348923200854310916) (lf 9150566955237920948296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062962225558880396) (lf 1130534359494672422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3514795) (lf 891813892027105312) (lf 3514795) (lf 3514795)) (lf 9150449837458353291292))) (node (node (node (lf 80999653353768227677749252) (lf 7379562419573154644020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 1080989262411546724) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331803290) (lf 6051207670890045292552) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3440993) (lf 909835983359918150) (lf 3440993) (lf 3440993))) (node (node (lf 810733704834072708) (lf 109964048269376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115691405471) (lf 1103512759985618956) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108016365720617126) (lf 7010456379322219577356) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 900818890580885556)) (node (node (lf 4228112407) (lf 1035930175990972474) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1103473178908606496) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 7305658333195195957270) (lf 2023651) (lf 2023651)) (lf 1080989263955099748)) (node (node (lf 8412526040113556504708) (lf 1008918473160163404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16175079569) (lf 134703329247300) (lf 16175079569) (lf 16175079569)) (node (lf 3195163) (lf 8781650066171335786528) (lf 3195163) (lf 3195163)) (lf 8486511165991677591580)))) (node (node (node (node (lf 1335443) (lf 119858310889516) (lf 1335443) (lf 1335443)) (node (lf 101166882275464) (lf 9150666036628746534988) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376071191) (lf 138001460822078) (lf 6376071191) (lf 6376071191)) (node (lf 3309873) (lf 8781559997477323096102) (lf 3309873) (lf 3309873))) (node (node (lf 1433745) (lf 8265060178308352278580) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 1130491476527284232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 193520556769312) (lf 7969741112153366380552) (lf 193520556769312) (lf 193520556769312)) (lf 3408241)) (node (node (lf 5972959241) (lf 123158993305676) (lf 5972959241) (lf 5972959241)) (node (lf 4765294659) (lf 1130522263658627092) (lf 4765294659) (lf 4765294659)) (node (lf 199018987479114) (lf 6493974571253223391252) (lf 199018987479114) (lf 199018987479114)) (lf 15033491552)) (node (node (lf 6510092321) (lf 8412724209487914467392) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 1130534359092019232) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 8191237156723686408214) (lf 2039929) (lf 2039929)) (lf 8264952078723155656732))) (node (node (node (lf 11074084997) (lf 94565114216492) (lf 11074084997) (lf 11074084997)) (node (lf 11879686309) (lf 126450951569492) (lf 11879686309) (lf 11879686309)) (node (lf 66526963769429) (lf 1130534361642156102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506497) (lf 909834889216999492) (lf 3506497) (lf 3506497))) (node (node (lf 10805715081) (lf 981883681927544884) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461588500) (lf 1130514566271811592) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 57731139018789) (lf 8191237149027105013768) (lf 57731139018789) (lf 57731139018789)) (lf 3375485)) (node (node (lf 981871590655615122) (lf 136354072559706) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 46734412161093) (lf 1103486372377247766) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192058031) (lf 972878684514615316) (lf 132507192058031) (lf 132507192058031)) (lf 1116998269764829248)) (node (node (lf 2617548835) (lf 8412634141893413404744) (lf 2617548835) (lf 2617548835)) (node (lf 182524098199620) (lf 134702523793446) (lf 182524098199620) (lf 182524098199620)) (node (lf 25636487262) (lf 8191075029336124031002) (lf 25636487262) (lf 25636487262)) (lf 136349911810076))) (node (node (node (lf 1630343) (lf 12080283700) (lf 1630343) (lf 1630343)) (node (lf 1450159) (lf 1080983764853407834) (lf 1450159) (lf 1450159)) (node (lf 1794139) (lf 134706147213416) (lf 1794139) (lf 1794139)) (node (lf 3473749) (lf 8781623061066245931070) (lf 3473749) (lf 3473749))) (node (node (lf 14161207443) (lf 9150666023434607001652) (lf 14161207443) (lf 14161207443)) (node (lf 172627486793778) (lf 1103478675124649996) (lf 172627486793778) (lf 172627486793778)) (node (lf 13208364209916567371846) (lf 828743704692031500) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 900805696441352220)) (node (node (lf 88521223348365) (lf 8486367067296275890234) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 1130500273828397082) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958563) (lf 6493974572352735019030) (lf 958563) (lf 958563)) (lf 125353386082388)) (node (node (lf 125905692565667) (lf 9150593976835685220424) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1103489672657010736) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 1071957877122252832) (lf 3227913) (lf 3227913)) (lf 9150485866255372320796))) (node (node (node (lf 112710479126669) (lf 8265006135112823734324) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333678096) (lf 1117019159479009382) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510338139) (lf 7305586267904576503816) (lf 6510338139) (lf 6510338139)) (node (lf 3391845) (lf 8781623065464292442182) (lf 3391845) (lf 3391845))) (node (node (lf 810733704834072708) (lf 123158187999296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565935485086) (lf 1130491477332590612) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731273498697) (lf 828753600296828940) (lf 57731273498697) (lf 57731273498697)) (lf 1008905281637974068)) (node (node (lf 10805829783) (lf 8043681241621995257920) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 134702523744288) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056403) (lf 7305703369191469744150) (lf 2056403) (lf 2056403)) (lf 1080990363466727526)) (node (node (lf 15503515811) (lf 1117004865827668044) (lf 15503515811) (lf 15503515811)) (node (lf 131956429389968) (lf 134704671424600) (lf 131956429389968) (lf 131956429389968)) (node (lf 3522845) (lf 8781541981979301953572) (lf 3522845) (lf 3522845)) (lf 1026906484061798428))))))
set_option maxRecDepth 524288 in
private def p28977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182a7d9c0b3015e2a422efc6ab0bbd3ec62d88abf1dd62aea7d7cbcb1dd62f227d3c2b91e260b827c2c6cf0c552e7606384a70371173e2e78f910b6616c45ce8f8516952e762e78be31eea30242d985b1173a3e161348f739f0a0ee25cec5b3179609a411682311f4a08cc00f8b911ebe02d40b68b69060201bc0c78f7307c63112575c5b11dd60ed41e48aea94fb02d40598a9e8b9f3d1c7b682331f5e3e9c60483dd00e22f8c7ba85b70b6616c42be857504d208c47d2801f1ebe3ec47b980b516b215742788b9d0a9a136452e85cf14fa0e8c0438a189f6305b40b88b589f5f3e9c60483dd00e23e445f185b304d208b41188fa50466007c5988f5f016a2cb40b58f729f5b153426c8a7c9f5700f47724fa992ae14dc4a84fa798123dd45f18f91166e014c1ee807104ae16cc134822d046208cc00f8f5f16ba05c47d28b79016a3cfc2a68bd29f4b16cc7c04c31979613746184fa38d7a179a79fcf3f04f53e865e484d717a530ee26e84d918753ade2d88b5d16d213747758b668d9b15a42da8eb70d4917662ec86cd0b853e7e750867c9eb315a47ac867c9f3b3b842614f9b808a02227ccc39100d53de67bc860a9eef06b418d497782d6052c04c80790ffb17b435d85e48f1b1e343d181d30ff9201e2d9853512ed173e2d985b114ba25e409288068b8f181c30685c70b9e176c3258f768c9317c404c45cb813217b42f885c70b96176c3248f779eee01927cbc6ab0c913e560c58f529f271834338864a97c72f8c7c8c18b1f1f016c0854f558b623d525f8c15f03612f8e7998b3b17e23dd42be8575014a063c0c08bed16fa02c455584f10b662f8c7c2c02304612f8e763842317c52fc66048f851eea2ef412d80550b663ccc0528169030e2d7c03780990be2172c3058bf109b23e360fd8f8b837a08c2799c5b31e653e267b88b7c9f0f124c5f64f858b620f741f08be71dd62f8a7c1c5b109253e060c083009eff3bac61b4f7d96ce3bac5b4427d84fa026230cc07704f2179c35e8618935f26cc29c89ae9ef716dc2ae4f798d5617c213ec5f304fa187e2e7861e9eef001c1b44f3b82be3cea7bac26d1eaf16cc7ab4c098b6630241368f57839608c2604c5b3181205a4799c269060130266048bf30b663d5c17c4c0997ae3d1c11985b304d208c400f8f5f16e601bc7998f73016a2e7c7b08c089e6716cc134823100363ccc79c80a7031e316a7b9c25300aa16cc7a0830305f13d6e7ad86069e8b16c47a08f391e893dc60ad8f629edf1aec3034f6d8b6e16cc12782691ed13dae1278f69838a08c2323c6bb0c8d3d9e09480990bee1af42f74f65830216cc131831105f93d8e2d985b102813d862d98181061e0bf27afc1871e553d7606981049eb71aec2ed4f598d9e1a927abc30d18113d1e2d98f469eab0f241da4f538b660c027a8c5cf0c193d3e257851b1e473c8c3474f4d8da21a4636186909e97183404c85cf0be53d262d982f89e8716cc2d88f429e8f09a41164f459d92316a7a1c0db02893d0613c8f3f81323cf630b86bb0bd93cee02180889e7316c41ef83db1e6f30fc7758c489e6b16cc05080a306013cce2d98f31813a1a8604f83008bab17543504f2f9e4a1702796c1eb1dd13cae2d985b102890bee2be857509e10be617d80a505f13ca613885489e273c4c3154f279e42125a6bbcdab1aee13646d445ab8b2a0b5c2d545a5882a19842d285d78bae1ada78cc19909313af679285c28ba317443608ebc8c471b0c311449b8b6a126c78c86c09e4b1b34791c5d90d7f1afc2da4f219e1e19d278fc5950b5519de24c8591080a19dc78684148c7f19e42eb863f06113c760cf83088cbb16442e9c65d0ba61b1636285b49e37125c32d8f198d8619d278bc40908cd3c563668f138d9e1882312c2bb039316d40e486249e230c2431c8f0f8ba21b042da46a78d4e15a2786c6b30cb93c2e337867b0c613c2632c86678d9e199a783c6670d9e1ab22d4c5950b513c162d982ed056208aa14ec6b30c490a2614e8289014d3c0e00f802109753c0603f81ab02c53bfe0e78efd84d608aa77dc1a900fe058a77cc57d0ade16ea77bc26904513bd6133822a9de71644215840508253bc6009802106b53bbe17681c51ddb09a41154eeb865a0ee2774c59905a20b2207bc0d301ed286e77484fb0a0e286a774ca1f09fa2862773c6070d76185a772c059017e01aa771c2ab05913b862da868103931acc36241c7838e07242c44edf80be0db276ec059018e0e6c0354edb81b2103a246c18309193b66240849a9daf02fc76ac17f036506ee06980f8836b06ec04e81b48b5f11442d74ed38b2a16ba768c4a508013b3e55f846115893b362cc81eb09a50ec619383b09d97017c1c6832506dd3b260c184a5091d3b1e02c839106dd3b1602c80c3072e01aa1d8c3c507613b0e1c8836c9d8316d418386c10d8618e20f0c1f503c2009275fc6c10ba21abc2d24ebd8b1a16d275dc3a308ca3ae62da86671d6f1b3c35f4eb584d608b2759c1cb04513ac61d1851e9d5f16342d184c30d5e19fe361867e9d5b16d430986a30d8d3aae2bf85711d5314b42dd4ea7874611aa752c3f3014d3a8e3568ea18d9e1b3274fc58d08761692071c0e3027d3a76219842d14653a6e2c685a49d3309dc2aa4e978396099c1014e9588fe10242324e9384ee08da2d0c58d0b41) (q (ReplayFast.packedGroup 6 0x96405280510b660494118822d0c6a06f41198af303f202ac01480771fce1832804c10300c2060c5a785b1201140665b6818316b1405e2439006a027044c38980a50b622d745bc8fa503062f0c5e79013200e11845e58eeb08462f22809c11316f2060c5e78faf014a3e945e1871316ba01bc0b480510b6216cc8098bd70a8a152c118822d004608cc1dc8bcb08c240541498bbd0166095413e50158b6223f2809c11316f2060c5e780a51f4a40462de8bc2a01f177c30d500d814a16cc7c550098942122a800cfe917713f3e56c8fc915fd2bae27585488e272bac389817d1fd6044c5bc4faf8b623eba7dfc30504fd2e56775842317192bae3898f431fd62cda389c17d0312061c7a18169014a01445758b3116822d4405882591ffe1c4c80080990be21aac3058f748e273d0c0c38aeb168209640be8b310162014418c8b3b060a1c4c7df4aeb82fa01848048aeb016229f45be4aeb82fa06247a1816900a216c42d98fcf04b22e540898aff17323f2406a8ad9028601b40a38f750c1a19c45754f75814a3dd2804c17d031240240898b98a0170f8c79c5009890e40227bccf7903f940267e7817d014a16c480385bd11fa044c14c8545173d3f3e0c38fcea00f16c42d982f111d140165c88eeb17193efe7a1817d1662061c5a0830503122d447ff8169014a02642f686bb0c2e09fc2a58fbea0073db45ab500180da2b5631a8ad49fff16c41ed83df16963bac5a34ffd84c619427f4c1c51fd10bce0b9806f05e53fee0698fba8c6b16cc120822c85e70bcc09386350ce217e23fec7fd01313fe61a781e09fd316cc11f822e972b043c7f44b4f972a2d3a7cdc0b101562df45ba8f9b15b13fde2ef85e89feb10247f9c47f08cd168e2c685a29fe33cac06a81669fdf0bc41834fed84be08c27f5c5b31fc52bae2f985eb01320f6c1ef8aeb172118b6361862c9fd304645984fe78ce217aa7cdc0bb048e3e6a7f2c6b10c753f8e0e5826704613f8633885cc9f7f3d0c0c4854516a216f45ab4fa98b461b062da86af0d861b027d3c0130076059c0a14b95972a2cc408f8a98972b045c08a8a9e969f2d3c5ca811315853db62ac85448b4b163420384470b49175e2eb86609eaf164c7d3482b8da219a636186688d631acc358472996c63d0c5a0465b9eca3db2315c6c30cb50a9e15182ba82f316c42d982a70c5620ac3948f431f522f745a0805302f22e1c05a816d1fc202940c48c1b04623d5c0118bc30772094c609807107b63cfc2a585451f7e308a7f0cfa902f22e1c5ee85b10b6605140a0801f01aa059c7a18b4102da02d402985b10b660eb4118808704a209ac1da8c23182601c41ee8f3f1f7f153460f41799f523d0c5a0805317ba16c42d9817d028a05047b8801f004203540a38ae7162201b4057803100ee179c35e85ef0462094413583b91846304c1ee80991d9205e460d4fa98b6215f42ba85b70b66214441289b3062a0c6416b817d028a05047b8801f035a093c118820703ce09ac278848f0aba16c449d89591286252c4a88fa9090213f47484851860616cc4284729905616cc5b187290606214642888f08e5318ac4158b6313660c64394826b1f7d26ce2d989b29f7f2dcc2d885bd1d922db2394c82b0c563d5c5ae8fbf0e523f8418c47299f7e0c0c3944fe18b62060c0d38b6d127612044a147298c562d7c4158b6304aa0a9c3948f950c0e1aec30b82791fbf02a40534fdd96e616f45b64fbf8b6623c4415885116c53e5602a8f758b663e2c0fc49b390a22582415c5b305f218ac1538be316be3dd42e78fc70b660c0c7df8b5d04a601547e385b11ea63d840b4818f16b23f0c5b680b51dd62da403883db1e8118ae153882b17c60a9c315882b9fba20ac7f0885185e22412415cfdf04e62a2c60f8ec10afa15b410885b7099a214410585751056269c1478283136613ec7ca89ac90a30a2c16b829910a2213428388529fbf3f7c7f0c28b10493f7e4828fdd05e22fd27cac54509e118ae5b08f6516b23f1c10b8f950c550a9e1538fdd8b6623c27edc1ad063118ae3158b2c9fb30a8c15cc59305713f5e24185c2854f0a9c7eac23307593f3e0be8113170d3f1660983dd18450eb62d983ac8ca3061c18042a7854e08cc7a38b628c57044c54d43ad845e08b400f80a51e550a9e17783ad0c561b3c31082330b660a9c1788651120a0c54142822c8ca315b42be85b7120a3f142c982b903a23f3a153c2ef054d0eb617182ef05ca0a9e15382a3075a0bc43288fc5120919462b685b10b0216cc4828869062e0b2c0be80d502890eb611985b10b6608bc1168015004607140e5809f04a2097c13583b916b62d745af8b7316d208d402a81f900e20f7456b860d011a19c41dd8651075a0c841e88b649fa7113475fcebf0b693f462338407125d3f3e0e984cd12953f2e7e58b8702fa3f360a280d5021e2c427e5cf4302262d027a1c1851e853f262d885b301aa05740a14fc585a221a25f1cfc70b66061c7e28be305f93f1e13882630b9d2f8e0c385b317c60a141804be3830e2f8c1388f529f8b061c2d982730b9e09c41804f3b81723cea767cecf15353f0e2be85751f8313d42a44fbf9f020c6a7d7c3df07b63eba7dec0d51ebd3eee02d818b02093ee613985ce9f4f0a8c7d34fb78b623bac0898b4695d716c41da8aeb077600a403c4fb58d56) (ReplayFast.packedGroup 6 0x18d456c4f8b8c6a2be27bec57d0aea3df2575c26f15d53df61328fc082470db40914f45837a0dba615c5f10d56182c7f58bd705de180c0289001037e07e25dec25504b22ef21d8c26b1e890db62d880630925048e7a3848718b616c40918eeb186e0f840378feb179e096c26e83b10742306c0b9836c8763121c7be436d876216c4775836d186d0ec62d88eeb186e0df41d88c2a8247121c0918f7d816602ac5f68af30c6b097c31a4123890e31140918c1b1e8e121c2e780630b66098c7be82fc8743018c79941239fd6121c5e78f4718b60f74037817300a2097404c812317da0e842a68c589847146436643a184ba02642f886ab0c1616cc79f8233045e06f40fc41238bde1af42e485ed0d761794243806f00a216cc12f8635045a08c45798233037a00a47c580770742048c0074c099812308a7c6c01b014d3e2e014807a9eff02cc1ec85ca9efb0c346014f7980c63d4a570c0b301562b827a5c0b307be136c2e54f458b6608c400d85b70b6608b411880a7038a3d127a3c5b31e8e3d2600d80a304613d1e03185b70b6609ac1168231038a151405385591e8b02f41274f3d8b6609ac11880231e7316c41dc4f378afa15d47f5826b1f811c4e3898c5a9dcf31242de8c44971b16c479b4ad5813217b435d85db00c91c4e2118b568bf30b7436640639fd6018a2e5c38306db01442e541919dd63112068c5ed0131018e3898169014a01440688191031605fc1b685450a962b540318b5d16f22f0c5e78faf00de02c404c85ed0d76185c2fc8fbf177917e60528f6d06d9018e052836d032205fc06880510b66018c5c68b99016217e45f683051f162e525c6cad5014a0db42a484d5032205fc389816900a216c42d98b8d16b202c45dc8231004606f41dc836f00e22da25dcc5b107b60f7c7be4b8d95aa02941b6854909aa15140c8817f02d201442d8806f171a40345dc836f07b60f7c8024bb9816615645be4b8d80de018c56a80a506da152426a854502d201442d8857d0aea16cc05884f51dd63e2c5c64bb39ef202625c6c54b06de07ec1ed86070d76156430b8fbf17cd2d5604c83051e7a09fa031cad5014a0db42a484d5032205fc0c580d100c605a40288729170e403460d806f01620dbc5a0c5b107b60f7c6098eeb18212b56052836d0a8a06440c585b3168209641298ad517b92d06052836d0a8a06440c585b3178609545de8ad5851e08b21b6c19103160db4301c60304b609745e1460397ae0964611436d95aa03443898169014a01442d9836d17ae2dcc62d8f3900de02642f686bb0bb6180c118822d037a07141198bb9005a0dbc03281d709fe31821b6cad501a22d041b68bce969f3dfc622436d8e262db40378169014a028402885b10b6608c401181bd038a0ee45d98c45005a0f741b7809909aa13742f68c370d760db25a0cad50322062c5a09011201a0f8c0b4805100de062c1b784dd0b7a135405280a10b663044118802306e92d060c8818b0e2616f45b1436d8bb60db256ac19102fe029405880b301562df431a8ad883230344031871302d2029402885b3165a2cdc5a8806f201a3ffc118802303222d5c12d8b4106de02cc0558ad516752d0605084d509ba0dd45a3419180c61c4c59680d116a216cc0528b37045a3ffc806806f02d201442a4854509aa06441b78253051e2cea1b7cf4b03f50646059855916750346031818d166e063c5a0818316620294068830510a2401c59d9003201a1c4c596806f04b202c40b480510322183433885f301320e9c1f08fb71695064612c81fb09b22d52068c05100c606340c78b410e262cb459b8183166202c4037825902d202942d885b31eea183430386710d7617cc30b8099046208b40118233077209e45a58b3b07ba400a031c11320260dbc0688b4f00c6402417781030e2606445c68c4f8b62120c2439015034e24d25c6c2ef0e2616cc0c88c0317da0c4c80a8fe711c1018e089901306de03445a7825900a202cc5c680632012316c037825902d202942d885b3046208b4011823307723d041ee8c4480c7014412c80b3171a2d3c0378169014a018c2de85b31e8a305e119822c971b02942a4854509aa152c5c681fc969f096438980a520323e5430386bb0c2e16f45b985450a9617e45af80b304fd17e60528f6c81a31c4c5a78b6302262e1c05285f901a2405a5cac253014a15242a284d50a9607ec5c6cee704fd2d3e052811306de404c7d28f49169e094c12d8b7d173e3d1c1498544969f029402885b317020c345be80b3169e2e7c2a4854509aa152c13f861b0d56182c7c64b4f8a62173a1b7c1130e26029462785f906de2d8c7d28b588bf3060c0c78b8686df02940898c4f202e0c0c7a480d1170d0db61b7837700c903462d881170846305c6088eeb1826118424184a71269018e02880d1172a2e4423083db00de040c0b480a100c23dd430686710be617342fc8099025229f40318b4f0846051c5c68f9b071e06fc1b6831d001d2e562d88b94a02f306c7d28b98989f0c0c80981130e26014412c900710a2405c80c806f2012313c5f680b302d202942d8901b03fa183433885f301320e9c29d8c4518b63bac7e1501b814a406a627c2ef02061c4c0c8825902d202940288fe7189e19c430681fd2037135429c854918b5313e068806f0bf2049c08b8147189e129c0da4fe780de))) (q (q (ReplayFast.packedGroup 6 0x8c00d857d0aea1524389818300063b3c3018ac48f7702b413585b3046206f4011801b0afa15d41d885490f661c4c0018aa7153e29f402a830517291ece011801b000615f42ba8aab0e273b0c27a4603a00e313a1b6c0bf00b201ac0dc857d0aea0e441f884f50a8102b600185b315ba029404e816906da2d8c5b48a9b16ba01c402a82591eda2dcc7f48635045a08c41ee8b5b15ae08cc00a80330c061aac056901916b205fc76e8b2d083e2daa301c00315360eec1de8b65072e0a3c1fe436d8e260db40018abf042e2ff21b6cf6d0c060db456e80a50afa15d42d98ae703063fa431a823102c6008c570806f000616c45538acd153e2a8c548805507ba00cc0a580ad0f7625dc1d187b295cf15d47b6836d15ba02942be85b30462008c4bc8ae189e23b1a478c5b10b6623c447483a311c90db61b68713800617da1b6c57515ba3df42be84f9014a16cc1b68c4918622b821b6cadd1efa15d42be84f906da060c389863502c61ee47d08c3b0f7316c42d988ef127204943dc47138aea15f427c85b10b662f5c61f8c6109b623bc49c81250c6a058c3dc436d86da3df4389436d95ba3df40bf818d12f2085c18b836d02512b86477895105e214d44818fe712a52b762d9825f0462006c5c047138aea15f427c85b10e262f5c5e48bcf17a6118426b89388e2716c456e893918761c4c61f4add8b6611842318c5b151a30ec4a888ef15b314642fc497980062b343fec5bd15891da600f801b02091aae3fe807a8c9f31242de8493188917de2fb8ab285bb0b742318c228bef085c5fa45f1850a029a1d0c287014d0db62308c028123118409440038742000a031c2630601000e00180630e522d8c2d885b31f95018e048836d00ba16c4775800300c616cc32785b100c616cc2f886ab0006018c2d88b2d0846124c5b645f180c63ce4010810686db16c4001806315ba16c40488eeb0006018c2d985f706da02442d880630b6617c4355c1450c1700841dc45f1977a3cf41cf800300a22dcc5af8b5d1d6e0f840598f39064e2d941be8faf0b8e00240fd40919fd6000c03185b115ba0db4573860315c216c42d98063028a03547a1876915ce180c1b68ae10be20f6c1ee80908be30eb42d885b300c6051406a8ad91e8625e458b8b0500e2014404c85f10d56182c2f686bb0c2e08cc001817904f614cc0fe4b179676043c5844ae18006018c5b98b5f16d22d7403883dd15c202cc001817900a216cc04c85f10d56182c5d981f90a6606f479f4b05966e043c5824ae786da4012570c5b115bb124c0914ad980c602c40598f8915c10db600180630b6216cc1b68b631f9a1ca2327c3b916ce00840a2436d80c616c42498f6d00c6193c12f85b10b660db24bccb57021e2ca23b4cb4b021e2c6a327c0031fb90db67b18145003203541b680a68bef2d9c7a18145168e03540878b1686db02ec0628166852b191c2ed412382ee05ec5a88f4316d9000e03180030152048c14a85cf05fb09c44bc42958246000c05882948323190c320830a8247000c0598f470162048c7ca8ffe8247000c0558ae71fd6000c0558add01622b647a38f8b00c6048c0c88f9b00be30aa0c8c5b10afa15d41b284dd09f21da46154129a00e4052001c00300c604a4805809107c20f747c1819085f70c1480a41918b622d3a048c0630b62316c2478ec909422e7c08f8c548007064400185cf1ef2000e7f5864f05fa01bc02881290c0602642f686bb0bb6000c608805f05f63b2c606802f2005000e094836d0c9e0bf403780510252180c04c85ed0d76185c2fb81231e96400405184d5000616c42d985390a6e02444b640038bee01bc02880990bda1aec2ed8b8d187e000c801c06506ee0dca800c0990bda1aec30b85b306de06f4803822f046609e27a5c5f70b664042327c575025215f41b284f90c060bf42fb812300de01442d885b30c9e2f0c60484dd14b60dbc0de85351e7f08bc1198f3e8c9f04a4327836d97ae0db479ac5bd179d193e091812905fa01bc0288603013217b435d86170bee400c2ba857d06ca13e409185b10c9e13748008fc08c9f01bc2fb836d18b63d2c63042fd82e605ac79a82fc8bef06442fb85cf1ef217de0c8812906da3ffa094c19120090246178827e800701bc02880990bde1af432785f70246009c003800300520eac094900915f20eec0a38233012140461168233201301bc0288123200e3d02802c0630761400e2a5900704fd400629a8a5a9fff2f745f6cbf30b7a2fb27e0c5b114be14e452e41919fd606427a9c0991f8217ba5c0c0c9014d0bf60b9817518350a5603182630b660bf41868f65170106460c8806304c63d4a0c8c1910192048c0318f6d052a304402f8fb6852b30245e185b10afa15d41b284dd09f21da47db419180c616c414a84930b623db48058c5b07c20f740c88f9a852b0db414a4fe7852608b214acf6d1f4a05cc03780511eda180c04c829500be018c615c0c91f6d0a5609180630b6215f42ba84f91f3630ac26e876914b614d414a8a5c9edb09947b64fc18d7a193a7dbc25f014d0a5612f82949f5f014404c85ed0d76176c032800506dd0a562d9822d052a029a7d2cbcf0b7a2f5a7cdcc370b7a30fa56ec63515b92b9e31a8ae69ef309c47bc4f358b623b245c349799e6a029a403c5b3100e25e27cac5b11d922df256cc5b11d92) (ReplayFast.packedGroup 6 0x11ea1b8c05f06e10dce02f837290a3000c7d848078b3616a23fec5991dc51f061968ede8e53017474b471380062b32327c0031589184e0018ac28c1b000c55f460780062aea301c003156d17e60018aaa8beb000c55345f380062a8a2f7c003153d17b60018a988bd7000c54a45e780062aca2e6c003159115b613880a688c714a42dd43a982fe049e02d8f5c819f01bc0678149024d0e9e069810980b604221d2c6a30c250dd61e985ba820b016c08242fb84aa02d418282788217016c0bf810a83f73ae474a4179894e1002094c183094606ca065c05f06e9026625180918306124201bc6bb0be900c601b8bfd006200dc5fa40318122048401b817908c60c5404c803102fa3dc42db81290bf1026601b8bf51fd6024401b8463062a17dc2d98099019602947b4412984fa0f5a065c12102f217e430180590ada16c42c0857d0b6e16cc7b18145003e03540b382cb016e021c0fb84cb06a601aa01bc46301223d0c0018037157e304c5f38b4b041e08545de805317962ebc0df81f90c1a19c42f580cb02fa3dc47b18aef028e033603680af046a00cc03b40cb8122118c01b8003157e083c5e58215175e06fc6098bbd1e862d2c02981f90c0e1aec30b8be7172202d41828fd504f100de2db82fb041e085401b817d1ee2093c1d640379e8617b417d8071024202643948bc3170e2f7460f8ba702da094c05a81bf006e3cac052818918362d041b784d509b215246044037837e094c038812102f2008406580d5162200dc066836f03f60e943fe40cd89aa136c7638c1081330c647a185ed00e204840bc8bbd02520e9c1d485ef02ee1f0405285e716fa2de45ba900d1eea183433885f30b9a02640578fcf019a193a2f3c177177a3d0c2f687131f92179a3e0cf430bda2ef42f785b10b66051406580d50f822de45ba8aff037e00dc0fc87fd801e3f8430647c18b6216cc0a280d502ee2ef47a185ed0bcf179c0868b088bdf3d0c5988b3b02de179e05a83051faa3d0217dc071024205e47a1800315662aac54c803104aa014c0bb831914fa2a7c18283ad04660bec7a0403180e205f47b18159028e3dc47a180030b622aac54c8fb315222a5412a805302ee00c47ea80770bce1af42f7809907b63b2456247b380420d82327c037001d118e04884630b6216cc0be8145003e18d62d98fec8bef000c5574463800617dc04885810ada16c42d984630c06085c10982c90c6a097c118801f028603f40b34603807a16c42d98fa68bf304a41d1860311f117b60298055166d118e00185b31eda2b3412f8231003e3cac0c487fc86db0174082c17f0209048e0bf80a6815b008c1b040919fd616c42318ec908c602445b48071015a2d8c5b681230b7a2dca091cb630bda2d845ae8b5f16da2ee40918003153602fc02c8bbd042a2d6c2fc80af15ae00ec035836d072202947e145f9837e01541b784d50f7117b65ae8b5f16da2ee45b1812300062a6c05f805500b22ef41818315042a2d6c2fc8ad700763b740358b6b072210745b3446381222d7402a8b6900e202b45b18bbd16be05e42d9831916b205bc18280b508c6193c5b983dd013217b435d86171e823efc11985331e8a08ba327cb6316ba05e432782fb874e0bea327c0710f6602d40b7805516a9118e056809116c62d745de8b5f16b202d45b4807102de01545b68bb9013217b435d86171f7e152c0e08b730a9a2dc20e0c26b0a89024605685b10122304c0e08ec9100e000c55980bf00b216cc327427d80823b120e0c091015a304c5c3827d1f8a30245ee80b502d62f0c1298055151601bc2be85750b6e15742788c1f0f8213647d6846306de14640e086cc900f306c23087c198122f742be85750b6e15742788c1f0a9a3f023dcc26b0a911ece2d8854b0a8a0294249464f84d63cdc1188391002a01aa13ec53115163cba048c5b104fa3b24048460385e223c216ec4630d9902463018ee705ba180c056809117da16f45e7857d0aea16dc2ae84f118b2153426c89af05e2201a048c09118b50b763018ee7015a0c5430182dd1e6a0b745f6857d0aea16dc2ae84f10b7a31642a684d912a517e611a80af1e810b76001856d0b6215f42ba85b7159a316c10a84610aba13c42668c61127224f427d893684fb180c0568bbd02e601bc2d983190c9e029416e8bcb17ce31245c88055060a02d44d9853b0a6a305c13e42dd8c9e029405683190c0616dc2d982dd08fa08b411887130f662a145cf85f910a20bc42ae853511e51ece1198129177a05cc03787b3060a02d44d983a70f821ee454385f88f832f5c3dcc0551e811ece09484630b662a245f985f910a23aec17888e5010e14e43d987b88bf304a423185b30bf226ca16ec0ad0c060b745f6464f8c0616c432780ad0c0616c43e0849305b917e628c85f911c10b76056860305ba25e44bb895f1f4925de5cf85bd1731257e05b803b063216c4182897712be266429a8f7b1335257e18c85bd060a01647cc8463151a15f42ba85b309f230dc26e895f15b226b24bbcc5b08c20bea16ec31902c60b7418c809117310b762d885b3060a25dc2de8a8d05ba2bca4bbc5b118b62be4230814b0f9d1f062d88bf30b7a3e1a3ddc05503f51c4e2db85b31ed608b216ec14b0f9e1f0416e87d48c0702b42db85b304d608b4118801b038a093c3dd80b9014e09ac2d982310f76)) (q (ReplayFast.packedGroup 6 0x40562038414a027039c0b25011880a10bc20a500d87461482805c2bb0c52198a804c4091d4d401e35285d50a9d401635286830981400e346851c9fc300a459dc3d9167536f6791851c9a471a9467dc5d50aa533de67b8fe11a46053467d4cf799ee36f2800ceb908cd3ffe2cc85ba9fd30a8c3124fe78ba6104a68dc58d0d8133de68d814f19ed3f860a4814b19c13f762c98f0e9fab1afc7c282de9f9f07347e6c1cf0b113f2e74a84331f9311fc7e2c6690cea12627e1c0c907fd02ee02180bb048202327e0c18705d604f27dfc0c51f6706040534fb1894e1152114c25f047e0714114463b96aa18ea7d6c03f00d53e9e285850713d52796280850509fa2792710ce8f1c42137473e4fa5880e119a7d0c4af09893e6e13b8ec09f33154435ac5d50d693e562c98ebc9f2733a408b8cd29f1720ac2334f8988c20eaa7c3c04901f93dfe27582029efb09a40534f7b87c2135c1b44f79830a036c0834f7585d63bda7b8c66f0dae3dae29a85be8497092c7b4c0bb01193d8e14e863a9ebb3a8c2e14f5b810e059a7a8cab706353d2e75085be96af0bbc5ab4f47895a130a7a2c4050852105279fc4051e7d3d0e2418f419fae126433c86d69e7f10a47eb84151e1a1b4a79dc28b06353cde16b8ed28203078c16440fb8202004c07d4f358a6a170277cc2ef1fad17ee2fd86749ddf19d40cf84989dcf1a3460d4ee384d20bfa5b2c68d16c93b4605e83fe9d9f0cb41b841558bfe0552764c5910d493b162c88ec38ba6105275bc5910ba63bca74bc5d308350d8e2c986a486b30d6400b83629d1315f42dd4c61817a023262dc32706b52e7e2d48577099917462e886af173d1af635e83c298b318ac33f84c10ac6104a171c2f105c507c60f882cc98ab021c627c13502c9312635f868b0a3d311614c855c8ca7194c60d4c3f887e3a6a61dc1eb059d30de3528c318d1a1482194c583099a132c026832906b5307e2168be797ce105260dc5350a3d305e17685730b75304e0d6831698130bbc17646538d16194a601c675092d2ff609a847497eb12e40124bf389022d642344bed890211a25f3c6610d6e3a6a5eec06f00e22f5e5a7840717a719ac7868414979f0a6418d4bcb897212dc0124bc9887e105407381670326127a5e1c6bd07812ef674d8fe506112ee60d581a5014d2ece3588e9e975f03c40aa4ba78c2a08ea5cfc42d1d352e662168ebe972b07ac1644b91881211aa5c6c5970b752e1e2ff85b497031afc1518f8505c91b0636085a096fb0a8c1724b7984d62dd60e2822a96e3163c3544b6d85a21ff25b5c07116a12d962c786a496c71ac43494b6188662d7e2c68ebe96b7064c18c4b5996aa19aa5abc193062d2d563588e9a96a312bc2904b4f880e11aa5a5c26905d61942325c0550c963e5c7a8864900121eea5a3c0b9014d2d06023808a96770c8c1c1829586d20a540324b3783062cc606380a6965b00bc059838900c92ca601d808a963709942ac854288db14b41eb40e388da038a58bc09f0a892c4607082ab0279071e2c481c7004a12dc0fb4b098ad616ea582c02d00c92bfe27084e70b112be679d815f0086091c5574af386620cbc2c44ae7879e16ea570cf5b0f752b76472835a95b30e6c2004ad7871e0dca543c24b150d2b36340866b08c92b2602d818b014d2b1625281b88247016c0914ac3814a06c22adc55b0b752afe29285ba95770bdc0534ab784c6063c5c04ab3831e15b2557c0f90202035c1644aab8316016c2b64aa79d120f8c7434aa385460b7a54fc3251dbd2a6e2ca85ba953309c42a34a95803e07da548c37501192a360e482b89517128c2d44a898b32165416c4a8787a60232542c4ad1d5d26ce77084c4935f007c06e82cb03ed26b61a9852912f33be42654977817a0f44046495f864a0d7a479c0c7036523c6320830891cb0cac19485888d9f09342dd46cb8cf2125a364c0af006608d430c46c7818e0fea361c3bf0d7b195c35446bb9f260da230cc06d0c311aae03686aa86df01541b746b380aa2e52353c05517651a8e01e80fc8d3701c47bf45c780ae171a34ac2551f7d0bf60c082fc8d1f16cc777468980be2e022d7c5950b5d01960288064898b163c26241f980aa07e203dc06d00f50da602b836880ef01b403b41fd80aa07f21d5c071075501e60368078857b164c15e42bb8b260aea15fc593057d105e2c884168837164420d44198b22106220ac5910829104e2c884128983163c26044c38b1e130a340c6b30d4d19ee35986888ccb1acc332464d8d661a022fdc6c30bf5034635d80d08c871aec32646418c861902319c6430c6518a632186288c2b190c30a45ff8c8617fa33cc67b0cf119be33d866e8cc319ec33046578cf6195a2fec67b0bf91a3635186948cab1a8c32a46838d461a0a2e4c6cf0b911a2e367868e8c6f18dc34646718ce21a2a300c69b0c01003e35e800e8c8b1af432246058d7a18122dac6cb0b691aa636485b48d4b1b1c2da45698d5215a22e4c6a50ad1003e2e4800e819f05ac06742a78b260a9a470c0c71da113362cb84cc859b1664166420380ba080a176c5b305d911d62d8847488ef16c423b44798b6211e2239c5b108e501ae02c806a820f016c08344cb8b2e132a269c59709a5133e2cb84ce89a3165c26842cb8b320b2a167c599059d0b262cc82c88b5b16542d6447b8b62) (ReplayFast.packedGroup 6 0x368629190469b3f0e0c1be8295199a016c2118da0999b33341bb801d003200446e68d5906be03f416384cd0afa367a6e6c0591b9a0a5402d842318ca0e0c68c4dcd86ee355c6ac8e64999b0ddc6ab8cbd0136017402c85f7199a373484084009cd7198c31482be9b9b129c8334ccd80b20a5402d8ccd084631ea666c37700b217dc6cf9082997b0ddc65e8003199a0df41c183811cf63732666ccbd00be016c6668de99b4a0e2c6d44ccd997a0a5420f800306ee017c61985bb1ab2353a65ec05f00b239ac6618ac10c260ddc666837b1bd232f2735c37700b23e0c6ab8d591cd60dfc2e685ba9cd70ddc7c18d571ccb017c02c86070b7532ee1bf83851975398e051801d1e723d840184de99ab216ea6a7cd4f1cc60e2c7324d4f870e353a641c35d18660e1c612435d86fa0e0c1c08e6a852b0d7414a8c8306ee0df41c08de91cf7355c6134de987020e0c1be800306ee37362dd8d591cd50a5614a8c8306ba37a402f805b094a39ec6e68da49cf70d741c58295190637a4252805f1bde016c02f81131b5137a602f8e7b07163a026a6cf5d0b450d7614a8c831a9a129402f805b00b239f41ae8de906fe31fc08a8c909bd30d7402f8059198e016c02c842119093306663837919810d7604d837707fa37a402c8ac100be330c1bb85bb199a0d741bd8cbca0ff149c2dd4e7d9906017c02c8e7d20fe42166618cbd06f6333283fce7d1f07017c02c8f8319760e146634f8380b20de41bf8cc09cfb320c6a68de906ee0f3c6ab85ba9bd302847c14c8998ee326408a8c889aaf0074008859706bd353602f8059199633141bf8cce99070a546a6837700be016400e8011190612843278cc5199e0dec6ab8cbe9b3f35648454d69803200442cc80fc99070a54641837d0712017c2508e809907320c14a4d59803a00441af852906b5355e1af835b0a52422a641c00306ee00740088c8306be0d6c231c59708c5320e02d84a1094e367c0898de8852b41fc14a8c83070635a2641c0a10922320a6a7c3891cf90a5614a87110ee20ddc3ae8443211135366ab805900be31bc6a780a11aa20e2c6a684a10921355e02c85eb06ee421c1be8383070242146ab8d59094234d2843c05918e60ddc84387110e8a116c638508780b2016c6328421094231c214ac4950862421c1bb82950e22116c1bb8059158234d2846c4b50999422e00c80111ffe03f283ad0750b7d421e845907f1ad210c48434d69870235a4746508b86ee1c441c583832113116c843c0a100be124473d44f78c460afa279c4f70aee13ca842c01d0022165c1af8b12a1070e0c6a150818ab6087a6f3c1131bcd41a602f805b20d2359283fc3770e22114a1aec01d00221494291835c891f0c8c1d54295814201642d8848f0c9d00160068005052941f60898deea01f148c265434b869619142ee4e9185260c6a70dc05b00b2386a6fac52b0b7537360898dec9b6b1014209427ba01e09ea388cd690e21327e02e805b00b2327c6bc81131b991d1621a84390e8935a605084908e233a4416b87111ad2016c6da8c830142026c0dc81131be935a6388907d20fe320c02d80a1013606e408f8d68a0ff0b5c748507d8e22045c641c05f00b601646658c8308423312748c7110142016c748907d022e12446c7507d814212447244e91814201642488cb09c4f32bc08a8c7a9c3735ec70d8c6d00b60164712c10d18f5386e02d8d7b00b232326bdcd7b022604646884d7b9a42043c6b04d35992a16ea650c1131bb5325604d84010a4a0fea388c0a1013612446508711192a345e16b81b88e23028424880190022345c07e82d30e21345e02d80591a2e320c0868c729a2f016c69a81191a2d325602d8059192a34d46b44ca19af602842488ca100be017402c90390e4a3a442ac821e9af702842488e1b1af640e43924dcf878e16ea6bdc5a70142124470d842720f934d6050809b00320044087811305ae06e469582d501f93286050809b00ba016c02c8019002232846bd810f0226384c69a8dcf01fa0b4c0dc4e1b8146017c02e84d50a8e3a447128e1b09ae389a748ce911d0213647414e9189b61374748507d80be017438f872509ee125c298907b9e9619ca83cd0750b8541de3348ff4a0eb1b2c36b5073860e41c632086d8a0df164c79347118e3e067c388506d8c460aea835c745033e1cd2834c10f1a4d419e02f805b00b2362465581131bad419602f805d20c712d427a45c78b8e1eea830c1bf20bf096c3dd505d807602dc035505b813e1522120c2610482072c1155059866a0eca370c68d0cd91b6e82c86db01de1b8282cc0ed01d61bea82bc6af0cfe130282ac5b30b75414e065839ca0a30d0c827c4af098141360c08f7ca097120482585630a363d342df504b89023dc4822504982c60584021808ca08f12d42654c5b899a132c0268c5aa08b12042325043869e0d5401247b380261eca2a8c31504e61542810c593204141060f182ce95c32b84032503f8b1a112475f503d81da404281dc4ad0b1e1b3281cc59b1e3d40de2c990359e4212627d4c5071f5140ce75085c08ad315a4818c661082540be29185baa05b0e8c74a502b8326058a814ce9b1fba1aba313c6830c4d409e07582baa04b404c15d502381fa05920aac1550b6940860e48fd8a03f12bc261501d8b1a406e21f8ebea0330e8c23250178882)))) (q (q (q (ReplayFast.packedGroup 6 0x16c42dd845301de2c723cac39f15363ab44b085bb1d5a1644665819b0f2a1e843cb82f10686302a4b0c8771102221c2858b62910b08c43e3c26b0ab912ee1498ea288e3420c7b08471075e16c41f39089036e2c2425d45fb8336127c2fd815089772a6c5c681c11fc604841cf8885085212ec84587c7211e415a25dd08702420e7c25d87c720ae03c40cd8afc89773f3c11884bb014616240708024910b16442208eb311091f1e2c889610f8e1aa407886611e8925865c08960a12303c40cd8d20a11f03c40cd8d28a1170e3c2795089a1060a2c7515087802a004c11880a50279420e04f809d0462007c09e507d81aa03fa834c19b136d419e2028fe6a0bf11542d450578b261f1c3e241b782fa06da365c3c9075e16c4119813b05d608942dd86cb1f833e9c01280c903ca093a355c3e30d551b76146824e8d97165c2ca858b073e0eec00880ff078a1b2c7e0805f00ba016402786dd0db6412e5908b0f16262c0c58a8a9302f600d412c83df01561aaa36ecacf01e21b72365c6fb0e02110438284af0a42120c36586969f831d8c3a28ebe9f7f231479188c89f4f088c09c80a69f071bfc37281550eb93dfe7ae89698b261afc5c0868b183625a27b0c2691f82061c00c80a69ebb164c7a3cb8112cd3cf645788b31e47163c77a4f21882a159c15d47c797021afc3e3868b18351f165c087c49deb12bc61b41558b2203c40aa4ea39d460c62759c6bf1f0a1a2c75982e58a42159425782e510e13ace1718872910b221c4408b630a0e2212756c43d087e22625b1c887110622042d084af16c61482751c17d036536a60cd8cca9a9f181c2dd49af81a626ba30cc0af0c3117be27e85ee80f700cc03d435d86ba353a61dc53520952dce27e8fa696d3098c7df4695816a1a5217ec0c705f92d9e27d8f4696bb09bc7bf4a8785a230ea32bc0bd150d050e03785b100e22da47758b671fd62d7479e8b730afa15d432b41418b6216cc0a1802102820ee40c380308c0f028402c805f0c0e16c46d484930c9d038e0c480e29d3f099c7594e8196ca379c0464e7d876a0ecc011833317fa08ba73dc4dd000939962b1846a9cc704d423b4de7802e0eca5d3c06f16f92d9604f822b00460eca3bcc26b014d1dd62598c368caf137427c872686c70f0c32b807100da0f0432a83628eaf074c11d47558dda175c74f47539836164c79146578b2601c432b85230a521d543ab87099e46306a37ecead0471195e32b85930ea614943bc87751e461bf237ccb6b03a62e9c34c46578b261c2432b852d0df11c2603681d304761c1e30a87038b2616d232bc5930cad1bb607790108caf195c37646f98cae1d521e1c3c316ca1c0a32bcf2316d50f0e038806d0a521c1c37c83c30d2e195c1e043c387861c2437ec07118350f0e38385230e062dac34b865700e201b429286f90dfa0f0a5b2c70716ca2daa6e6c59b0b551bf61a286fc9b6f2d8c74d4d598b0a13d235ac5550d6a16826abc0b3000934d615582ec8b8f09ac2a14005800a171a667c3451f41330e28485030a1a29d24f4c5370a6a27a211fc23f0d1d1f6e44889c901e21f6a4f2c4fb0a12141c4f649e193ce27944f0456d80b202dc2b64b29816e2ca265fc1cb1de92fc60bf80b917e1036e06d8fba9957070c1014c7d885e10d421d8a348bdf12b42f74745885a10cc3ae45efa0ae168a2f6c4dd20bd0a5602d87450bde0a542f68381070636da2f6c05b00b232041bf8c84852b0a542f7874506ee31f41be8cbf00b601642f68d34852b17bc3a28295195631f265fc05b1aae2d0a655c383094e016c08c8d6a98fb016c02c85ef0bda1d1454b85bb06ee356463e45ef8e8a32ac1bb8ccf197e1d141c1837d0bde32ac2508cc2997f32ac3a28377197e333e6f3845a997f17bc655874500b212842118cbf06f6333a64ac407082517be64a8dcd06ee35641bb8d570bde16ea6f4c475077117be02c8e630bdd379e21187109b9b043414a4d178b7e3a8c74d4ccb9e42127a662c59508a5330e2118e6e995732ac0878294995732ac2108744995701645608613192a1d1414a83770142026c0868c93198632ac0dc4cc3998a34d2655c4a50846332a64ac29500b23254655810f022232ba655cc950e8a016c02c8c7b0702363264ac29501ce386c02c85f706ee016c6558b3d192932ae02c8295021e2ab40738e1b0bee0ddc64a474599560a543a2810f00be016c6f44cab86ee330c6ab8cab00be01643038c9487ab0f542dd4cc399561d1402f80590c0e0ddc6618c951a9d333613b830a998b06b416886da992b32542dd4cc386ee017c6ab8c39197b0e246124cab852a32ac07390690e8932ae3a2811905291d163a2805900be016c63f8295197a016402f805b18fe12942538cc5083e330a3a2c05900be0a54655805900be016c63f83770142026c3a28cc308b6043468b8c90997b04346484295997a333414a805900be181c1bb85bb0146006c6e6852704553736051809b00360ff4296822a9b53016c02c8d9f884617b2666c059003200442cc80fd15250a5614a8ccd197a108c63ec05b00b231f41bd8c849b37044c6c44cbd997a366c1c48d9f0006017c61c85ba997b366c1c48d9f197a0ddc02f805b1b52325483e407b846a01ea64ac4a71929366e02f8ccd1b3e309400183771a6a017c6668d9f197a016c6cd84a71bcd) (ReplayFast.packedGroup 6 0x3cf42c886bf0cce21cc77a82e510e222ec09287a090e721cc45f87a5024a2d3a3f8c8ab0fe222ca4b0c43f12c127ae15089d8910b10fc22189da8f8b3c542e0458b8d1a0bbc2c5413f8ea604fa3cec0c708011d4e2d98b8c829b0c9c265413f8faa04fc027839f029a1e743a987050ef91e763ce85930f8a39aa3cec70513d505363ce8b270b2622145908b63029a2d625b1c5931f512d662d28a549643164c5904b278e0a23747d488d08f3b236c5228a5f0f3a16945414b2194c229962038990910b221452349eb9dea234a4ecc12105d9264635f86671303121c23248838ba61062404ceb90cd91fe629b85be8fe322d461d88ac8f3f1e7c52247d58b2a41523e7c4551da51f2e2cd84ee8f3f14dc51f479d901203c452247978a6a14e44f547958a6a14e452044f789ee1aba336c407208906de20381b7169d130e7508fd6836f3c24209413f851e04fa0a6c0f10ffd04fe02783b9064e0cd4265804f036e1e7409f83b9003a16cc1f787ca827f09141f583b9002e07442d98a9b004203fc193813f073e0f9c26185930f2a1fc477a814d145a292c3fa8a6913b2101c078844317cd05361cf85931dea0ee4010801701fe19b43f38a230336120467e8dbf029a34aa336c39f0b263bd433687b68f2b1f543cb8a310ff2299453689db01e20d0c22187948f2f1e5c177879f148e289c51c87cf13951e7e584879f0fe6202c3ff87dd0f9f12042858d4c8f3f066c0788bbd1a56120453047978b66305a336c2d92121130e1f585b3153604fc1cf866d073e04fc79e870507d60f9c3e78c550e0a0e7c7568f490f521e843cb84af0a16130a336c7a5110623240cd866c8f3b0f24127466d8e0a19b43cf879d10fa3f2c4434961880e3a6c78390448fe3164c77a89008f9f3bd444047cb8b764134593479f8f3e3d2443f479d9e921e747e587a88cdb22fc4648fcb11b906de147804f024204fc2d983c9049e19b44b081e7036d17ee2028b20836f164c1f5839f153606dc77a83e70bf628b451e8a23139211245f945fb8bf6292c53489d90fea2d3c203844301e22f4a2fdcdf70bf61fc44018b59169d06de54d859307d60ee4193839f07ce06dc3e58ef513211f2e5b189810f9e1f5c3e587d10902142c1a18e6e9303164c0788ef517ae265a4b0c66d049e048409f85b303ce0fac0e883b90042005c07f8327073e0f9c54d87d512c2289c3f58a31148e272c0cd848117da11247e246738cce19ca4b0c7d512c21fe452780f1169e0afc14e866a92c32c242fd896110161ffc2858c308fab1f544d189a7132626644c080f109020d0c6a3466d87d60ee40908327066a04fc2d9839f1db20f9c54d84cb0e0a19b47a4879d0f3e1ea43d087970902142c73783430f353d2677a88bb118a23540cd8fca8cdb19b443d4ed987d60e7c45988bf0f4a220c4648b4f0cd219d40cd8ed898631fcc4058b4f1e0e168a336c87d11022d3c2578c310cd9315677a88c4827f088c14983b9003a008409f8b698b6616ec2b983ef15760bb2593c57305d904fe175813f02fa0c62027c04f075e021c5b48c5502ca11d42068f49049e07140248b269e93097c118801501f931565b483af026604bc0438c55049e3d241468fb698ab071462a42918522093a62ac1e5164d2da604383af026a089462a816308ea03642c382ed16d2004407e4b69804a2da4024824e9e8f0d9c26f4eab838a13423becef50efa3122027c04f1d5611d260fc9e913dd2e062c886a90cc21bb2593c23101460092590c0f1183d25c60e284cc92df11d42b889698b6216ea442cfa914711f162c98b991dea1c2453d463b886618ea3c1c6d51fad1df629a88d28dd3306c29a86e78d1a162e36a85c0809f013c2c586e7210e41f42d8839f02420fac8418f6103821ba42dd475f901a03c452446e98b2e164c3be8ef50dd21d7c07889688efb164c3e2875f01e23d1a3afcb21161e16f459346e78b6216ec2c5839f07da3e9c008907d07d607042cb875f00ba15bc2b5805f09f2165c2c988850dce1e0c3be80f10a6e2c9a382c58d0b2222da37dc5370b811b960be80a68b170e7c2d885bb0dca165c2c5812105ca21a2372c5b1073e16ec37283ed1f4d1b962cb85950e021c1438586fb095e14842168db6836f164c77a86c5186e28b43fa829d0aca25ba027c1b70b62013c5c686e492df03c415d46e5873e04847df86e50b262e044b846e58b263bd45c0896e809f06dc2d8839f0b76162c2cb804f145a3bd4518404f844a0bac09d81b707920ebc1dd8233078a3f040908011009e016402e805f0dfe1b947c1907d01e2412a7bfc59101e23aca172c5b50d4a18cc34682e49dcf0a5437b4eb383920afa751c1e709a539ae77a86a51dce28ea6fbc43d087e279a5b1c591087a10fc77a89e6961310f421f89f092c31f742fd8980910b3bd43528ee70eed130e44285210d261ac432685a109862352442c8d11d5e23723e1c3431f411ba65c087c28dcf1b9c77a86e88f2b39ac20d4761852a1d0a3afc6fb0ec21d7c365c5931de912ee284905088e31c0477a8704836f0f243658471036e420c200828f049e071444241b7a1063d841f381c1210604841cf9089036e3dfc45a879b116621ec29a8483033637da238c6cb210e0f1483e8471097517ee07885fa897716c45c690830802421c83e8f610b6212ec54d87950852)) (q (ReplayFast.packedGroup 6 0x1b2c09a84750b06161c34782ed09a209a41e583570456058c03f801b209922062c2868e8fbb16445be43a18ea60e82326c5911fcd0e862e883a117ce013c3ee888112da1932440c8810fb91c0682a85711e9e11d429887008fbb25b43ea88028c9b1e943c7880b03a619341a183e70fb92d8e0e985910b6a18a407782be9047067c18546b99b6e2d4203fc07f20450e865f383a1104617ec35c483183a63dfa411c04f17ce0e840788591073e2d8c6f386c50d4a0a74786868d189203c441883e7103230dc1a188231a9a106a6f3c0f10b220e7c36286a5053a3c34346894f186e04944a4483187ce20c41a1841b087a0fac4244b6397ce17ec1d0c3a111a22d8c3ea88dc96c72d8c1f3889496c716442218b6287430e84440c591073e3bd2380c139051215721d0c39f07421644380888120aa15c423a81390d4a0a24346855d0a62147a1d0c8650b223d3c1f585910b6a1904298855d04e60c2c0cd886285370a6c1d04dbf88a216a260bcc171e9d351e0e983451a8e202c326c5910d521b14330864d098a158c2568413100a353621388069a8f164435486c50cc219342628563085a104a52bc57b0b5520d62c8883514ae2132695c1d31d6533f650b812514251b0e2c886c2941710b420a49bf8b2216d431480f1141640a415f844303a60fc44df4c4983a60afa505c0f1203a0afc0e98a0a829b05341d94c37896614e428d4c318b223bd260bc53118892fce03a8bc29027204c6f38e81026a408a5f3c04f0766008c3e3c7c704551af62c886bc902700841d946bd90262344452834500ea1af25ebc53104e615725e9c627057929162218ebe88331aa40e482bb0cc2159c20c4a238cc2106a3edc5391e9d049640384271e41013e0278125044a0ecc00e8021066a316c82184cb09a60cd40f980248d97103409d847482a32e1c0a846c3868a1b0a2f7c3450bdd0496511804f14ca25b42d9839f024a1f6c7918a450d962f2621b843313960fc45184a45a0521b2a3edc59314721dd451b85b5186e312431484ab0aca14c43e58a3d20520aec21b84330fb60fc451641258b662a6c0924677890619da092ca230b26013c4b6839f024a3c8c522842d101628740788a57868a220e2028882948b3c8c2c98a4501e240a450e83451d2d29162c98ebf10150496511896d073e295c5228bc9084e12a406383f1024a3e9a5e4c593177a03c475f8802977b164c5bec4051d85295e52b842d16d310a45344a57a052253a522ca4514ad288e2d98a9b14452c861a28db494470e7c0278f3d14ca288c82a856b0ade2c825b1c50b0d812c862c88b2111a222942168405068a3f9a590c5911dea3124298853909de233a532c32d0765295e23a858705d9291602782eb08ea0ccc1d94a2391aa3c8c46e496d826a25ba478c8f10db1259e20486cc918b12bc36648bb895e3e720aac06f00da055227bc4f71d3520062438ebc8efb0664665474f83321f423a5c5070a1227c239ac2950e9d18c614a8734824b049409f8ef5052a1d1a09fc2950e9504962c685930e15013e0278125010e04fc2d2860b028a05947c380fd049e00547f645a5814a3dca172c669180504fe092804f073e16cc09f82e50b4a18c45c685931cd518c62d98b8d0b4a04fc043839f0c6220042c985210aca157c3628121053a4092318c5930c61169609f85b30d7216943be8b8d14711df65b18a448b4b16cc5c6813f0d72169409f86b90b2629547d48a5e87d30fa405346cb9536291a35cc5b315362562336c59303f50b960278125027e0e7c3a988bb05ca19b435c86cb0efa0fac516477d810e0e7c24084331d361abc35b86690cf22fb424c812120551ae6043839f085a101c3be45a581de1692336c5b31536164c1cf866d1dea28f2336c5b3073e20045a88a9b073e19b41f58a688cdb101c4b642e584460b943a98593073e295c3368ef5144519b61f58593010e0e7c77a8997149610fc4628e9b03a21abc35c866d049e188c320856704e60aec4b3830a85cb0b9400e83b894af16cc54d8593073e3bd452c48bb809e049445d892f07d6101c043839f14ae10b43be4a57880e16cc54d839f14da25b624090450cd619a478686750852126420a89678326039c7ad48bb810e16cc54d813f144e298445d88c507d6293a462c43f1d361abc33686230ace0ae245dc1d110e70a3c1274801810e0e7c34b866f169e04841dc81650fe7008400b80fc827f16cc5c6813e8efb3a6c357862b0cd210545a780e702420592336c6af0d6e18ac33c8bc888e3031c0b1413f8b66021c1cf8f3d0b2204fc2388ef50efa2a6c46a866d07d62312336c4070cda19ac3348f0d0cea2f22238c39f0b2204fc2388223010e1afc3338b4f0cda04844648bb902c50b961f78b69025a029a09fc8bf1dea22ea092c04f027e0e7c1728873024a1fcc43885931dea1c2451d8801164225ca3f9c593073e21c4318cef50e12295a092c13f05ca0e7c3f981250fd6101c2c98990824b0e7c092859314ca259a092c12516fa18c43378b4f1eb91fce027813f05ca25b43f98a2701e22c9a5accf1315452c9e2c98fe8964304945a78f0b16f921ce439855d04be3dca4b8c6610d0921ce1358f728abf21cc2af85610a421b8423548738d7e30dc3338e6485cb013c09f82e510e30ee40a6c33502991f1e12f87c68f43073c4b842e5873e) (ReplayFast.packedGroup 6 0x2162948017010a0d5c7ae50938b0a12e450a4fe781fa3f9a848c04f0ac61244027508f880a193278acff51451103e00f840f1e2942263d09023a0463efa843cedf09e5420e0ee8fbe995f3634657810f1a7d41f604d8400a0e712dc26550578f422852827c58d1e313c2e78583a310d1412e7fa847f05c940c625985330a3919ce24b867308d122fe23f88bea05f13bc10085449a8f0e8c6a348db914e230478c88daa05710ec68d502581360ffa811c0a30455404e18b821106313fb650a816102ca00540d4808c9fd322e444f8ea711913f9e7c182ed1f9706040b04fc5811a059a7e0cf9905d93efe7cc80251f5304c450a4fa78b263c427ccc2b10566009278ecf0f0c723c727c1c16102ca02e40dc4f73950609dc4294f6188fe3aea7aec3b907ad3d3613b83069e93097c1154f3d8b2e40ba792c53520e93c8619383b29e330e8c2904f158b2e16cc15884b90b113c4e1d18c3a9e1711fc1728e949e13112c6f34f07833e126a776c4b30a72147276cc53509063ac679285be9d5f27642334eab8a462a6a737d0730b8139ae35f8ea11301399629a8eb09103132c44084d28e130e8c38445a39f32168a3a9c5230ea537de76f84f48ac702940c78f0480ff14d403f45218d7e199c352868d208a158c2904d478812121c7b88464968f08242794981890e16fa235c12108d50e962048980857b05945a381608477164c36286a5053a0e9415e8d47047536a61d2863d060d351e03990129a57039c0c9816099fb160c27846c1889214343604c558b2e14a482a4c37945a055a604c1d1099d2fd62c98bf38d5219e42148c488cef10a433b4be784ee154a5bec4b5099d204e409852916f92f262418f18978708d415f4bb389021fe24f7c6bf0a6e3a8403f46658cca19aa4f1c9ef0a0e14344f149ef94ee142c4f74a6b8a52132a517c52720a928b62c98b868c4b164c3124a2389021e2a3f5c7eb142b3bb417649bf884e2d7a4c8c57b05d9231e29290549177148c0a648838972077c266484d884e379a313c6271f411b0e2c68bb30d8907ee61b8a6a809f013c41a81fa8d7b170c0908c0883f71af429287d50d8607ec51c88b3148e1af42c986c50d6239bc2d141fb8d7a14943ea81fa907714e43738c369013202411547e1915622b43f088b083f7013c41a81fa8fc3120441f466d886628ba0fdc7e10d8621340278883076a164c1cf866d145607ec51a466d895e14941cf88bb07ce0f243368e6b1d5e07440e98873107522ee4388a2091071b0c4268a3d145a21c62199028909b1b0c42f483f986e3d343c5483da09e1a168188684906b148c43848338a4a2a6a40dc345036d20462c88f0e8d87013c361852507691fae2bd84ee8d871f543f086c3009e1faa404c4b91d551fae1cf87eb080e16444c847eb8b22298480d8a4e8fc70d1432646c38faa1b0c3f0c04f0fb70fac1da47d9809a0d7a361c04f10e21b0a3d2c6d70f151e3e3ba88c68f1714e42df4789867e10f43c1c4070c991b0e027839f0f0616443aa8ef50d851e0e3c185910f12202446647898b22258462a47838b2222e480d88c28e03008c11546c38b2229a44048a588d7b013c1da41c78ad615bc27741258af61614277404f809e149c2928813024a071c3d843a1884633aa0e3c1c70b26013c092839f07422fcc292891a8743149c40e41c7809e149c2928813024a204444d879b00ea148c457858f0a4a0e8444d4125809e14942918527073e204c09281c70ffe1e943c78d470fc5071e29285230a4e16440e386bd01e234ac0788834838f164450a8bf3109904961cf8c31009e148c293852510261edc0e3812500ea16441d0c39f1785071e09281c7009e149c29288130742148c2928b630fc10e860e38125009e1494291883101e216441cf86a50d521b143468661053a30dc4df8cfc824b04941d0839f0d8517ee511868489870d1420cc59108310e8602785270a4a206a092c04f0a4e149440981c70742148c3c585910d8a0a74354866101e217ec092884e8743149c1cf83a109861e241a286b981e2164444144c38b22149429387db10650e862c885230a4e1dd442541c7809e148c1cf8c3110c901fe24185be809f1d4c5f383eb0b662a6c1d081c7009e1fac5188a47026a11d42c38bc905da3a6c17784c30d59013e1cf804f0742071c5f387010d721b2c3c1813508ea161c17682690456005400d807f209a0f240b147838fce1fbc0e984af1d5e142c1f387d88d7320f441f8841107610cc35c470191661e6c45788ad026a11d42c38b5105da1a341778782838f1c041d0804f17ce1b2c1f387610b2e0ebc2d98829078a132c2c185850aee07b40e3482989a613341ab8bf48e032f9c1f585b31536013c5f383a11b5237dc2c9839f1052399445d8701148d22ee5e485931d5a074c45d850b07ce2432756c433145939962c98e651472291c3608e6f8a160f9c4e54e658b260e7c8148701947a1d8c3808994982f0a6418a4829907a20fc60b88289bef0e7c1d08f3c9b5336a46fb46278c4e0afa6d4cda91cca2f245234e658b2636a473286a50d0639bc51e81d311763e841c283e7139d39be2c986c50d62168c1f384331cd728b428589c69ccb2104219883a9b53164c8148da9146937de45688b70e0a066c2198cca9b6f10f46db4de7833e332a6dbc6a90cf23126241849696fb))) (q (q (ReplayFast.packedGroup 6 0x199c23343bf86ae1e941df89f5137226142408431091611540cf8c4b20690efe1ab8591077e36dc4dd43bf86ae0d3c42e87a506ae0efc15590a3024219523c7c19f2069195621e82e589020b947f943bf8b2225f42408f0f08523bba1abc48b08aa0d5c1df8a311442271c24384090872312c75d43bf877e274419f8eb6877f164420383bf067e10ac32643bfa172276a1abc3bb069e0d5c15590a3024216cc1df86550f1e10c4825478f93960e8c61d8eab139919561dd834f06ae0aac8518121077e112e2c88eb8877f1e941df898f144e27140cf844b093e19d43488eed12a228921dfc7a51a560efa0fac0f503ea0b321dfc59112fe11046f3435786ae223c46488ad11720cfc1d185910f0635343c743578f9e0eec1ab88b3074642cc3f085611a9a19521abc3bf06ae22523e7c8ab111a16446db47a5869e31543e787a5111e227c45688b9067e10ac46483a3192a06dc32f81210d1a293c73288ca8f4b224c444889d11362294240843d0f4a3c9445347a58902229444d8a4f1b42048445187a51fe5224e7798893077e22cc1d187f11b421f821dfc43d077d224e44a8481074630ec41f88971b42224a779c8ab111a34ae19f8a19887a120c78d8ef28f9f0b4c3e7435787461644290434f856e0d5c62a834f026a281450a8fed141f005400f80fc940b04d42c382b308f20ecc00b8a0381fa42824fdc33f087a3c6c64a434f856e283c1a78bf5125d26463338ff2869f0adc7f485b31d560d3a207c2d7179d0d3e2c982b7069e1afc7508a0f17ea01fc511434f856e3fa41ab8a0f18aa0d3c4fd8a050902164c75e86bf05de199c7f98121132234aa1a7cc55069e164c35f8ea11b9a01fc50c434f98aa293c29181210262280c823908d1b42166c026834f20ca103c0124da18a46166c6d08be7a11a431c78f4a038b261afc3458a030b261aa43378f0f0da2425a511cf19145128665038a231431295e09a906e9247011c0b248819e1227121abcfd3110204d4409909308fa158c38883571dc6161c15984790766005c1938a57214122065078fd31102432c491859b1eba164c787869f20e624f429a88fd17ce207a839c5930d5219bc78786d1217e14842408121074634ac7b589fc9247220450790730b261afc3458f0f0da2248c49cceed1271248e290848107461e2c49150978a4212047f983a30f1627e2839d0cb0a52021484b835320e6422284bd07d06a214a40429088a0fb0214294907d212d432e7e990c98b663aaa863c04d096a0d6c19290c5840e13d2861c57b1e3d42fe2908ff320bf0e8c48d4881941e3f4c44085930d5219bc2cd892f217e048449d8d2b8b261b147868407090216a421384151a5640d27aecfd30b3612d429480851eba132a4a8c59b20bd220644085931e1e1b444a850c189061c42440c5930d5222043378121217f24bc7f9893aa17b0bb47f3cee3013a06048244ee39dc60bb23d2c66f0f492ece00a801f1fcd254649d895717662542841c0ef0fb941be2c3840d142a00547f34a579f0e133a527c52314ae415a507d06f149e164c4a188811e1e1afc368868b141e204c23e8f6b1289283e4409083141e247c7328934941f22042c98a51141e101c85cc4871d75420e4fb8a331cca28820c8c1910db1220684985930a46415c26682a103a22a321abc52911020d5c84150ab8b261aa433790aaa01303bc3124a4f826a04842c9906f0d5219bc5278b81144240244fb4a4f8b261aa43378a31149e42ae20390aaa0df3f4c2d9852915353d2e7a5869c9fa731540fd8fe90e0a3f4c45b90bd11993f4e7f487051fa63fa4456870517313fa662a81fb2172204c23e8fe9217e164c860842920dd430652390b7149142fe2c98a6d216e29ba7f4c1fb102611f462a90b91fd240742c9892f1e1e1b447b58e9d20513fa63aa81fb0b26315485c8a3114663fa440950bd88523c3c33a81351996125c0c9847d02c63a0423b50b9826a148c85c88090b0e22ec23c480985da09a440450bb81ce058285cd0930a46403c82b834f0b0e42be1d98478902704d440984769fd314d423e8eb09ec311f473141fb83f61c147b088c3173222aa7b0c1fb1fd222dc62a88a9119a1c142038f6111b942a619c87829fd331540fd87051fd242bc859843f2152161424087830672403c46d90b78a6a3ac2854cc5503f61c1485986a90cc219bc85450b582423ae675c8ff2a1673c6444d50afa03622ca7f4cb9911591bfe46486ff113e1aa435f866f0d163fa4732812110e2232a816c0ef202d21c6291905711020ac4159904283f73154438893f215e07ec214894683f742bc2c986a90f060ce435f868b0cde42c40fd902d124907ee50883a31cca07ec6d08a6ea1631aa433c8a6d0902125a857c5930d5219bc51a8a47205a27fa501ceed140521c63aa8870a15b148c84650ab890e119a45fc52309a521c64388928877f101c19f83bf192a0e8c31588bf1805195624082e520890efe19f8413077e195432f50a9880e429e7f984150242039c50a80152141429619f8782a147424c3478a15002a008c1ad84cea14305840b280b90119427e2038ea690132024115909d802a008c1ad509b8746157a7f9c4071fe542660f684d2a12f132c7dfc4b9096e3efa84aca05067e274a7aec3511eb9420e8498529099613341a881c51f7d3d7683290830999) (ReplayFast.packedGroup 6 0xcce19983b7881e14ba199c5b3106624f429a848306ad064631e80850322204c24589370666120c49083b70b2623441d18f131886013c46943b79e32252a199c0850c7a0644409848b126e0aac241892108fe252c2ca85b3074620fc62183b706660cd42c4859b129111fe042863d0322204c245882f08fe24da417c9a71312265c1d184831e320ed462142dd8d7e199c78786d11fae3fd416e82ef13d5208e1d18c3088ff11fc783481390261fc62c787f090272414411819111f2204c47d48238c7a23f2409c4410e111f8624085911d611f3e2408f6a8bab0b542d645618b1e16d430a8e9283f73c3c31c8ccc832316cc41980850fc225343f080850c7a175409084830f9e064440981fb0ac2119c33786d70b7e14d44a541918906210c52a8277033e14d40c885be8f9f120c3e789969027120c4098ff50cde1b5c2df85351049204e2418845033e10d429a907b09311f862c785d5024218f43f887e0901323c47eb47f189063c1a3f0c5b31066241c241858f1e1e1b443e78f6b13311f3e7fa866f0dae16fc29a89048477074c11d46658b1e3c3a2eac5d5055615ec15986648ecf417410d46658b521d9c0f080a503023c122eac68f0baa1992373c6e70f4b12bc28e478f8b663f3450a4497826a125c2b18ee28c7b18f452b843f826a10fc5fe434f826a0aac69a8ee30ac6060423b83cd02c50c1e13b8e99069e0c1a3b7c6a5095e400a3b5cf63057518f615581350c791d9e5ce81e08ccb2ecc50a44258cca10923aec429211d1b865a7851b8dc2146a3acc1d315191d461a188888e130e8c1a28c950cbe1a345a846ff868a423a360c6670cf91ac62c88ee1199d18f634785d585aa1ff220ac0e7084e1052225c015003e280a224c2ab05a61122218c0ef201507860b08163008603f2042c44b010a04d415581e10862021224bce7d08ed112e0428813026a10fe2b1849088630aac09a868f1a6a1ff42188d3505563f9a0f0ca1500360782218c13505ee0c3c8248b650922398a1a7c5d50c7907ee13b8f0f0c72208a0dbc0df021104fe06383fe810b31540db813f0b3e07ec1558085069e148c22590570eba1d443b3876f0242427c335874516a90d3e0db8935036e04fc1a785d114610d3e0db813f0b1a0d3c4fb870914650d3e2e8813e836f315409f859f03f60d3c15581b7144e10fc3398f2d133106de155858d090206dc7968f0713250d3e09f859f03f60aac0fa8085069e112c00d801d20450d3e09f859f03f60d3c21884968ce716346f344318556163429a901d107210c4796898e892f4074514434f827e167c0fd81b70902163485b8a2313f904fe09f894318aa04fc1a78a470b22298421490b0869f0d3c32a8a26869f0d3c24b88a511661104785413f869e04fc33988b9092e294a339c13f010a19cc0fd884714561dac358844b14c51ac62c882ab0a6a10c4796899c8ce70d3c24b88ab0cab16445f9443d8cea3122172c483088241d209fcc55027e021417281fb14221dc42258a350b221c2453742e5810a0d3c24b88ad0b22101c37f413f98aa04fc17281fb05563cb2172c13f069e0b942d9843d1d5621aa21ecc3b07462172172c2ab05a60b241658ed30d1e05642138121062e0bbc24085c30da219a421e905f17d904fe62a8085027e07ec17289ff0ec60e8c61d844b14910b9609f81fb090202142c8840705ca19542258ebb0eb10b962c8813f090230ec1d1842905c9195620385911d76287a09fc481069e125c09f889b0f4a42cc1d188350916310a09fc591027e15ec2c2865511b616a480784272151195624090b6827f10a42c88481087a19d424c8193216a04fa24bc2ab092d112e15581f51f7e148c438900f0896133224bc2d51729112e0988ff8877f07ac267413fa09202747714085810a07ec1558f2d18aa04fa0f0c2ab0a52415c09881f51f7e132c266835103c106de240843f16aa19ac3698ff30b8604841778d34827f02140fd82ab027e06dc51a8a31144227dc2c683a30e121afc51986670a4620240908b90836f04fc04283bf036e29b450689db110a42921dfc59113a2291452941b7810a07ec155813f077e16448518121036e291450841b787460cfc63e81b6877f16444de83bf0a461afc40486670242427a224c68f059110f6203862b0cd2429a172c78f131904fe04281fb0556428c090813f087a0b9424089cb148e16342248f26887b28ac4c7858d11010b96172843d207e27fa21ec481074631f433942e59372413c4e7413f810a07ec15590a302420b94291843d161204fc4e99095143104fe203813f1322196209fc2ab03ea104c19c84cb027e3efa21ec44b010a164424b843d0caa3afc5044655810a112c69584978b22406c4eb444b810a07ec15590a305ca048429184811fe619ac33786690d621b5c33a878b089610f424b444b889630fc4e1444b89020e8c22584b518b610a424584531d0d112e4b089ec85cb164415590a30242112c1728a6113a61b0452f42e596120b92225c2ab2146048422585910caa1f3c50486c1140d1f3e2c882ab214604842258d2b0cab20bc4bf865513a91e9644d88ab11660e8c3f843bf93b626f438489dc86af3d2c2a9408586ae02142d98eab20fa0d441df46558a6a10c613b8d22877f14a4844435786ae0d3c1df889f13ee28041558591080e428c35f8121090e)) (q (ReplayFast.packedGroup 6 0xf941d5881e88270f94209443f8f060d0c40c43ab921e0d0c07783aa882712bc2c788c1111a10147ac84ba867b15cc01b88c7055615ec150833d103a249c42f84130b52114448685091261104e0e984af0b1e407c33e84090b910f3640e858f0eb2217a1a7c5331e8d0cf601b82dd8b662a6c2bd8587026a2ff423c83cd1516058a0e7c64d068624520c8c1cf069e0cf4225843f12b206442b1812108261c241a2884705ba230a209ca09215622a20c8c925068a1014209865f0d060644667443f839e0d3c19e8135087d112e0e7834f126510fe3478a151dd2112a19ec33d092e10fc34e45638896285219ec58f092e0cf4515434f806e16cc54d852f069e103e0d6840e869f42f409a843f05e7249c20287e312390b7620281d305b9089e2c78409090e40020e7c2f3039e10fc1a7893e839f163c0e789b5067a29842f28f7310a600dc09a82ed142a0bbc1138563034a058c0398da90471073e01b83eb039d17962928037026a179400d8a14839f163c0e7833d127d185613b8e6e839f00dc09a82ed142a0bbc65f8269039e158c244854517fa398c2bc839f10762d4434686d50b8214d42788a808bcb04d44b682ed1e0212247be456185a60c5a290d0710b81137e2cd8dbe85e710fc17944498686142441e443f8b1e0cf2179c5b3006e20cc179834f0b56166c1f2843f13a6289c52f8a5b068614241b384ad0a6e316434384de887f10fc2f28a5d13aa1014224443f945210fc6e68a24869f04d417682f505ee158a179c5b315360d3c179859b1276163c352868d12710bce2d9883315360d3c30a852105e6207c49e81d30ac10bce2c788610d52101433082f28c2b266c4cc85e58a6a1dba290c5b30a422a6a2b1c037026a28547808f8c8a43249c1a7c63d006e04d41a78ee3034a078224dc343138511261a184ff107910fe299876e846f0fb40534037806e08dc22443ab83a62f4c7d043478542163c3ac433d890e102435488010cde0bbc75742db826a0bb201bc2db087600da16dc53d006d0af6315843c8563076c0f48024846f2d8401b419183a23ba2042c27104da13ca01bc191010a00dc5348a3d14f2164411b8587054215cc2c282b11e1e1b4415e8a59080e148461187e0857b29e409a8bfd08f211f43c58f6b0b7e29d453d8531118e29943f54237806e06440428a69147a164453c8f0f0da208dc52c8521057a1f8211bc1350dc100de0c88947006e064441340cf8cd63c3481640379042158c01b85730542161c2c787590322163c46e84af087e230c20384810d0219ac36984650f9e0e8c46f88c7115100de41085630322163c417803714c2120478786bf0da2199c35e8ff2806f06440a382db106a1ac40e9858f0d4a1a0c7d08347067a1afc34586670b6a18a430a84af1dea14743ab82370a7602bc03c85e5006e190c1d584811fe6126c06782be906b0644436482f92b204d417682ef0b1e3c3c77a86d1073e3d842e148258b1e101c46246b18b1e3c6435881d311851b8677c82ec8ac7158c0c889468ac720842b182ab0dc22db434781211fe619ac786901701ce2092370c1910ac61b8449f482585a20b2a370c2ab1049158e0c885630b1e256441c893e8ac70aac09a8d351dc60bbc2b18477073e163c79186e0904b04d43478ee89043064449948138cde2dc23b7c58f0edd1b8678e89b48d9b048485d46c194c21ac4504469d8dfe2822342c58f173114f62c78ebe8a3314bc2dd44678d823e82212c409084a119a16ec685199d064616e8191089302144a04415a0661a7216ec2dd0322250a1abc3a30dc10cce222878285e70b5416584150b590b7616e819105e624d42c7881285e7064416e851906ae16cc419893505b6051c18184af0b1e1afc3338ea10812121c40086cd066616fc23382a50a7a0bca1abc5b310660b7428c819105560b4c22482cb0242039c0ac831705de0d5c20484871f16170a1abc35714421b4431590108a3306442c782dd0a3224d4409c6bf0cce247c1d2c3a3074914660c882dd0a3118f600f8fa88a3316cc41988ff1042251413b89350a6a260467d86d486af3cd452843339ed6232a16ec1350b2a021431e844920aa210c21f852f0b0e3bec1768a1505ee0bd47c6423b8a6a1b9a0c8c0850322252c0428191105e08ec4328593090624dc2908f0f0da216fc15ec51905b908ee15e819183220ccc1ab88131276163c35f86671fea3a5409082dd0aca08ec41248138b1e12bc41a858f1e1e1b442418f6b102624f2421c135087e161c50a85b31066112a199c19106660d5c24188690b1e3c3c36888430f16373445e48438b1e20e6257883585ba14821abc1910666163c0428135087e161c1768a1505de006c41a909106ad20d617b859520aa04d42978efb1ef90d5e731847d1d790cce0c88595010a0aac1698449059604d40ac80e706360c5c82a827305de0d5c1998f3f144d0af60c8882f087e161c2068135142a006c00a82ed05ea0bdc07e82bc905f064404282ab05a611241658121026a056418b82ef126e120c2e190770da1204e16b840f0532064c18a8ed305de109c7a043b780922a521abc1910b2a021415582d308920b2c090815920aa0c5c177881306ae0eda409c4811fae1b443348fd086af16cc419831b04e60c5c177848106ae3f5c36886691f4a3c521abc4810a6a0d5a23fc4291641) (ReplayFast.packedGroup 6 0x274470c84d71c3d274626d84d91cf1272e13885448c3b0684300861c937b26f471349c5938a047c0898d82938b272c63c48cb938a047c46549cb822a329a4e2cc99022a31da4dec11f022636324ddc26d043526e61e28f20934f0454632499b98ca108c63949998b760f3c2ad80c907f9265e1698ed29327136c0024991871a2a7a4c7c32307b20da24bfc09d07f925f60898d1291a306347c7444b91a2112c63549778c3e1a523fbc02300420ad447247d38fee067c3e9496d82fe06e24b3cf8302fe05824b2c0bf037125867c78109013a004c035464b865a032a1b7c4d920c2183c31b85108017192c1b4800b001a0dba381c6290e052576077906c92a302cc13d8064929709bc655494385aa07ac86182c8927b13cc1c8821e9277141c68d44138876104a2a8c5370aa123ce5e7818111e524e614c90ad0aba134c2a4905b04de086c020839700d515465b389370cfe0bbc34f85508fcb10b43f249378df63e7c5b3493589d60e72490cdcd05ae1ca410c491f8b623ffa48ec3c91da123f626e84d91c8923e61298d5691d30bb42b990550a5a3c1246ec17d1661236e0288ad491af0e6c06184a107f5234608c81131a1d232e0898d729193017402c821c918b02cc03248c3935a40923a2cb610e7d1c2e461871f0e161c7c860874491872d8438f48c19b1e328465845ed87c206fc2f648bb8e3e2d8445d42e185460b82385d0c10e151d1638f8483014212443a287630032004407e845701de355245ec71109061c7a45dc71f21821cba45cc5371b5522ce29382930ab922ae045824e8ee3017c02e84f28e8b1d143b184290ee111b6043846c910714ac751456d831e15b203dc0af00f51aee29588828c733bac01845ed89ba1aec2f6430b9e1e1b1431c829d17860c2a453c5911d2d10c637682a3086122960768ec29147012c77880f8913f079c846489d807a01aa44cc6c312b121ce26587a120851f8e025835a8ed71dac18445c38902170a148c07d05211af6052854483bb165c29181dd03d61af20eec52303ba1f8c04381e710e5225e1ae90848fc71f8c43ec5230f4208ba40fc5790af603923f1c1dd0b2e231a0eec5230b2e07740f386bd9d12133205bc0b701191ac60d68bce898f0bc475e444b8232043463c43299eca00c20f6c43b08950776291897903ba148c0f687510aba1d4c45d8ef10652165c449827d0bca0be416c8031043e08840e1826f098e0ad42a4868789d216222f2c1ad02cd07b63a9822c83bb148c19487530b2e1ac440f82f9112e07440f684c706b6316c1928c7d03ba114c35e887d0bca14c427982070fc5077629186b10ea6225c2638c5b0652165c40f82f900623bc40ee82b50d0d225e2cb8523103e13342be85850aee2b7402082d90441207e1fd809d035202f443b46b19de21d4c2cb86b103da0774109820504220d6c15a85f7064a23942ce855909e51ac614c82870a46165c84684cd0afa16142bb84b915ba080c02088968bcb0ce438285e51d36207c358489785b208720a2c17d028922560b3816301aa3e1a449c04b01f91dd61d187748f8b0bc43e28fd8911f0a84165488d9af632347128c6c910b0ed401848818a46133243fc18f05d921f62918329117611ca43dce690b7a39b22b1c5791bed04ce0998562845b097c11648778b763fc40b14871813a0fea423c04d099521160e2822e90870aac165483d830e051241dc327004920e641a8d2918e2044c68a4835905e320408c8d66905f04340878c92905b09a4118481f8392207a412c023003e3d7c410cf390061207e7ec88f49003121c2418a528e0b164c38247eb87d63182095c12b02c205fc072430985e20c223f1ce351c9216f472647e1881a04cc85747cf88121014515412f825e11d233ec67d12111e2e17888e28f1332544ce4783899a161425b84b9059a1d6607980248eaf0ab415780248ea3011c4bb47098b76157479480308d7b122c23c812f0921179635786ad0c4618ac75086bd0bca23ec7ec8c9512b91b861378202897710ec25d46bd8b821af42df46b19152233445b88c311321ac44fd46bd85e223ac24088e88cef0bc433b46b1890e230a34ece351c5a0c146ec42df85e20b7a343c59d0b1119f617888f48cef121c4b240d781ae03642c4466b81de19da31ecfd905e22d622f2c87f10ee21f443c878910f515a603e81628ac7103423a453d85ea2aea25dc42f1329126e008801d00b2017c1b0839c88cf10bc2334497885e292221bc42d086e20b221fc191085e10fc21c890c889710bc22544678872272a225c439139d10fe1f28036882710bc420440f89fa141c46b4159834a056477143cd88ce3a9a1d5c09f013a0bfa1a3c32506e10cf61fb8f7c85e7087c7d6821885bb13fc540422785a22f3a0c8c53d0321073e1a2849a832306440e782a1044e0b74257895885bb163c4b3893e844f0aac1598587006e04d45fe84a503c1073e0e780370b662a6c297840f039e00dc16e8227067a15ec6df834705e5089e15582b3044e04840f080370af606945ce85a8844f0cf4113892685bb0aac0e782dd114a1bfc45942dd806e073c2bd8dbf067a0aac150858f095e0b7417984070ad20d143a8433d8556281216ec2ab05420f320e7c2dd006e15ec6df892f080a073a16ec573006e231c15582a1067a0b7441283aa868f0d1c21f43ab8826))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c66980190002297a0b8c1710b9709ac67741718b96337431b81708b97097c343817191ae33941f0860f19a605c40eb806f0b96336c26e86a68b97007c40f85cb0c6e3374370c2610405172e40f8acf0c1e334c0b8806f11ae33940eb86e119de337c1078ced18c6135c2e546e1903e007c3704acf91ae339400f83e10dc233ba40fc12111ae183c66980190002207c1378a5f8742029a40fc81f024a13bc2c180e486df0dbc66d48d780423b7c005c60f19a6002c631838f1f25002e00483930016335a343c01900023f7a307c0011f1d167e27284ed0b110e8606380c304bb335c0898c6283af075c12e8cef04ae235a12ec251003e08c4128801903ae0084009801f15a22b3c7cc825d0406138c343425d83ae094400f800101be1034669820309d63394211849319d5075e66d8019000230aa013c265014d002e08a8ce88003002c66e8001187e318a005cced0002318c0048cd718b2336c0b48253016a009c1bb839b072233a467284db00160f7c675818d0842334a013c09d18b2336c1298ced0002318c052827d00d63eb452f8015002e009c66c81bf04ba1eec304860503ae08cc115425d89aa136c7638ce4800333b41d080b119ae05fc669818319d6108c67280b319ba0274000825d19de0e3c253855908010e862cf8c5919b605a43078ce509b60e0c005825907423382307cc5919b6167c0b48c6119ce01c4639860f18f23382640cedf0042042263cc2590d4e31de26a837298e70e3c12e4c659f9e08c22cfc59f19d60f7c67283db19ce3186635825c8b3f06340c1859e98b305a46308cd7001205fc0be81830302318c7c98cd519d63384000806f19de337c105820719da337466c80b304aa3162630cc6102d2044c000825d0162334c6778cdf031606140c682070416338466a8ceb19da336466e825500de31660168c5919ca0e0c1ef88da98b313ac56b4637816a02cc66b800918c50e860c5818f0742334a12ecce91f26047c0bf8cd6800309740008cec84bb0f8c6388ceb031a3e4a000c25d19b60004669811319ae060c0c08ceb0b7a3382000c25b02d205fc66b80b118ca000212ec05100c205a462c825d0c1e334c670818502fe335466b806f0162034466f86170c6d31c61f083dd19ca339c635c38f0f8131961bb83830712339454f8ce298b331640c08cd7022631861b78c6298b30dbc6318ce10226335c0c185bd19d5235e66e820b19bd18de1058cdd060a153413f460f8302183a12ec09d0142318c12e8ce1209a183e0c5859f98b2335a287c26f0a850026004836f841e337a004c36f00123184672400986de0164135800919a605fc5984009801233a446b83a08013143c67280bf00b2167c05284210011167e59b812319a6107c675450f98c20dbe13e8ced19b633bc6718c650a1e33a41c28ae106dd143e6778c6519da336c26c8c6b19b2297c1b7906106ee183c31b84a70a1e167c22d4c6b807e3b72632cced0a9a310a1b7ccd914be0dba630c0bf00b209ac05381230306334c675841f19d20e4c7728c5b802e3b7a62cc11319a530d60898c34989705bc12a80d09857094c6158cdc91af2b4405f84a311ae0e6c200883308b5312626d8cec9887337461fc21719bd30f626d87ba97871f04672400189b200045e14ae1842a337a004cf8f19a50006000800915c130ee0c184a5092130d60838cd2986305a47c7461d85f60c140b7861c9847111c75648ed92020bc447648ef92060bc44774bf3995608825f6cdd9191a045c6b04bd5822e047408f8d0a97a70c7c7bd4bc798be30e426e8bd0879701341b04047808e165c1e540ff809603fa1e5c327079502b62cb801501592f0e12d8fae94132d145048c3297672ecc26c84db18792ece5ea84d7178d28a60238a28973304e469a47a38fd203bc3d1413d8cca19d2070c0e102792dc6061889c96db066481b4b6581822d86020806a96ab0a641104b5196a2087a505c4051415146e0f590ac88cb0e8c28d846496a3078c14f4b418a4e0a3c2ae4b098b1e3d3a56ec5911f352b5616a9038957737540898d84952b043c69c476b85461daa546c4db19912a2e2c98ec094eb16142674a69841e13d2530c57b1ab1297e66c84bf19c529761cd806a905314a441442b58046008415a4a5b8a4e2a6a290c2f10a420c2252bca57116d234e05f8fac919f165422c440f881e233c28088d294b3166438c80ef0de1295e1a288a8891b11bc24642b98aca0ae252ac1ad095113067ac84c094a70e1c6164a4f837e094c3dd43cb87960d82522c39d148702f41e88b4094830e346164a33895a4012518c5b90ab928ae2ca8c7c9453165c4af4a278b2e165451e8a490a12273a512c5970b2a2862511c4470b2e28341f8866d09fa3ab2510c7ef01de1ea250cca3d149213ec5214a0d8b2e28342808507146d28362cb8a3b09fa2902504c421083e30d2503c2d1182d281606b80249407079c29584cc90ff062443f434f8a060d3a364c30504aa1b2205bc03b016d227e0228c608963102480c433b8a6a1472006c52b113d001e11a800d000e18247d1860500f6075c258833b2009280629484d293fb0f240218c6093f7035406c847493eb09ac59849ed885e290a0dec1bd045527ae1f08e7a869700bc19083bd06962776055806493b709ac11849d5818e12a24e9c9d11c3a39dc26e8e8a93a3) (ReplayFast.packedGroup 6 0x28c02d84d50a6e14042a387f9084636ea3fcc05f1d091bd63fc86f50b7d1cde2a586310146017c02e84df08a21cec2a385371cfe388c26d8e8e8ddb339c2a586310146017c02d87370e7e137c376873b0a8e107420f88b88e6f10b439b46f58a621dc439d46ed99ce18c426f873b0ff21b4431582d50e6e1bb437a4ce78e7a1d1638883f10c611c4638f84830e221d122b4c1a90ad1248e0258922994303a47304a7984d232824f1c35314d51d2e4f18a790e962a0a445c88b115e0cfc4504ce598fa3142671c529211933866ed8d010296371240dc3a31035337e2c785911479337666e8423083e395a66ece590842396a66dc36b0249336666c8da307b6369a66cc3df07b236ba66bc5b10b1230f6206840b00492a5629a8e5e942737e46f784dd1ba127e674e8a6f0852292209dca951951039609d840d01c90ba60df8c3c81c3061c17480e0938327044fc8343142509ee059827b1659335604e8400940b016401e8a0499a710bc21d8932999b032420049df887610d44ef44cb8a56132c35d904299930b4435848f191e21bea661c57b0b0a13c2510c9e509f1132e51084ca996b14d48034a21979607cc26947ab8f560bc43d649d593aa06c425449a9900614244064973944203b407588b690af0bc442b42a5854a3a6a31dc9a90c7625ca657c29520d50c265379069101905260a48308994f0bc41704ca18af615cc2c0858718c932662c2857b0b02161c7e78fe313b613c2646c0c7013118ee0cf863a8c6f07ac31b41f984b207e2562c183158924e629189388ac7160c2b1443f897a10fa0c8c4bd0321123e1ec848e98770e3c61d4a2589d6143a506ca0d1449277601489dc8fdb057c3f64c1187362dc231ccc110b6218e22b1c40b0ac531ee0598b3a935f004c4d7482f822220ba5f9cbf3043d31e61c88b7097a70dec5e9463b8c760c2263bcabb006d31ce29b900698e30a5c0d4831a98c7120483c4c61896a40bc8314c5984de1512624cf5118250c1e2848306957714b482a4a818b2e37d2452c4050c13164445245d381da174c80846058b1e172a1d7c44f16bd0a967f2830883ab27541fe40e981d22a0429c8a8281d314d429b8a7e80ab2aec65440339bbe364c0898cb4801f14a41d7835107ad001e0df8055046a00cc0368609000e3e8c302800f019a075415280e90c49310e2c78591139130fe22b83f108b1105620a854e938f10d42178439138d30ee25386c686bf012c1af4c35818a06e2618c04b1de203f2615c13514292fb66e58d750226326a5e1c26d04052dce16982c90af616b2570c2050ab92b3e2148f4295870bc47eb4a7585120c6252fc297063529460b1818f04e2124c09a83008f9b03ac07787cc949b0d4c50049f380961fcc1af49e595e63b7a4f0c015003e03e24dec09f1585224600f8023213a20a41af488b9122222644483451115235e1638f86916b1a8c06a81628f471e8c07680eb116102e605c808e90e70f6c7c4481f809201140b247ed81721e9e021808a8e4f430c16546a7855e042216ec5991e3e0b042c4400b8016330c16e850b0a0a29ca16eccc314f612f466182dc8d37008c11741ef81ea07ba343c0f5001119b643987a11796410c84c463794ea3cb2307c4cf0b0a0b322e5c1971e211236296824e83df07bc004446988d203b407787a688d31fb407588b4888f111c33643a1890629321b7c48314a10976657825d1a22047463d425d822e044463641fd85260c520f8c3a31ee211a20ebc9bd17d905e615780f303e105b60c78490813309c47d9409581f62232029c3c91d01002e4f08b7313ca27ca004c2ab059900063078cd307420002002c3770f8100060028ce500be00043bc800519ca000402f80091efa014a004c00919ce01c404a800519ca002c63b4095812a075c0fe8cdb04a618dc353405382da3382005c00500163392004c00519ca192c0fe80010012318c0298179211602620bcc005178502560048c630c1e3e4c3078cd3000a339402f800918c600046388cef012a33ac1ed8ce7071e029c76781130a7e05e466b40958c1e334c0048c3b04b900160298001000a0254083836e800b002463181d70c6e07f466d825318920014676436f83ae07f466d82530012318c31b8cd306de135467680050d360f7c6738ceb04ba1294210848d19d20594094436f83ae07f466d82530c6e0dbc67784dd07c21c9c353436f99a6075c0fe8cdb04a60024631800119da136c1c1869b19ce09744fa85c7003a1d241f383b283fb099c02e8001014d075e66e81d70012318c02d805300023e4c61a8cdf19ae0c4c5ce41d780023eda002c383000900266218ae103ae33bc02c80c30002029c66c836f19da1534128800919ae13640df87bb1f6a186c34a826919c1075e02c80c300021de20b8c3831ef505b60bb8c3119a502660838f92804f032401340538042235c672817119aa014c1ef83d903fa33aa029c0530c6e1a1c12f8cdc80a7235c672860f19a610846748a5f19d6014c0b6809919ad014e46b8ce5103e336c0298acf1892075c40f86a719b5014e52f8ceb02e23354010805300e207f6673846f0771014e40f8cdb0c1e334c02981d70c923ed42e588d719ca075c26e81fc903f099c40f4ad189aa080a567c17119aa008400f807119ce08c409d83b894bf235c672860f0846334a0b8c171103f)) (q (ReplayFast.packedGroup 6 0x9f410d473d8a623cba39dc18f014d1ce67ec8f631fdd06be0d78a5e8e6f0aac77482d10e6b07a4397c68f10861cae06a80f88e4b0aac168810080bf04d415582db00be063c77147238d862462363cc450a4a1b1a350c1810d4206ca38fc08702c505160a289188e331b4479a4685835a1a1452a47178f1623da38acfcf045d0a36141828d014d1c464658c891b92045c6ae405b80b60592387c9c51ba51bde10e86f704311c2e10e8b6504311bde060806a856b0ad44f246f58b06161c51046f19bba32cc0898d908dcb061c0c0897f07a6058a36fc1871f951b6e4f082cc8be30a5c2f8401180221de235ac0110dc91abe0088cd68997004426546ad80223232342c01118910a6e008829a8cff00444484673802229d2013c011004d026600880988cdb00445e545f1802217c232ec01113e918fe0088b308c6f004446e4631802219b2303c0110f0517be008883a8a7b004429e45ed80221d5a11bc011046d0cf6008833c87d300441f442b180220ac22e9c0111f81174600888288b470044821455180223df2264c0111771126e0088b3688d7004455943d580222ada144c0110511029e00880a6869f0044752402580220092152d07f03210a561d18b08839f2aec21f4145828a073c34289cc828b05140e7424d873e2c220e7c1cf139107be043846d02ca0e7c23541cf8ba2279a0a2c507205502864e781cf13cd017e0f7805e813718fc24f405f80222ff41128c3c80b705140b3405982be03ea00dc01101ea1d62008c2950142006c02c82d300220b3c45d8b7308a2109c07387dd0e85016600d80a105ae006c0508f3700361ab415240118142006c16b8010803313ec2a84011802218c400d401180b20744050801b0032004415288bb052a1d0c202805b0ac2386c17780f920721d2435889430e9a24dc3a3405b8e8602840d686090dbd0166050801b084e3cda00ec4b3069d006e00d8011003a01641b0860700b635a4573405d88ae075a02cc0a10022006402d80fd05a2017402c870e80b70284264824d0516026c008805f1f8a017c02d801b0992181c1ea816680bf016c2d180a1099206b402f8a8708ae126a02fc0a100be132202dc4c90142166402d805f835a1c2a02dc05900b6153c52c8afc8037168c050824d0532017c02c801b04220e7421385ed204a28042e9405b80b601645978afb02322a5a2f6c5a3049a006c008801901420b4407e84c90516026c1f2808d0bc9006e02f85a300b2006c1ce8427014218dc2e9c24d01420a64139872f0e461cac28386b48037004400c80fd0b46132412680a105160a6402e8059003608740fb8e1b035a230a2d1c24d01420a6466684c90e6a168c05081ad0de9132639784c90de210ec81444c98e5e093405082d10ba60b3c02e805f059629840e88a8709921c8c54287248ba7006400880f88aab0c7c2f6449b8c0e017c02c839d15ce126a264c1eb01420a642aa84c90e22155627e85070efd1326050829903d61dda126c72f00b2017410d85550ba6132438587190aaa0f9400885d3003203f421380a10c0e026c32e85e5011a09342dd856b0bdd197674d86af0c561b6c50545ef8aaa0f94303805f00ba16ec2b7859709ea1c5c39185ef0e491326385805f00b20e7402e821b003a00441f283610b2e13246a745d38142017402c82d1043d155639a85550b47028414a876105a21d5437b455580ba016410f454f8226043454942a58ec2028404d805f00b6016400c801101fa3b9c3858e1b04ba03bc0d681290cb9028e2178db4814302844df872f0b46028405182a4889b109c76243538b22174a051c2d50d590286050877101461c92050c0a3054a0d4c05083f10b45028605182950142026c02f805d00b61c7c0dc854f0e6a32bc3a4844d09e6359c6f685310846345a2a7c71f0146017c02e801d07ce153c27983b30ab2028404d81b90e3e028c14a8555033e10d402f8059193e324c6f68df31ba60f6447c454f8aaa1e04226867286a70a54403874907e20b5438540a38e2a0d4c39180a309aa151c33f805d00b6153c39b84211afa13746dd473780be017402d8059198e045c6bb467f89f61caa1a9c6c300be01642d1839d06a61d8c2c88339085e419a1a9c5a30e2a016402e809b0146017c1ce835307fe36fc2bb8a03053e086c2cb867e8e2b168c1f888ba8e2314043b9448d810e1232387c1eb043919fe303805f00b20074008839d07ca16ec26483608cbb344469e84231a810a9615280a100b6016400c801101fa09745ce888c854b0a9438c42db85560b6a152c2a51c36039c2ebc65d20210a9633f872f054a039c33f871919a6175c74d42a5832619fc2aa805b00b2097442184270e5e0a9438746f580b6016422c81d68baf175c50546ad88a21c2a33fc5a30c6316bc45e45a3852a1c522aac6310aaa1d1435680a30136017402c8b510de9155635685550e7e16bc38545558e8a1cf42d1873b0a021ab4051809b00ba016437a821f03a209cc14f81e70e722d9c33f869f0aa9168e3a2873d0d5a028c04d805f00ba016427986f50a62087c139829f001a078c39c87110b461cfa388c4df0e15168e28385a28deb1ab446446ed8a4e3ffa2a7c05f00ba3882299c5330a9d1ab638886ed19ce1cdc39f8e9b0d5a3a8437a86ed19ce1cdc39f87f90e76339c2a58771814615143b847f98a96) (ReplayFast.packedGroup 6 0x6411484571e3e15d40f181eb050a27242cc8553069a0b4402e8457091607ac81c821303461b1c303455385a2017411484571e3e15d44e48285042607ac0f185990aa616ec17380188aa70b440d186f08453017414b855305620354114853d1a691b1e1d088c0845308a402e468585ee34d2303c36f11810e861d0848312810e8627d83a08aa701740f4802101f10d362dd82e787d214ba113c7250d0a154a02ec2d10ffa0b24156805d044e0a64503818104321dfc5e1405d80ba0b4417382c880bb006416882c900ba166416785810af616141568a05069a3c7c22b8c7d0d86181a2f6c5411d1e346c074434d86d6288202ec2d116aa0b44110801905a20b24142805d0bda155c2bd8f1f06d6115c1ce834d1f85017600c82d1059215ec78f805d032625c42c68c7d0d86332c4fb87b480bb0b444e4805c8d0b1a7c332894e8caf3eb4035803d059d04ee09d8d848c1f213c28488548aaf0b2410e82ad0405113e2d98fdb0bf220ec7dc435d912e0d7465d87de886f111422787ee85a710dc124c445108108fe469895680330064168823f0ffe0b3a00cc2d1047e006407a8fab14be01aa11fc0190d8e183c1698455035a3ddc609823f10863ff40b0423f8032155c363860f05a6115407a8657058a304c7bb82630492057411f8f1f0aea0c043728a9a84930064363860f04920b4c22a8f771826098c0d68163030e08da32bc2d318263ddc0d687fd0592160454d8ffd0cae058a124c0190c1e0b4c34288771286092243bcf77035a0b3c4a985e48493006407a860f0d0a0b4c6098f77035a155c2cc8997048e058c0c38877049214ba4cbc2d318263ddc0d687fd0592160454d824b1ffa058a307c4590d8d12de267860f097212dc00d46c7803226fc342c55705a227d22abc5570032332422a45578032265c16881ed0c263ffc2cc86850ab6155c363831a83fb07f474847258e4a230219bc373078e0cda4efc43913bd0b9e17383148f2f1e5c60f4a21841a29823ffc21311a60c6a26cce11022e35d2224c449193a135c6524019803213643ff822705a2255e7d582ce8fff136400c82d116a91d2e025877289b3006426c821511a62f3a26cc2d109b2078c00c8a0705321cdc10f826d1f011366113801888931364546401988920b44233801908b21d2a00cc44905a2119c78f9039128615ec16481d100311d2e3a58e4a8033255c00c88a50ffd1d2e361874a88931b0c2244a0b8042005c07c4a01955e0b3a4f4c2ab00122854025872a93cb022c04f8c64907709c441d46a186361a8418a47df86ba3302392c48714c5197e29a84148bf7161419b44498892109c4cb81ec889311243ef82d10cbe112422c860713ca17ec284894e8bf724cc3df85fb129d197e224845905a2181c524880d01da34fc4f087250e6e08ba224c2d30cbe112481c854113d2393c169903912861f0e48984fb1221112632f82d31b9a250c3e18405089222943db47c38a8224ac28485351c9d17ee07685fa8cbf197c48b45fb868617ec828465f8f7a24c481e865f0d060b4c4a18f1f0af60b240e887c3129927de4528a3481473cd4368862b01451f7e3ef88a5139d27d6666879d06350dbe243836e83770b241658049037527b64528a46803328fc00c8a38939b391c70a84db1c9d181e07486068e9727c4541874b0a06279453f4805939a0b3a3ffc7ff003220124cfc5b1150105266538149054d07be80a8c9501ce07ba219c43313ed130625784c08fa3042444646078a823932265c59920a907d629181f50c0d05e60bc84ca825704247c780dd02551d3e3e881970e9e267a2e8c57319310d461a885d093d7031c56247e180421f821a8c4b706a116362c68cde85cf0b9c53c46358b6e18d4127430b8b260c2a4c9c383132519fe00a867e816b02d4625461d816a18723fac43b13d9096e12d89ea8fa31f440cf87f48fcb10cc3f249e585a212d40f583bf150e27360258aae93930e9c08482af05951bd6025839c8dbb15e437a40818a5a020436e42318462093a141c48d04630a0c11849c580960d8245ec4c902c11dfe60b8299117a1dfa4e0c22d04311cd639a87fc83df0ce40f749bf85a21a124b8c585055a0abc2d183be92a71dc4123c2471ed11c9616885990e4a326408048ad886610b445644fd929a13f44a9493d885a28ea49bcd85022e32a247ccf030b3a035a3a2c4830e8923766548dd5023234e2455c391168d04e609c85d308ee161c43f45d3827211e20ecc01503b222aa09bc0210026174c1118137014d232e02784768743121c1d04447888e13f461140e585660392464c221043e32ac1368314918717b40f481db118517b616482cf01ea17b2461c01b0bda0b2a45ec299182e0c6c0c083010a7e080449e48bb98fa20e245ccb750ff91b6e15686da8ecf149c0f1828f0e521d9c1274891867e270241dc6bd060120a60f58ce28ff303ec00047838ea217923c0cc5b00d51dfe1808779813e08041794777835a00da1a8c35114d51dce06b80f88ee3011402481668ec712d483183251bed1d861458f768eb33e1c44984ce87ab0c5c1ea84a88eaf2df41c68c608eab027c1ff46ad832e1f4a0fec8b30d5a07f23a6c3ef014d1d2678180d68e130a3c83f85270b621f6c38447478b660a92262c97109891ad62ac83f50d6a0c623a2c48714951d0e1fa80a68e7f))) (q (q (ReplayFast.packedGroup 6 0xab600b82af02120ab42c281e915aa018c02e82c507aa0c941b583bf03da116437b8b5d0402132417385a103ad0f560928c5914c10b9e17c869d05f2392c71a867d11da141c483428385f21b0c33e8959152a256a09dc05d0d8619f4157810905f204ea0f4c06303d20aac080803683d3018c46181e90d36078c17341e983d2018c01182830d350cc63ca879e8507078c141432b8cfa31f4229895b129e142472e41e98046017417c832b064a0cc41df84ad07f213141ea81e30ac207a21eac32b095a0fe402e839107aa1d543448bf28ac3158416444c580ba146421784c48ac315ec18883930ba913164778519080a23b4363903b01ce223a256c32b06d60fe2195c02307f2131419584ad0ac204040f1857b06220e642ea456187f21314195805d072e16b220bc519085e105a256c0210046168c02e84ac8657008401183f9098a168c195805d0d861b843e5867d0b1a035c4ad44c5898a1584080869a8b5b1d543428bf28ac3161c2fd44c58dc20cd426287cb07f2158403483fe8ac33f0c3aa8bf2898b0c9c19a805d0dc20fe41df84ad064e0cd42798cdb09de0b2422b8209040a1582256c6c30b5a253a20bc8ed0a3223bc20284ad098a105a132c265053d1b8603188c30046276a363c7dd0a311abe00b80230d5e0ed235bc87f09211a9e282850b146d1a16064829e8cef14d452445a1841a330a221c00b1941089e476867d0a32110c28583430836198435b85a0811302241138a3c8c0f37ec72984bf1cb916b6361858f01d219f479744438cfa110c28cc8fb05e2239a188c2210dc20872168c6c312a908a652386ff1439089e19f8343142d02261a0834313fd018e28c822900c616bc04481e320822804033805d05f21b0c33e83a701b2129c02a40898452018c1f8805d011207ac113858d0d863c3c36882d1082612ec7cd849685a3098479a89ed1015098652488a51019089e3d588ed0cfa10ec49d860683d31b0c07cc5410621036649b8e34811301741148a0100ce018c110821d025e09841a740638b5a07a40f1806305561cba031c6c70d4e08a42d6872703c6017417c81e9036a03e450583a70e5603640318ed307ea0224113839b00a9089e113848b07ce42ba113c4750f563b4c21381b519c21eac45282d080c707ac0f480f901b21cac02e81d100c611d423e82f9044e3af40da8684844f1c4c113842f1261018e17c848b00c619dc11384351289089e47688ef095a13ec11347138f5623b447784ad044e13ec30346c795aa1a9a33bc8ed0f56199433a86768d4f1a9c15585ad03d2210c39581e30d1d1a9e2d681e300ba0be40f581b508ae06ec0eb8c7d04261a7447d88a50f591a865248f3f14dd16b611482cf059216b450046858b1e1d3c5c14677914a2f244944607914a24c22d6c06700ba06d41d3860703ad155e6ea81151b090b9e1478fe3043108a617382290a330aac42187fd03d2040407c80d50d1d0f56052812f17e50e8610f87790e5108a61d082cb04521a9c12e43a18452017417c83a1128607ac40288bf16fa1b0c2a0867d01d207b472f43a1941608a41af8ed30e46282c11483019dbe0d7216ece5319720e2472e42298452129c180422984520b3c16585870b0215ec2c282dd08b10b4633b88fa8453116456a83a71286017417c82d105f208a21b7c67d062303a471d430180ba1b0c18881010af60aac22a85ad06010c4618882ab0e690c4622a805d0d863b4c180cc7d05f219f471a422980aa08a437840639c72018c71b42e78186195a168c71700a908a647784ff11d9089e2c78f9c837726bc084412f814a027414f40e19ef23fec17640d79e1e1b4479a8ebd090629b2031c3a106dd0176031801907e20172031c2d100ba00642cc8063150e4104165858107ca1462031c0e103d6078c168805d035e00642cc80631eee0a1410980d704520b9c82a40d78bee04ba031c0e103c61cdc02e82d101c2018c1098315063606041808fc703d600642d781e901f2166447c805d05a203840318213062a0c6c0d7809911560062031c0e103c61cdc07081db03c60b440318ef70629018e02e82d100320a14031855707a9018e07081e900ba07ac1688063003216bc2ce80f90b321b0c781854101d21c4c06b406381c207a402e80f905a20b140dd86850622018c0c789fb00ba0064168820504e607ac21385af211614c41134685894e404a070c05d00320b442cc8ee90ffa16042bd85850d0a1dcc03380e105a20882070c01900ba0b4407086a106220f52350c285062e155e0d3834e81c30b4402e87fd0032166477485850af61604342877300ce0a1413986a101c20c44031818f0aae0b444e48ee9003225c42bd8f1f071e109c2c381250a6211d4113cb5f044d1a86168805d094e0c5a342c1af1eee0a2c097cc131eee06b42dd8063030e058c1e9904880bb0b44097805d03c6210c0ed822e8c0f15ec78f8456825f01740f181db05a204bc60b8607006e3bda309c6c31001181e168812f11e6305a097c05d03c604bc01b812f00ba078c0ed869b003504be02e81e901f2035409782c503c60b4434786a08ac3087c276839c8aa70d145244229825a1a12097c05d04520064142821303d6078c1688599139204bc79b8c7d0c26075c0d1834c825f08a414b828505a2115c78f85790aa6029c0d1812f031e15822a9c2d100ba) (ReplayFast.packedGroup 6 0x88c1a7812d05da0bbc0fcc94f12b21b9c071c53512b5035e361845718fa122c4008e031d1a253c25f8933083618ac601894680cf01540ac81e300120aac36182d5000e16340fc80e30446019c06b842704020bbc4ac82ed02420f941a789251732090c499420187ca08a206bca0b0a8a13cc107839d00960f941b0406781ce115c06b82ef05da1cac03386f481c7001c1b5815903c600240738055055616cc02e86c305aa16640fc822d0416080451284ed09ca167c3a5877308063b6c021824f0a5a299409c89331dc60bfc0718249089a2752124c45718fa181c492834510f5090e40d893e84531b0c0fc858d04c21b0c7978535045108b60ac81e3001231e40ac81e30b32086c121905483f328f41a9880281af1b0c35086c301ad05660ac81f91089089e361890883f301540ac82c1040e085416381d1000e0b5402e868f02423de45ba826b09e60dac15880e50262422c0a286c303f224cc1f28405124a1b041a283cd12b107e60da88ba82b303d42e881588363019c10d4159997e0b3402e86c300aa0b5407a81450b1e056433e8c790e7a13ca0acc0f5045a086a0a2c6c3129d03e67a4821a81eb017400481c1197e13cc1568c79043503864f08a150e56019c156821a80c710ec24b400780aa0b5402e80f900161b0c2a0806301d20aac00380091ab608540f1868f03623342003c05d01f2015416a80630556001c36180e90a82051c005825d058e03d40ac80e11c0a37e46dd811319a2417410b806b1a1238cc1d586c9088504062ce88e4800f015416a80f900160174361854100c603a462e810119a2417410b8215041e342471980091c0a38a401e81bf000e01ac0fc83ab0885040602e80f900aa0b5403182ab0d86246407485410016051473881010012356c0f1868f03633de40878dba828b1b0c074854106fa0dcc74240f984ba015407c905d042a083c0a28b7102ce0b340d5857b0b0a01ac00b8df6828b017402a82d501f2085410786c3028a002433e82f91232417416682af19861af458b8b110362041c67b89a91a8a36640868de4828b2dc407cc22703c603e400485d1059903e611381e3028a03e42cc835f06b2008c29680870c6a16ea113c14500aa0b5402e85990d8609240a285990b66089a124c67d05f2179c113c2270b75051602a82d500ba09240f1814500120be439186c304c9051602a82d500ba1b0c14680f900ba015412486c30586078c16a85990b66017c112801b08b224641ae8eeb15e611b4276897f0289092607c825d00aa0b5402e85990d860a0c16482f90e4619f42f38249058a0b72164c6c300aa0b5406cc1ed01b10b1625385bb02ce0f4c297428380ba1b0c02a82d505060a3617c872304cb19f4132428381f20154161805d0d86097416a80e102b20a0c15681ed05190ab6064825f053d0a360c8870f14f626ac13b884e85071b0c21380d8844f0f3c2974145851a086a07cc6c300aa0b5402e82ad05060d6452183cf01f2078c33f823081f3051416280f905f211642c682271cb90a0e02e82ad05f2015416a8283028909261248445147a29241838994844f089c30742c5886e11144ca896b148e065c33b8520855b015416a805d05560ab400481e30d1e3de422c81ed107226f431b4227844e29ec7cd89aa855b015416a81451416040422c8300850f044c65b42278a12089a141c0f904cb11640f682dc84bb015416a825d08b6002c4ef85ec84bb015402e825d042a083c132905d16e20b3466181670d7a2592132c05d00aa0b5412e8215050e06d439182f918fa117407c8de31cba1d3c1418264850f2dc400442838a1a142c31d8a6684cb1424184425d80aa0b5402e825d05f21c8c361832a84bb015416a83f900ba16641558c7704ba0b1c0f181b508ba31f43478f791071097602a82d508ba0fe42cc8c770012282c08083010e45089e40685cb136d07a6361867c83b70fdc7d641d781121a9c282889083770e6418840638a821b0c17c80628203282c1af40f98f561464076822680c719f422140558b3207a402a8063145e22e41f88287013e195c1d0406380c6078c422406380aa166416485810af641fc2c3871480ab018c07c82ab02021ff40f581e900aa16bc09dc6c319a603660c8894e80ab036407c82ab0ffa076c421806301c201740f4815902021a3c45c8c2b025a027c32b8493118204ec02a8263074104ee2a085bd006503e603188c300ba1b0c0f4813b0b5e19f417c80d901f104ee0dd87270376250c02e82f901b2039c5b881d702020b240e8813b0bce2a6c2978f1f0af215dc1e7833683af430c0ddc0d90a82017436182f906dd04ee28c88ed0e2e0d0c20b40d983d2018c02e8ad501b20aac3fe8843118604041d381591172027c100826b09e60dac22c8fad03ad036603188c30276017417c8ad50b321b0c33e80d906ca0cbc1b5863903da116457f828281b301740f48ad50d8604ec1648101172a06ec06c825d0cfa0be413282ad0976104c24b82771c550ab66cb84a519b9099617c855705cd036602e813b0202018c164825d03d22b541658b9503761b0c33e80d905f2166460885e7043e080402a81a50699097610284f3047f2c5c13240d985f211645b880d88277018c46182af02122b5402e82ad059e07ac09d836b03da116412e8213047e0b9a09dc2ad059e2b5453082090275)) (q (ReplayFast.packedGroup 6 0x7ce20484871599077e0cf866a829319043148633029100960f981df00490b662d88b8c81c31f9407042c587be0b1202bc05700e20f6432441f9916a059a0ccc7d303f206644d042a9995a32c42308c86807f00fc1f882e08093001c16c4045822a045c64b403f85520b8442285b31e7a0b7400b804d007e01240228771197e2dd413584a707d6313c2d98f3d210e0b8c36189d7139e279c4e1882313e10b8e1b8835c85c300dc42242a98552432442242a98b2a0b7400b804d007e01240228845118e313c01b85e502ce06945ce8edf100e0d741548c4308ce242c487877512250b760e2800703ed0b6e2c985350dd23c3c35f86d11f0a17142308ca685ab2a042be8a028593074c16442cf85f200c215ac2b51dbd0b362c98eb28597367c32742c9800e21b2162c0b304a6264a161c02b167503d636780f4858320e45ea82c1105e046c63a42c197aa269c63341798b660be4018839f0bce05e442842a98e8e24420b2c16705520592158c84513810abe00f801303ed0ab670683df1c250aae23485370f450aa60be8c34854b16442c988ae85373f247fa428d908203c43c842898906332c5ab8ebc850728d40cc87ee84eb0d0c44d426591be13ec46c42618f822a7c1eb425d919a110445b4225844a0092124c42d0865091e02481f684870d0c1a08984845b188c316820084533fdc4ee422781a60782100c2a70d9a0b8206dcffb01b605820fcc3030d5907d62ca8ce483d7059c06a883c83c72d2c0b141d5851214f418a41b1821e35920cec1ad2091065614585ce82f31c5c1b388ee82b306240534101886a2f2207cc07d08e103d640f90a081e7011412340e5942210a44ff40e18ff610a43f740d9946a0d14508401b84ee006a050c0890141035e2c789b28147154c50f4067885e28f202ec84113fe01d43f7405596d228f200dc44b1a3e322c0878d5e801325342808948800f017402a81eb000e22042be851b0012006c3b3405d8012001c43e805580ba0154004806705aa07a2033c0a300ba002417c800700ce149c06c406780aa0b5400486c300ce028c02e82f9000e035c0a380d90a4a249439688f50e62253c41389590b1e3c440ca819d0b1e3b042da876f1faa3c8c13a86330a760aa41d18f6705c503662cc8fff12d21f6c01840d780ce015416a86c3129e18143df40a380aa0b54361894700ce017402a82d500121b0c33e809b833e2022033c05d00aa0b5411340098012001c2d986ec80130aac003800900ce07ac0fa4067800e00242cc85b3006e015416a8145054a017e1f881ec8013001c00481eb117e1b6c4f440098012015416a86c3028a163c352868d12aa3bb44ac404b8b1e28ca004c5b3000e166483f8007001200dc1f880070012015416a851b0d860362004c00700ce012c0f1828f0a4e002412783f507ce1e9a025c067000e32fc025853f16ea026a025c067000e146c1f8806700ba0aac65f84f306d61b0c02a805f05aa028c16382b101ca31f402540a380ce001c65f809b80120aac36d8a1501361cac14d81b080cf001c2d9859900ce028c0f1828f0a4e093c004905d0086086c27484e30ee5028e00380670a7e2dd436d822a80cf001c2cc8a2f00ba0aac65f84f300aa017c16a806708b207b4163821516ea26f441c409b814a08aa033c00914163b7a025c801129e163c7938946803b067c04d400780aa0b54361800712b5006e0f58a4d0b3214ac0bc888314061aec1aa85830aee2794118400780ba006c02a82d5000e1b0c07482f90cfa150406b4007800e017402a82d50d86006c33e800d044e007430a88410b223cba00ec53510a62b74523401b8d86015416a800703d60074025801b149a05e403380e90d86255405182ef12b2249416d8933127e16443ba40a38b821b4436c86910c823d34818885280cf001c0f5817901e9006e02a82d50096019c00381eb00120aac2d98599096e028c11281010035028e02a82d5000e07ac0258067096e0ce436180e90a820b4405182ef05b624644998333127d028e0f58687001203cc15586c305aa0d4433f87e3082a1ca461585ef064a140c4e889f113860e8c4eb4067800e07ac155805505aa20a45be800d213a00dc50a8c2b025a116424981d48097012c033800703d60024155805505aa056439483550145019e00381eb00120aac02e800d197e0382025c00703d60024155805505aa019c07c804b02b31b0c39582ed05de0b4437d86d10d2240c44ac40f980ce1ca4051c00703d61b6c00482ab0b320efc76685830aee14ac3c7872b007a03e2033c00703d6002441488a316f9007602e80550556001c0f580090d860b544da853502b226c425980670d0e03cc3368995003a260c52683bf131a0ce405182ef05da0b6c09083571339007602e82d5132a11140fc8339003a3cd477682ef0d260b6c7868788803b1b4c33d801c83f307ac25b406780ba1b0c02a82d5136a05644d884b3000e07ac00482ab00ce260c0fc872901c107e629a81eb00120aac295863101aa0cec2c582ec80cf0174361805505aa26d40ac89b10966140c033833a82b3001c0f5800d01e9035e6108f2e800f015416a80070d8603a44a786c30ede2562033c6910d3e14ca02fcf791dc6062c176400780ba015416a80070d8619f40fc400782b2078c02e86c3000e015416a82ab0012039c033805f01ae) (ReplayFast.packedGroup 6 0x1bac01b8135044615a41588787145e232c2b9887f014d0ac609a806f00da152c29a82b10eb6021c0e08cf8856301c40368653078105560aa81fd800e1c320aac1550ec906be0fe81af182e0bdc17a87430ea61d3422a83591e6e31f472081d58d8602820d7c1fd182e0bdc0d781d483fb07f4158449781863eb2158ccbf0561122e29b82e4859f16cc1674443897e2442022c045088511c60d1831888df0cbc236cb0b161a16ea233c6c310a9116e29e82ec889b042c46884a88897027c2004443990a047c6b5421d843a1ec4077879288830f2c829443789f613fc48b44339fc6086a216c00707ad105e003815b01de105a164c2c9093d0026004850709f9105e3618a18882b141c4aa42b99ac6323c0878d2481af163c2da80d70c520ae2207c0ef0831101e36188268203204433a81008807001c45843fb80463d221f7cdcd05f108f625a823c857b10a415e43dd8b1e13021e6c57107990d7e2d8835e87af1b0c46f41d786ee075a1ead0ad0ead0f362bf86dc80ab308c02a42d386ee0b4a1e4c0ef09850efe2d981cf08c624421adc91106b6245c1df85230d861f5448c43bf91c60a8c2c990211faa074449c871686b7243448a85352012164c2b28dbc869b164c3628419053a0ce460482be847b166c3b184ce83f7102434041c98e0e074c13b823d0b26072415f814f03f50cae253879c86532b1c185cc3906fa30b217ec81501de210216cc53506550b2e1858156836f06dc41342c99fba19d2132c5930d51076e2288f36836314d4434414d82163e4418c41058a460b64082412982520f6c1f18e78825339d41ee8e82820b0fc41a681b10a460f2444083bf07e20fac08282cb079a0ca409481db059205340038c3104ca244c1c1899a84cb136c1328d1d022631a2165c3f1077e0fac1e6812903b60b2416583f1069a0efc29183c905fa039c1f5835b03b605342cb82c1111a001c2d390550fed0f36778810883630fac6d041298a460d341f583f102520fac0a683f103b60dcc1ea83cd077e3bc408481b087ab0efc1f883eb000e30c21e6c1db07e20dcc1f583bf029a31bc6938ef1021225f20d8c1b11922043463f41b1823206c21e4c34d0b2e15f425c852320aa296c117434d87e207741a643bf8a4625e21a6c6c3000e076c07d89730bd63cf2194c1db0b9a3cf217ec8470999076e1f881db04fa22fa164c52307d6165c249818f0699053629183eb029a148c2cb85bb05920bf4194855c8757081c3b1437586260122164c5970a4625a41f5834c839b0bdc18c41c5838a1f1a0dbc2c9129d04e629281b7027216c423785bb0b32013a09cc3eb027214944b787c7039a1ada0dbc5250b6216ec2b884730ba60fac2484139827206dc29285b108de16ec2b9887f05da0fbc2a841b7836e04e609c82230e9906de003804e82570e9c0db812a85d716442c9885e855b25cc3fc42659a32136c686425d86e6354210ec0ed01d6217a0fbc0b703f107be82e81f88367101c0f741758046005c0fb415b881e0992094c59b17ce411a082ccab04de2b8207ec45719c903de01d88fd139903d6175882c816b1a5405a861681e722b412e403d81a600f407e403b877e372c0798c9b079a0efc6e583ab094e00ec0d9812902fe384c6ba80f5071e108c70640f5877e372c1d584a7007606cc5df8bc119aa2afc438403b828e0efc6e584a7007633fc0798c9b005202ac5df8bc1210203d41bb89dd043e17747d1807907763f0a07ac3ab080103ce1df8dcb01e60e6c7d840f3877e372c07984a51c26384407a8e11077e372c1d58b7100d634cc0098111020903d61c8841d1c1903ce7088ed318f900ee01d83d307a900ee01d83ab07f603d407b80f3043903de1df8dcb01ee057c69980f5193604747088c3b06ee043c6ba88d1055a056c6e0817502fe00ac0378e070166236c128863e81eb00ec1df8dcb01ee056c0af8d330756417405b839b1c2204446ba896703fa0ffa01dc3bf1b9603dc0af8d3302b62efc5e084a706ea16ec70880f5023a326c01d824b043103de1df8dcb07560f5c64d83c90366129c70884d9023a34cc3f683e501ed0f261eb8c9b00a2290c70583bf1b9605a40be8183030205fc6e08e131c1235d4037810f1a662be43f68e0707760f2405982551c1e0c841ed8f5310e50f5e1df8dcb20ba2ca41cd800707ca384407d8ed71a6604446ba417582ea234470940f78086057c5f8801901ed0f565df8bc10b750f3e0698892879b384426c811d075234ca082c1051ae90efe1df8c9b079a35d408a810d1c22304469943cd877e326c1d38d33023638441d581090026297207ec00701f90efe0308193023234cc1d38bec8757030c064821e87432c9459185ba86df1504727436b800e22ba1a8c59b08b10b6e17882da801f003c38f8f5b01aa079c1a8400f810e14ac2cb800706d6008400b800f0b7616cc07e805a86d7021c29585970b76196c410435f8b661694795435d87461ba2100c5930d7e3c442da8f85032608021abc5930b6a18cc55142018c5208020a4c1490b690d3644285ba866f164c6de85650c490a6e21a829a866714d44c0432f8d8625ca195c48320e90a962c782a48613001c42d426584ca2352183c6c30a290c062b68a5085cf1b0c4ad428d851a20520d4c6730352029a01fc03f11010b8e0d68fdb1eea058a16ecb59054d)))) (q (q (q (ReplayFast.packedGroup 6 0x18040b580d502ba224c56983e5168612fc1a583b3169105ae05881470b2a2cac0b581a102fb0c0c02441278b323de411340438b7216645cd8ac7057204645a983a11ef2010a060c0c50182049c5568b7f0b7216641848119030a11b4021c0d30085049e602856f0ad60834109803b17460e445fc84db09ea165c2ca895508762ffc1cc8bf7097e2522060c0c5024e03040c1412796fe16e455683090232049c23640c5818a0d7c0be818384be029a0bec571030605f46008475067a06941ab435f8b2a0dd207ec59501f90d6e2dc8599158e2e6c08c811307420f3c5a943578b2a184a184c30916790ae60898217158d072615c838903910ae615c8ab502322c4a19ec5950b72166407d846e865b16542cc832f15f50c26556811316fd0ac629c82b085b329c429a8a72856314dc53b4275954a2ae426e8aca83932a5c2a78a9c81bf001c39181c901be373448941c984ea1c8c0e487d511c509d616c88f705e20ac44888275122e243442d82a312ba1b4479a891484eb0bc442d81c904ea074c184828f10310c2642d859303921cf42ae42d981be244a158c7230b363c7c0e4908d0756411a13ac73917ae1f12117c2f106ad037e11784bd000e037a117c911045e199436882750a72245213ac723039217043ea878a845f23dc117801910b508be47b872301a20d6c48b8593086e31ca116c42721050726184835b045a23dc13a85b70e46072448b883312150726117881904ea1c8c2ca81d304ee072439c890b11c60efc3d74275845e20640e985930d4a1a0c48a8ccf1219092621382d8845f14b448583c9121908b6391822d1b9a08bc48b82490a521f0a124c22f0e460b5c0aa80190a5e12f406f422d845a245c117c0d10e4508b62a5872305ae37343cb836e83d7417444e816683cb08b438c40af815e08d413c41d982ea1102072c24901c907160f58162837b17c418c40ed8f3203b444d412d889204b209cc8930fa104a629182d502520714269412982520e5408284548253148c16a81c5173d041e0ec89da81bf0d6c42d40d185ae06ba05ac20f047901b603680b4812f01b446d402780da0342011c889068209d2002cb811251000e00280271eda008c001407986322a22011c47d07be0f6c03c823318d63bfc1358eb5045632fc01183b9076604e42e3833d09e901e60fe810901a6352c08581191bd5010e0f080fa80070f6c03c8e310006354c08c80931be5000e11980971a0e02f4620800300862a4204bc233046a2de4700409382fe197203cc07917d208cc0298af1046a2de45d8407987be0f6c158847d0c9613ac19680790b0e025a03cca6509c2139c77580030b12037c2b183e70d7a041a013c00508fa0f8c1ef83db0252009c4dc82330c9606f41dc83b300f20f1c0498769045e1b2c0834093814a2dd41af407987c60f7c0298d050052024c1bb80650bba3e8c0f283b307760f9403c81471daa37c40a58f791b8d04a655381fd0251009e1198027067b15e47bc8de9037b008c010822b014a041a013c233197e009c67e80979ef237a2013c32d066a13e2002c3db07be0f8c0028db31b7231ac6d5400587b611f40028d8b1b5a33641358233071e009c6c08b75071e08cc6b8823519e61d441d640279692000c1088999163613841b1400580060f7c11980051b4a2d146c480971afe009c2ac82111b9e41644bf83950b76133c297409784660cf2002c64b0126025c11984d509d60edc0158c6b1af2001403285db1ede09ac0de87ba876f08cc6358d1513fa33d47b68d83046a2de46b942c791ae0b1c1db43c1878a1f8a1afce671bfe3a14269835e875b3bfc1b1cd711b3a133c6d8835f8712110a19ecb7900a635bc11a8cf0856308cc7398e2f0562340c11a8b791bf90ac611980528473152c26a830683fb0e3c64041e5813a027c3b4822a82ab3cec0aa828b12423cdc0f28edc82ab40e414588c8825b328c66384dd19a102ee05282f7025a07340b0816311d202ea0a9c80d0a6a202a0a1c0a11625050604385e4819f33ec764407191521ea403a881480df03ec043889480db1b0c036807102820552036c06d0b2607f2036cb87019e1d0403886eb00de01b40cb815280e301c439840f581de24a2038c23902aa01c403685b1028603d419e8aee81eb050c41285b1010e03d4442423982aa0eb40a14155800e08e2067c0cf02aa3cdc2288019056206b40f78071047216c40a1860d067b182c1af42b1819e055479b845100321c6c0a082b107862a6a158cf3708a2006421382b0828305040a142b18b2a0d8c4b4806f00da03bc5ee90110dc6198c2ff8bae84730d8c54d415582aa1dec2cb82b100de01c44b4876d047219bc5c84239819e05543bd81050f0e1e14038869718350556158878516d61a5c3b281550dd601bc038806d0bfa19bc5d78b4f0e1a247c3b641558f0a001c386815505de033c03882390ef62dac34c8633174e1ccc17b86e9067a1e1a11cc23900de01c44cf855f0ed908e6377878502aa0bbc0678071000e1c3411c877b020a1ba43c3423980da1be20aac0cf1fb60a2c37780cf1fb609cc038806d05321e1c11c86110d16306c3c240cf8e420554003871d0e361bcc038806f019e2d3a0aac1550b2a25a4158c00706c505562d88071000e1c343c281550e662e9c317868d18362dac3c38f3d0ef505563c2800702aa) (ReplayFast.packedGroup 6 0x30e4765822b0a82034a093c38107be025a088c009016610745f040a9809a00d405483f90eaa0ddc2a180d281530eec02680350b8e02a41bb80d380122b1c5f78bb5183a315c62f80b3005a09540bd83e3012d02a602680350012100405480bd158e2fbc5da8c1d18ae2bd462f8051005a09540bd82350d5502be114807a8157002405980ab15bd015e004821a809b11f401a8009009a00e46168ac717de2ed460e80b304aa02bc06388e1094a0ffc1bb83bb00ca176c2ee85df0c863e8c322807b15ea247462383210692034c213838f1872015c247817702e61092069c5b90b3231442088059074102be0048bef158e00d45da80b3183a013401c8b9b00c202bc2f1861f00e6086a057c06506ee0dca039c00917de307418282550ae60bec057823315ea099c74f80bd02b20bb2030c16f00122fbc12a80b31872018404b83e10b8e317a01cc1a1156a00e4550404d806a00245638bef176a02cc016835b11c2126c25283770eaa01941dd83d10bba2bd47d1807a806b01cc01a82070ad615bc026812709ea165436189550a8201ba03bc11f173501be5d98bc6806b01cc03b806f006a07442b7856b0b2a034c55c820709ea044455240d381a630940e8856f0ad6165410384f5178a044608880f989b62552069c1d10b2e16542cc8a89029e081c20b815b022225540ae88d7058e035411980d301f203ea0aecb1509b62c0a088c5990b2e16540ad841709ed034e18180090ae616544aa845b01a62f8426d8bba81a7165c2ca80b3165a178c30f828104f213ec12a82dd12e901be01a807700de01cc00485970b2a0e3c5608be9184e02cc59685e30c3e034c58e8207058e2f34119825302b9034e2ca8599065e04ac0878b4c806b01dc039816b156a00d4549811102362a5c0858a9c806b002455485970b2a166410388d7058e03ec55280d30466051c1298a97022a2a740af8a8f006a05f430c416b8012165c08b8185040e235c16380d304662ce459a825302d5061608f811d022e2bec0858afc82d705ac30d85df165a05d608b8b4282d702cc2ca815d82fa09e203bc06f00e616e403b838f158e31440ae83a111ae034c08b8b5282bb01bc03b838f18a20474563407780de0ddc03985b9158e30b401780770742043c5a9820700122fbc0598c3917a2096c62f809302322e6a03bc00917de02cc2cb8599058e03ec1198147118a17747d18077048a2bd20a7c56f0ad64312037c0df030a037c0378ac70456075c2ca81fd16a611742538113173501be0a780df07120e1456081fd01be01cc2cb85950b32117425381c911ae0b1c07d806f01aa03e41fe414f81be165455a822b184e07f45a1845d0226129c5c440c58b2e0c9c1e2836080e701cc5568bf7009a0314602812717f2053c26a84d71296301a0a7cbf7009a049c5fc800917b202cc2cb85b90b32053c1e5832717f60b0c3f9846c829f00245ec80b317ee0f140b58fe117f5049e2cb838d12bd0316004821e80e7070400485970b7216645ec8aad180e095c017821f180a070c2a68b2d071225442ed80df0466191c1238bd308da2fe41c7811d17fd00260048595024e031406f815d00e62a7c12f8ab480e7053c0ae80730012165c2b7856b0b2a13d42ac800a829f049c0a7415d824e0572039c12700e6053e106820b155901ce0ba800906e605d4039800901be165c2ca814f00162ecc14789550a16212a0a7c14f0d8605d409380090b2a25541b9827482eb15bc2b584f1038e16e400481270b2e165410686c3048209841ac80a11569049e113812682d72fdc1e88ae4824f002406f8595024e30e41c0816a824f002406f859507160e0c22c8c3280c301840c1830a80e7002406f85970ade15ac2cc823300e605d410987d9040a37dc1b8818480e708cc03980c5024e264412c8ab50012037c2ca8ac704bf0e1422c8ac084b3049c113c991044d08ae1c58a52844f002406f859503da11640ebcc2703ab0e2462841a1805e00b45d44127818a002406f81270ea206161948183830632f455c418386f60e0c55a412795ea2ba41c18a8e818b083410b81270ad615bc27a80090b2e16540628c04824f0324004878080e708cc03981850012037c2cb856f0ad616540c18127184a0e241c28ab91866083422984f500160fac0eb418580e630e40c1c25f00121c0476f416b88b23142039c00901be01cc1c1837d024e30b2039c07302bb2b1c0a7c217180901ce00480df06fe0dec1b280730b2e15bc2b585950b3203240938ab51752309c1068453113a129c27a8bc51626059c5c484db029e1e32093c25f001219fc11540c580161b0c4aa8559176503062cb859503a9010e81088ea80130ddc2ca8599018a03041058211042e010c00480fb065e2c045818afd152600b40588113023e01941968b1d0bb63e447b78b0f04b20ba41c78b148013031406082170086082c2ca815d153a049c7bc8008824f030410b820b02ba031454e80430b2a05840938009952e04545608457154a165c2b7856b0b2a0e3c1f880091571057606280c1042e010c10585970ade15ac2ca815d16ee05ac0938b2f022e2e4c22b838f07e22e2c004c4f509b600244aa416b95fa05840878f79165d05760628113023205740b08f7915f5057606280c1023e044c0588217008608441bb85950b321fcc0938b4d1666115c58284950bc2)) (q (ReplayFast.packedGroup 6 0x242dc855d00aa040c1bb817b00ae00bc02f8be9016609544a88003012d017e00b80090b72157402f80931735017e0268017001216e42ae83e707e20ddc02f809316f5017e017817b0a9602cc12a8b2d012e178c33882390b2e1654223848501b2145a02bc38d01262e2202ac38d00aa047c61340558012047c5f48c51165a2aac2f189771829013600b8595008e30fc5604047802e00e62ca805f18f900d63618a568053165c1ac85b9005100b62cc80fa805328a413040178012165c2ca8035002e013403b8029005a2aa45608057043600e449a8acb0a9a24f453d4039806a002400b8029005a2aa402b821b0b2e16543618a7b0a9a143c565402d809a005c03b8029006a00e4004802d17d22e845ef84bf023a178c338821b0e520ddc26a8054805b00d4004821b005a01dc1bb8035005200e4059801700ca178c338804d0e52135449a80470a9a2edc61784bf00ab10ec289404789aa0ddc183404589f61052016c07706ee00d401480390166005c03285e30ce201345d88c27097e0114394837709aa24d4288854d18a500a602680291372310403b8377009a00a4560800917d200d45d8802d118a176c323838d1866011400b832318f605c426a850f18a500a603b838d008a099c00480c7008e0154056802900f602c45bd849b02222faa014c0350052005c03b838d009a291405e859700aa1ecc02380c7008a099c055802d015e03140668a09023e048c5c540cd82b222f41ff40c58b32224a055c38d0b322eac057802b11262c02014c055015a011c0638035002e01dc1c680ab00f603145d58adb005202ba062c5b90012093c2cb87b306ee16542cc802d118a17747d180af15d208d4066814701fe1b0c1468b14815f31ec26a842f141901ee01a8017008a099c0048be1174200b45688b3a80ab011c0638035002e01dc1c6804504ce0ddc00485970b2a0eec1f283d107d202ac0b4807b17c22e840168b3b13f213ec02a407b815601ec5d58adb07b200a404b8c7b04ae095426a8bb715322e9203dc02d118a17747d1807b15d231ec26a84d70a862bda023c0c700ee0ddc01a8009008e0eec1e283d1175a2f940578aec808f031c03b838d008a099c02680c5017a291402383ff0992047c5c740c58b2e1ecc063803500ee011413383770b32031407f86c3137216e4004824f0b2a16645d68be515da2c6411a828c818b02ac0048147018a2eb45f28aed160a3fdc06640c58b2e0c9c06289c5024d031e01a804504ce165c0638abd064e011c1e280c5138a034c093c9230c6e059a063c0c700122aa403b804d071a049c05e8a450ea20ffc0538147046612542648a9d095218740c78ab0824f00d45508009155216542dc824f151e08d420940d3954200245548a8f046a16e412785970f6616542cc80ff0d860a3454940c780ee0e3455c8323006a2a840048aa9008a0ddc00b83bb07a22a3c03d85e91f2e3dec4c78acb09aa143a045c38507122b0203bc0170b2e165400580350012086c0ff82210b322a2403b83f906b20ff404586c3065e03ec0a14077806a002400b85950b2e086c00582211512037c02685b90b32031c275818313e60f4403b824f03da053419788350f061e72063c0170b2e165400580df009a00d4004856f0ad616e427786c3144e031c222824f158228a40eb40c781be013400b80350012165c2ca8a270c1e11145d88ac117d208d40eb83d115e1022e00485b9017a0a44171404d809a233a03bcb1507062a4a02bcaa1097e2ad2026c04518b20e3c022856f0ad613bc3944045806a015a00bc07706ee005c5638035072a00e40048bef118a176c323804d0b2a01142508456808b0e3c61c8395185a0c7c1bb859518ae0f7c1b4842316a6062c0228271069e115a022c4d50e5201ba00bcc51158e01dc01a8017008a0ddc0048bef176a0e7461c80b3005a01942ed8647131e26e46234045802e2b1c03b8377009a00d4004838d17de2ed401c80b300ca176c2ee8f6f1f46293c5e8826d176a00245f785b90396011406380bd1736093c57a8f75019a052c5b740458e762b240694017958e01dc1bb804d006a00242dc84d5008a0e345208bef007202cc03285dd0c8a192c0658c47002e0c7409383a108220d241dd83bd15ea02f404586df0aa1049e2cc87f2808b01dc01a84d5009a0e74004821b178609b400f80ad07d23eec0c0804480ef00d44678ac7176a3144030812680e71284229404d958e01dc02684d5001215bc2b5814f02b60ddc1c7839509ea30e40e38c2d17de09bc18f80b3160a176c2f186470c3e0da41ef8c57093601cc5cd415b80ee00d400485950442056c004807882b7129c229414f806a2ed208ec37700121664032811f01562dec08e8059160d049e06f80090b2e16542dc8387070230945f0835907a2093c574823505a503f633b8a4680ef2b1c62880fd0b7201dc08e83a080ef01dc25283a901a7315c054c41f16a5018606f8a9f0455013601a8009009a02a45638bef176a307462b80b304aa00b40bd80d307ca037c0308c51024e08ac7658c3880c30f94253837317362b1c01a8bb5005a0182069c03501522b1c5da802d183a00245f780d3094e0c645cd8305029e01861ad8060829f23ec2cb8ecb071e30b406f833f04862622069c04d006a315c60e817b158e2ed4016800917de09540598c51024e) (ReplayFast.packedGroup 6 0x10ca000c00107362952000c761041e08541f881ad05163f6c06d82d70072272c0c78195035a09f41bb800700020d3c1c88085007a1fcc35183b30fc2005c361802b12aa03a44e98045142636ec08a8e8e808b011450d83a3150500f60d6803c80030ddc0d6839309e61674000803d8d8600ac4aa80e9007a0114173403d807a284c0868dba8003000435140778856037a039c19701d60b2a015c007005501a6293806880df390c71f84611b85014602888948083010400b400180021d22036c001056901ae00086ae80d300044b4406780021c22032c0010e8d018e000907e80c3000455f405f80023aa202cc001145d015e000905480ab00042ad405180021b3a026c0010b75011e0008c76808300042d88ea8807b352469b8d511a6215546ad403b875e037a01cc001035a14b400181411d52021c38f88251f7a404c118402f88c615d42d5402d8b5615d44194017800e005a014c2bd08fd005e00b8860804f140c06f40179702249a00ac001039d00460e980d680170d041f880de80130d0c06f400395760006005800300020e440e380090b721574008859500c61fd4037820f180e2f642a68c048017000400185970b2a005400b800b0082257c0e3820f0d8601bc4aa400b802a000400185970ade15ac2ca8029004e002a014c0150006037c00880010ade15ac616837918720dcc013c20f09e1005606f8011002a2fe41bf8c04802b037c008802917ee0e146024011800200242dc855d0022000400185970ade15ac2ca8015004e314401e8bff163a083c2788416804f0e6c00140158b2a116400080030b2e15bc2b58595004d004600080030b2e15bc2b585950022005400b802798a2002c278820f17fd005e0008016802b0044001839118a2000462985951866071c26b82d0802300440008003001216e42ae80c309422b62008c00300220e6c46740118006030c5a68c4d00aa0e443c040018006009c10a801500060e6c000802f005a005436180030b2a16644b98c7d023601a45cd81a5002100be628802d8d86009c001802d0072083c0174039805a009c001856f0ad629a400085970b2a00e420b402d802a0e440014001802a1b0c01380030002083c0168391005f2f34628856f0ad6165461984f501f100b6001839b0029000600185950b3200b400080fb03f231f40d2865c800316e4004802d049e16540008412805b16543618597007600b4023802f160212fc033402f884e16542cc80fb00b200bc2548c7c808f000c2dc85990742016401e8b9b022a2d4a01dc27d000500b600185991626016401e8b89022a2d0a000c00916022c1c11a8000802b00543618027000600242ca8599042a41740f78973005a083c39f803a802b009c00180090b7202fc10a806b20ba00541278efc807716e4004824f0b2e16541d08b01160e2c4c00084bf046a213a017c027000600241808078804f1654013845714562ffa013c0030ade15ac2ca802707360e446028bff17f200bc01d84f509b6288c4aa402f8006009c602839717ee0e6c5ff85970b2a16641048ba3097e10ec015ca3d17022352013c003004e09f45fb40278b2a009c2cb8c050016000c06180df00120dec5fc84eb05e5009e2cb859507e20fac06f835917ee1b0c0444017801228c2001c027002e0fc4001802b001215cc2ca84910d6e02440b6818d063200bc6078b3f084230fc60a402f8b2a07a2015c02b004e005c2ca83f1071e31f4560402b804e00ac1c7838d008e05d40158027071e0e340238009005e045c59c402f805e009c1bb80b300ca178c0158027071e0e34023804d002e00242dc8aeb0ab9013602681171669013630f80b3002e152c129827f0606045c5448b3c808f005c00485b90aba009c1fa80030a96309c5f48c51165a02cc2f1846b0c3e305412a869504fe2e4c18189ea8057000c0c68027002e0fc42484027804e0134015801707d6011a013c02700c200aa026ca2b004d00ae013842701be00ac55a808b158d00ae01380170b2e16541ac83eb18f9009e013802b1581009e013804d00562a7c613404d81be005c06083eb198a0752013c027008f037c2cb8359190600ae001859500e5009e0018595004e01cc6194027802e0fac06f8383198a3142001c0170b2e1654026800301be009c0158c8306b20fac63e8c33070607d2015c0270006037c02689910456075a013c8cf0007005c2ca8c3f002e00e40238003002e0f9c1bb804d00a2152c00485970b3231345f48c15186602cc12a817b07be009c2ed839d18a21ecc162806500da2f3401584231726224c1b68afa808f000c00b83f5001216e42ae8aab008e2d346268055884630ca001c04d002e000c02a80090b7215741fa809900722d340898b9280ab005c02a80391829015600b838d00aa00e46134055802e000c02a80570152314202bc0170006015400480571672107c5f44057809a00bc00b805502f615c41f383f106ee152c2cb859901660954596827b012e178c11983db0ce208e40ec864b175a11cc25f874480ab00e46264003802e00242dc855d071a0fc41fa804d0a962aac0018beb1852315c60c80b304aa2cb42f1861f04fe1a54181896d172d000e00b854b009a0fd41f880090b72157402a838d0006302c5ed8b85183a02cc596817f1daa178c0dc81a90c3e0c0c128827e8007005c2a5804d07ea))) (q (q (ReplayFast.packedGroup 6 0xbc44c80bd05ce002c1f683e503d6113c231814502da197a005c00b005e00f47ed8a5500a602ec17a834f08b1014e05e800b14aa00f47bb8fdb035a01340038f31029a0ff40c3839b00aa014c44a40bd807a3f6c0d6804d000e0fac1f883f703d6053429e865104da086c05bc89f112902a60178096809b001c01780d70026029c2c98019009a1afa053c02f000e1c0c06b404d8d160aec173856506762262005c02f000e035c017800b0032043a005c031005e004c0268105028a023c44c80a703a6189c0058114814f00bc203408f805e01c600380d6809b00bc0038705000e00bc026847d011d0136017804d007a00c423e8097022a101c03a80131f2a28b41778b5b02ad0136018803d000e00bc7ed889905de06b423e82e7022a01341ae81350a7a02f40b1404d80263f6c17780d700e21764310403187d600bc01e800701ae004c01882cd0c4a050462a80a68063017c16a804d0062051444c80890499023e0408eb080e3029c15d404d80be272c2e7403d800e00bc139828b052e02dc01e804d025a02a4099808f00e22b8c37e4133852e05340c485f0825b00bc0268299021f164c23e86bf1d4202242df404d807a04b4026831705ee0a141a7803d021d04b60d385f0821f00bc003801308b22954087403d85320a142a2803d04160c4c2f88217042202dc14b828b053200bc279812d031a12844c88b7d02821c42096c4a921160ff208cc009028902de05b803d009a069c145829905ee0c5c35e820b09e60f941fd8ede809b00bc009804c821f03ec22c81ed1a7d0136003804c816f0a1411b404d81ae01160538624807b00bc1688899019a3b243468eec805f076c6e682d7000e004c01e85ab0aee023407d875918e200bc06a814c807b00f40ed82d7000e02dc0d6800103de17dc02680450a5d030e6cd8dd6816f076c6e682d7000e004c07d808d9a86023469d83471a7a037c63680c316c102360b983731a7900f60ed8dcd05ae001c00981050d6203ec1f58d4306b20dcc69d81731a79004e0098007065e0b5c0d78013000e0cbc6e687a305ae00f41558469004e0dba042c007065d00f6003801303b60cba009c0e70bca06b40b080131eaa2f8c018401381ce17940d6803d000201341e9889f016e05847bc8013030e223402aca55061a0b5c22c89bb069d004e07380010bca02dc0d681611ef200f452a8c1306320b5c1058459035a00f452a838f050a004c2a2908b05a204b408c810f010a35b201ec0e7035a05840c481bd01ce06b40b08be31ef200042f282ef007a02dc25082c080a702dc7988651011a09b43b8821a807b039c01e8007000204cc0d681610242118c015814501ae074c0778f57015d00f62508f368027039c0d68161000217943f58053002600f402a8f5f006100f60d680e70bca00041f580b7113e0fdc0b08fdb030e00f20bdc53501fd05de29a889882eb11641a88f1e81bf0e0c06f417386f6037a0b8c43901bd05be1b380de82db142406f416b88be124a0b4c45f0769005e23a801682cf11dc00b415f88f2005a0aec489002d04d609a801682b7102c00b4159881a005a0a9c5b1002d053e19383c08177068c05d414d8002067208ec5911cd501ae19a806a80ff03fc03f8898820f09942fe807281cb0d0406f40a7854602c2034c11103a6044a027cf1102050066293801900020a4c45983eb07ee09ac05381a7039a041a00cc52700d2013c00c8c7d08ba149c19780fb163e0132027c8991166013c3dc406980720132027c2d5028a12bc14983f111660f9c1fa85310a7e029c027806908e20bbc00b8613023a119407c80e518c5013e29383f5116614fc053853105260f9c1f882d5028a12bc083853d039a147435a81930936132c34b845b009e19bc33c858708f6184c00b814d086a12720a6c4b101f1052e24184c6828f14ac02b40fd8d8603f2038c6c300e10176361805c82871b0c0a941418d8606da099c6c305f9049e36182ac82471b0c141411f8d861d7a051c6c30145047636187ce822f1b0c4db41158d862492089c6c3106d044636188a882071b0c4c640ff8d86287a07cc6c3142103a636187fa81c71b0c40640db8d86221a06cc6c310e9035e361886c81a71b0c45b40cd8d8624ca063c6c310810316361884881831b0c53740bf8d86258a059c6c312f502c636188f4815f1b0c4b540ad8d861f5a055c6c30f9102a6361881481431b0c3d440978d861efa049c6c30fdd00ae361843f18aa00aa048c4ff01bd022e11180a681131b0c0718958810b1b0c003829901020a2c04480fd010a2d8c01540898d86215429a8852810b1b0c14c80fd010a03a425a8007069a0202042c299000e03bc040c1b107ad01ee099801680f30ac416c405b891a0204147840080a32b0c43140458a4a304c7bb86e504c608da01dc33f01bd00e601c828b1fd61234022803b043101161458045000e16cc18c882d1e66007c35186de808b00e41458feb091a0c0c2fc85f70be617d40df803b063229f47dc86b3076100ee2d8830f110900e601c8213042a0c6c18a8c710132065201cc5f7007200c42d883b50b6216cc043860b11ae016a01cc5b10b660c3c12281c480030b543b081ad05163f6c16b80070072000401d835903de0284301806303c601f41fe403d9376029a000c1ad000e0fc41458001089e01447ed83f30a7a) (ReplayFast.packedGroup 6 0xb5c000802d1e6e109c841800b125200e40278031005a164c02289ef0fd10116000800b125200b42c98f37084e1df201cc1af1262000400580d1007204044a24039800203443de80318002055401c8777006100e60008031035a064c01685931e6e109c01c8ccb125100e60168431000200c40d6802d0b263cdc213828911d500c601c8f3b006231c4824403986360a2c000803902623de481c8031000e07dc44680451f0e0c4201cc3171ffa0c6a018c001062e0c6c131804903b6011c3288001000e012401c89ad20723cdc0b081e1008a0abc1cd8310805b001c018802d10b900c60008031009a04a4029404d800e21ac000800710d201340ed886304923cda018c00710be000479b84270dfd008e011888a805b000479b8031000e00b44358001000e076c43189ad054a3b64434402d805a000201cc03900bd014e0038864809f3734000404d80023cdc00584548093000479b803180621152022c007141d010e07a8862807f40e40004035803e0abc188402b81be030a012c435085e24a200cced3000100460a980628007039400840018002001c00580590006152c38288631e1e120c36880810b7d000e00082e700320094015800300e200d406380af204207440e98939028900d603880ef000e1c141738025007e1aa4330886301a603cc80b841b02a63cf40308035028900fe012802b00060112015c00701f6001c197802b05ce009422b8c7d163e0182015c0250056021422b8c7d1a521f74091402b80020b9c00c80b90326001c01287050092001c00082e700320094197812718fa2ef402e402580160002007c591080a1722000c00f005610b401f8025001e00ac08f8b27000202ca01fc00f004a00ac071842d08ce041c08b402b819a00fc0078025019a00ac0388591113216d43198f0f0da2010c29a80f1066d010e44c80ab02860bc465382db0dd21714090839f00a500ae01580cc802703c4009402b913214d400780010056101a01fc02506a602b2012c00f05ce010c0668899007e14d4012802b84ee033a012c8990a6a00ac0818ec91a8e1a34012404383d2003c03885930086045c0bb8f2e808707a4058820100e1003e0038705009e010c00788631e1e1b4402a804d1586036202ac8630e0a02840cd8048801f013c003800f0e0a1afc7c282a305bd003e0078055009a103c05740558086003c06686b901c2423a021c04f000e010c0698069018e015411780ae80d3010c00380d3020a051400780108087001c02180d6809f001c06d88fb0087103c007c007001e036c5c088fa801f001c027804d001e02bc11780d2801f013c0078043000e013406c870502960fc44314043801207740a2400f809e0134021800f00d20d1416a8144801f003c1f3811880d308bc05f4043809e2fd4026806900de0414021406f828a01bc021406997ea0ce40e888bf028a0d140e9811307d60312027c04f00e601a419c800700ea2fd406b406980e604140a283450012013c003832f00fa04140a282cd07d601a203ec3e7022101d6003886301d203144188f7f028a074445f4073809e001c38280c70126034c2da85ff00e5013e003870500aa035c02780af0292024a027c055000e1c1406b80750d8a3c3403e804f1e8901f6003822f01ad01d602a800701ae08bc4758105028a01be1f88008809b16cc79e804c80b32e04066405580b2000600380d70002164c362829d0d7e1a2c04b889905ce01548134017826a005a02ac5650675014e23e816680970394025403b80761932027c0ab01e202ba026c0010275012643180f3199500fe000840680570004015403d95160bbc1768121213604d2017c13505d9000e01b8001800204d42048001026a04842d98063028e051444c84af0006015434b868d0cde1b54753833301fd00062d98063028e05142c7803d00020bb41508899095e017c02a81fb0d250006000818f02d600f2000c5b300be0bbc0178001028e05142c78053032600fc0248f1111f501260178147000205142c78345009d00fe017800100a606ac02682ef007a16cc0318147028a3b8c17f8049054215ec2c2809904da22640b4806f12460d84192840909f20f7420b803e80ab1474806817a80a7058407382ef007d0136177802f034a1b7c073871f007f051c0a288990b66018c00380d7007e1b9c20c80fc807f08ec051403d805e00f40b18223099100f6017808300fa00f40ae808a807b01ec00b815b044900be0238059028e051444c802f05de0224373402f913200f409a82ed0b0e057c00b802f073e11f441f82d0807b016444c8047009a00f406080ff0746051c0a284af0b1e00fc2b382a1208a0bb433782ef0dae170a026c047028e051444c8535009a0a5407c404d9132051c0a284af1e26152c03f86d10d220cea01ec12100b200f4060804701f2226424381f0807f03fc1d181f2807b051c0a28813007a0e9444c403d89020164090804700fe20ac78b402f8446057c00b8a650a8a049435b40258f4a051428e84b305a2147c1cf84ab026a057c0ad8159005e14ac112802512461342017c1350b0e0bb413485790d1e00fc65f854507aa0f32009c0770fb9002e009802f007a013400580a90062023c02a82ef0632064c0294055811e164c017804d0026029c15f8141020a02247974053986e101c03a8114801700f47ed82ef035a)) (q (ReplayFast.packedGroup 6 0x24ac00d80770029006e005801700be24ac0ef83f11281005600b800d0002420c495400d801600042c9800d003600740488035008e3cbc02580a7002a246a00ec0830b26379c1f889288037002c0b883f1004900365c08001801a002c0008026801b002c000801d02e200ac01c801b004600b400680ec805b229c01c402b80160fac00e817100160004015806506d60034450402b8016000400e802306b205c4022807d1caa3034729802b005a1ca470b803f1ca2136c8478402805b002c03e8045000200740118359005a00146f0812b03ee0a1c6ca402d80160fac293806700c6015c04780b50041007600b801d004f0184431819f004a120c24c813d10c900761f8800a80370fac00540178002002a006c40500ee00ea005c007001600f40778931001a002c01e80ef0106005c00d801d0326020c023803311ce0794497401d807a002c0778083001a3e9a00dc043138e007200bc00d001600f40778083002e026c0214017801a002c01e80ef014202641f9808300ba00d4478844d0326043408d84a91b2e11ac6dc400d801600f40778083014e005c07780830086009402a400b8016217c435886303620b92005c86b05d6002c65a88688017010401e821d008a04ac42f886b05de002c05080a300ba15ec01a811d005d002e03080e7004e05b402e8865000a002c006802d0036203a020c041101e21ac1758f9b00c1010642f886900823cd44354041885e00f4368862b008221ac42e8d471642054c540886480831b4410e86690c5606cc020403d807a001c2eb885e807b00f40288082807b014402c89291262013400bc92f1262164c024881d04ee011c02b82b7009e14a448d8d47007a04d42c3857b0566005c04b84a303c1013e023892b002a14ba024c5b315020124495404d814e239c15386211d423cd449740339262015c02d804d103a09dc02382b70a52246c497803d1a8e161402787510065016e2d98a81009b01344954059886a01560cf82c880a310bc5de404f826a058a01fc00700d900d6003853910d214e45c0892e80170144005402d809e002a015c093001500862c080210171007e35f8ea1210600b2002c053094e001200ccb8110c500160298019084e064c00f8007000900860358820803f001c1528cca8033000425a80190142278c09f401980020cac029400b8056000401f801f1292006401a800b0212042c1d388d1013200fc003801f0042121c03d87a301663482010c01f003200d400581091f1e02740858f9111a2026401f84271c6e376c05480b3026e064200fc00b0212007c01f8f8f014a080c01080cb0a9203da01ac02b007e0004005800712c23e3c0848035014a0a3c5f9402b8016042406e8021003e3e3c052810b1f220e9c7bc802b00b2023c101854701960bb407b80a911b900ae005801907362582005c0550056002c0f3805b05c2006400380fb00ea0e6c446405b807e015400581e7000200ac03c844b00b501e624b800b80aa00fc00580870f42134c18880790e15021e00580550056000429483f88017015401f8001005600640038a4d010e14ac02c8577099e0d541cc8221062202b412580af141e002c04a408780aa00fc00c87a10376134a02dc05b17e501e6101809f16c1017649680ef10cd0156015800700aa24ac02f894103be219202ac02b000e01e402a8005800a218a02ac02b007e015400382a5109a006202ac05d00de0154245808280f300ac003807900aa020c03082e516c614c45a0806880f301642bd802b000e01e4431885f033e0404567879305de0114176802f02420a6a03cc007054a00ac00c84271bce001202dc0c900f100c6043889500b500ae05d8007003200ac07d8099043a0232015c019017a00c425384a1013202ec1a38007111a04e4378814f01aa01ec01582a8806302ec00c8099017a02c400380bf00b215dc0188033111a283c1238310806729ac05b84ce8063006456b84a100c62a0406080190132150401880328183361c71e84231c8502fe2538018817b006404c905d000e129c0fc40bb803202640ba400182520002005c00b02c902e600582ce816b0fbc00040b380160662058c00b02f102be0058c34815b002c09740ab80161f32054c00b11dd029e0058518814736fc00040a189be000204cc4510001025e2d480008127169c000408f8b360002045c00b0f59022600589a0810b002c4824083801623ea040c00b130d01fe005898a80fb002c17c407980160a7a03ac00b036901ce00589a280e3002c4d2406f8016240a034c00b102d0186005885880bf002c480405d8016241a02ccf1f0001015600588fe80a7201c00040518002085405a404f8002082c108823c809b164c4988049809232d44974049800205b427d84df1259000e00187e6808f000c3d840458016215c42c403980061e6a018c07900120cc2016c00b10f201444374003800600c44948483004a2db2001c00710be0004005800307e224c426f88fb0b26065c075876b125a239c47882ef000236fc2bd89d902a1000e0168031001623ec0cb80eb0ed6239c2d9800300c62072001c001025224ac1f58003123500c6003885e805b001c42f800b126223ec0cb80eb000e03ec016892d02de009c12e402d8002001c07d859b0b52129c00588fb1a5a05b4495800d103a24bc13b85351a3e08fc697400b8002) (ReplayFast.packedGroup 4 0x2e000400380050fe2002a000c003000e000400480a100a6109c84189288017001c001801b00010026004800d00150026004892d0caa001c00c892c801b0fc40014009800e0032001c007002e00040048003045a014a001c0090006002c0478097084e000400285931256004c49480110322003c40e4011802212047934013811e025c213800b00ca01f4007881d07d60084031400f83a618f44734009801200344964009801a00244a440038006011c004c0090039000e3db800300260002002c015001a00140378001010a12bc055808f012e109c041800f0ace182404540058046001400f400f8106003c15d401f8016007c00a8083000200945b18068804b0fac1f3803080470034037401f80160054012802701060034000801f004601fc1a2802a8047020c029842701562ef200fc025002a009c041800d003e0044011802d00fe00a4044402d8106014c2138db50cb218ac333843d01020e940394023804a0054013808300020d145fa8080803f009400a8027010600042c98023068a02042148037003d00ae041800d0eba0222013c00d014201ba012c01501060024011c083003b103c0004015801a01c4041808f002a420c000400f801e188200ac427012d003600b8001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28977 : (runProg 6 (evenMask 217) (s28977,get4 s28977 0) p28977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h43 h46 h54 h61 h63 h64 h76 h84 h85 h91 h94 h103 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s28977 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5044,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),Z5725,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z6558 u28 28),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z3472,Z7553,Z3472,Z3472⟩⟩,⟨⟨Z289,Z5346,Z289,Z289⟩,⟨(R Z1208 u20 20),Z5866,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u63 Z2404 63),Z6760,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3778,(R Z7830 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z5437 u27 27) u91 91),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6114,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2671,(R Z6998 u28 28),Z2671,Z2671⟩,Z4290⟩,⟨⟨(R u71 Z739 71),(R Z5594 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1827,(R Z6312 u28 28),Z1827,Z1827⟩,⟨(R u121 Z2960 121),Z7242,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5215 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5761 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u43 Z2198 43),Z6597,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3563,(R Z7628 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z327 71),Z5367,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5974,Z1235,Z1235⟩,⟨(R u104 Z2485 104),Z6815,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3829⟩,⟨⟨Z599,(R (R Z5458 u27 27) u91 91),Z599,Z599⟩,⟨(R u1 Z1666 1),Z6158,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z7072 u28 28),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,(R (R Z4343 u27 27) u91 91)⟩,⟨⟨Z782,Z5633,Z782,Z782⟩,⟨Z1876,Z6358,Z1876,Z1876⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7270 u116 116),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩,Z4946⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5275 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1105 85),(R Z5780 u106 106),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u12 Z2255 12),Z6658,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3619,(R Z7744 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z366 71),Z5394,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1316,Z6014,Z1316,Z1316⟩,⟨(R Z2581 u54 54),(R Z6861 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3874⟩,⟨⟨(R Z649 u69 69),(R (R Z5488 u27 27) u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1724,Z6200,Z1724,Z1724⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7134 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4463⟩,⟨⟨(R u1 Z825 1),Z5658,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6412 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,Z4966⟩⟩,⟨⟨⟨Z141,(R (R Z5319 u27 27) u91 91),Z141,Z141⟩,⟨(R u71 Z1161 71),(R Z5833 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R Z6712 u116 116),Z2310,Z2310⟩,⟨Z3713,(R Z7796 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5418 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6060,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2651,Z6892,Z2651,Z2651⟩,(R Z4082 u106 106)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5517 u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1763 u106 106),(R Z6256 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2936 57),(R Z7192 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4574 u106 106) u117 117)⟩,⟨⟨Z899,Z5693,Z899,Z899⟩,⟨(R u7 Z1996 7),Z6506,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z7453,Z3355,Z3355⟩,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5051 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z999 84),Z5730,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6568 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z294 u69 69),Z5352,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1217,Z5910,Z1217,Z1217⟩,⟨Z2431,Z6779,Z2431,Z2431⟩,⟨Z3787,Z7839,Z3787,Z3787⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5441 u27 27) u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6128,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2678,(R Z7036 u116 116),Z2678,Z2678⟩,Z4303⟩,⟨⟨(R u71 Z746 71),Z5602,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1834,Z6318,Z1834,Z1834⟩,⟨(R u121 Z2964 121),(R Z7250 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4922 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5237 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5765 u106 106),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u43 Z2243 43),Z6618,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3570,(R Z7632 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z334,Z5371,Z334,Z334⟩,⟨(R u57 Z1254 57),Z5986,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6839 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3840⟩,⟨⟨Z621,(R (R (R Z5466 u27 27) u91 91) u106 106),Z621,Z621⟩,⟨(R u65 Z1694 65),Z6168,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2815 126),Z7078,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4354 u27 27) u91 91) u117 117)⟩,⟨⟨Z798,Z5640,Z798,Z798⟩,⟨Z1888,Z6370,Z1888,Z1888⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7276 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5786 u106 106),Z1115,Z1115⟩,⟨Z2259,Z6672,Z2259,Z2259⟩,⟨Z3645,(R Z7763 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5399 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1336 u94 94),(R Z6024 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2605,Z6868,Z2605,Z2605⟩,Z3878⟩,⟨⟨Z653,(R (R Z5494 u27 27) u91 91),Z653,Z653⟩,⟨Z1734,Z6210,Z1734,Z1734⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7150 u116 116),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,Z4494⟩,⟨⟨(R u65 Z847 65),(R Z5666 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1954 104),Z6424,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3319,Z7407,Z3319,Z3319⟩,Z4977⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5841,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6735,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3735,Z7812,Z3735,Z3735⟩⟩,⟨⟨Z446,(R (R Z5423 u27 27) u91 91),Z446,Z446⟩,⟨Z1485,Z6074,Z1485,Z1485⟩,⟨Z2657,Z6897,Z2657,Z2657⟩,(R Z4106 u117 117)⟩,⟨⟨Z705,(R Z5548 u106 106),Z705,Z705⟩,⟨Z1788,Z6272,Z1788,Z1788⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7199,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,Z4630⟩,⟨⟨(R u84 Z904 84),(R Z5698 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z2069 104),Z6518,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3375,Z7465,Z3375,Z3375⟩,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5198 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),Z5736,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2151,Z6576,Z2151,Z2151⟩,⟨Z3527,(R Z7593 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z298 u69 69),Z5357,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1222,Z5956,Z1222,Z1222⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6786,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3803,(R Z7852 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5448 u27 27) u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1640,Z6136,Z1640,Z1640⟩,⟨(R Z2689 u20 20),(R Z7043 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4318 u27 27) u91 91)⟩,⟨⟨Z754,(R Z5611 u106 106),Z754,Z754⟩,⟨(R u104 Z1851 104),Z6328,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4935⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5256,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R Z5770 u106 106) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R u43 Z2247 43),Z6632,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3595,Z7719,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z339 7),(R Z5377 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5994,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2515 57),(R Z6845 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3860⟩,⟨⟨Z631,(R (R (R Z5470 u27 27) u91 91) u106 106),Z631,Z631⟩,⟨(R u65 Z1701 65),Z6176,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R Z7093 u116 116),Z2825,Z2825⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨(R Z805 u76 76),Z5645,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6386,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7281 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4956 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5307 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,Z5820,Z1129,Z1129⟩,⟨Z2285,(R Z6694 u116 116),Z2285,Z2285⟩,⟨Z3668,Z7769,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z398 1),(R Z5404 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1431 84),Z6032,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2611,(R Z6883 u116 116),Z2611,Z2611⟩,Z3882⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5499 u27 27) u91 91) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,Z6224,Z1744,Z1744⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7156 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4526⟩,⟨⟨Z864,Z5680,Z864,Z864⟩,⟨(R u104 Z1963 104),(R Z6442 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3331,(R Z7421 u116 116),Z3331,Z3331⟩,Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5853 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,⟨Z3756,(R Z7817 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z459,(R (R (R Z5427 u27 27) u91 91) u117 117),Z459,Z459⟩,⟨(R u63 Z1557 63),Z6086,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2661 u116 116),Z6910,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4254 u27 27) u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z5568 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),(R Z6288 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2952 121),Z7209,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4666⟩,⟨⟨Z908,(R Z5703 u117 117),Z908,Z908⟩,⟨(R u104 Z2073 104),(R Z6528 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3385,Z7473,Z3385,Z3385⟩,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5210 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5744,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2161 u46 46),Z6590,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3546,Z7612,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z317 7),Z5361,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1226 84),Z5964,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6802,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3809⟩,⟨⟨(R u12 Z557 12),(R (R Z5452 u27 27) u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6146,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2731,(R Z7051 u116 116),Z2731,Z2731⟩,(R (R (R Z4330 u27 27) u91 91) u106 106)⟩,⟨⟨(R u12 Z771 12),(R Z5628 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1859,Z6340,Z1859,Z1859⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7263 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4941⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5269 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R Z5775 u106 106) u117 117),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6646 u116 116),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3615,(R (R Z7739 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z362 71),Z5390,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6002,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),Z6852,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩,⟨⟨Z641,(R (R Z5483 u27 27) u91 91),Z641,Z641⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨(R u63 Z2836 63),(R Z7128 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4446⟩,⟨⟨(R Z809 u76 76),(R Z5653 u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6400,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3204 126),Z7289,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4961 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5314 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),Z5826,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6704 u116 116),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3707,Z7779,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z422 65),Z5410,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6044,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2620,Z6887,Z2620,Z2620⟩,Z3886⟩,⟨⟨Z679,(R (R (R Z5504 u27 27) u91 91) u117 117),Z679,Z679⟩,⟨(R Z1759 u106 106),Z6236,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u104 Z2914 104),(R Z7170 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4546⟩,⟨⟨(R u84 Z891 84),Z5687,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1990 7),(R Z6494 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,(R Z7449 u28 28),Z3341,Z3341⟩,(R Z4992 u106 106)⟩⟩,⟨⟨⟨Z269,Z5341,Z269,Z269⟩,⟨(R Z1203 u20 20),(R Z5858 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2346 u110 110),Z6753,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3762,Z7822,Z3762,Z3762⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5432 u27 27) u91 91),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6100,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2665,Z6931,Z2665,Z2665⟩,Z4271⟩,⟨⟨(R u7 Z723 7),Z5578,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z6300,Z1820,Z1820⟩,⟨(R u121 Z2956 121),Z7223,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4683⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z5712 u106 106),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z6542 u28 28),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z3447,(R Z7488 u116 116),Z3447,Z3447⟩,(R Z5038 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5045,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z5727,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2083,(R Z6560 u28 28),Z2083,Z2083⟩,⟨Z3488,Z7561,Z3488,Z3488⟩⟩,⟨⟨Z290,(R Z5348 u117 117),Z290,Z290⟩,⟨(R u84 Z1209 84),(R Z5869 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6761,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3780,Z7831,Z3780,Z3780⟩⟩,⟨⟨Z493,(R (R Z5438 u27 27) u91 91),Z493,Z493⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨Z2672,Z7018,Z2672,Z2672⟩,Z4291⟩,⟨⟨(R u71 Z740 71),Z5596,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,Z6313,Z1828,Z1828⟩,⟨(R u121 Z2961 121),Z7244,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4710 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5217 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1051 85),(R Z5762 u106 106),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u43 Z2207 43),Z6600,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3564,Z7629,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z328 71),Z5368,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5976,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2487,(R Z6816 u116 116),Z2487,Z2487⟩,Z3830⟩,⟨⟨Z606,(R (R Z5459 u27 27) u91 91),Z606,Z606⟩,⟨(R u1 Z1672 1),(R Z6162 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),Z7073,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4346 u27 27) u91 91)⟩,⟨⟨Z787,(R Z5634 u117 117),Z787,Z787⟩,⟨Z1879,(R Z6362 u28 28),Z1879,Z1879⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7272,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,Z4947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5286,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1106 85),(R Z5781 u106 106),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z2256,Z6661,Z2256,Z2256⟩,⟨Z3620,(R Z7745 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5395,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1317,Z6016,Z1317,Z1317⟩,⟨(R Z2582 u54 54),Z6865,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3875⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1726,Z6202,Z1726,Z1726⟩,⟨(R (R Z2874 u103 103) u117 117),(R (R Z7135 u28 28) u116 116),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R Z4474 u106 106)⟩,⟨⟨(R u65 Z840 65),Z5661,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6416,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7354 u28 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,Z4973⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5320 u27 27) u91 91),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u71 Z1163 71),Z5835,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨Z3715,Z7799,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5419 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),(R Z6061 u28 28),(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨Z2652,Z6893,Z2652,Z2652⟩,Z4091⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5540,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1764 u106 106),Z6260,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2945 57),Z7194,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4582 u106 106)⟩,⟨⟨(R u84 Z901 84),(R Z5694 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),Z6508,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z7457,Z3357,Z3357⟩,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5052 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1001 84),Z5732,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2126 121),Z6570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3501,(R Z7589 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z295 u69 69),(R Z5353 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1219 84),Z5918,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6782,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3799,(R Z7842 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5443 u27 27) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6130 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z7038,Z2680,Z2680⟩,Z4306⟩,⟨⟨(R u71 Z748 71),Z5603,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,Z6322,Z1838,Z1838⟩,⟨Z2965,(R Z7251 u28 28),Z2965,Z2965⟩,Z4931⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5243 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R Z5766 u106 106),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u43 Z2244 43),Z6620,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3589,(R Z7688 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z335 7),(R Z5374 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z5988,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2507,(R Z6841 u28 28),Z2507,Z2507⟩,Z3854⟩,⟨⟨Z626,(R (R (R Z5467 u27 27) u91 91) u106 106),Z626,Z626⟩,⟨(R u65 Z1695 65),Z6170,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2816 126),Z7079,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4358 u27 27) u91 91)⟩,⟨⟨Z799,Z5641,Z799,Z799⟩,⟨Z1893,Z6374,Z1893,Z1893⟩,⟨(R (R Z3119 u116 116) u128 128),Z7277,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4952 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5298,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,Z5817,Z1118,Z1118⟩,⟨(R u12 Z2260 12),Z6689,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3649,(R (R Z7764 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z387,Z5400,Z387,Z387⟩,⟨(R Z1337 u94 94),Z6026,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2607 u116 116),Z6878,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3879⟩,⟨⟨Z654,(R (R (R Z5495 u27 27) u91 91) u117 117),Z654,Z654⟩,⟨Z1735,Z6212,Z1735,Z1735⟩,⟨Z2878,Z7152,Z2878,Z2878⟩,(R Z4498 u117 117)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5668 u106 106) u117 117),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨Z3322,(R Z7413 u28 28),Z3322,Z3322⟩,Z4979⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5324 u27 27) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5845,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6737,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3737,(R Z7813 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5424 u27 27) u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u85 Z1487 85),Z6076,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,Z4115⟩,⟨⟨(R u7 Z707 7),(R Z5549 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,Z6280,Z1794,Z1794⟩,⟨(R u121 Z2949 121),(R Z7200 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4642⟩,⟨⟨(R u84 Z905 84),Z5699,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z2070 104),Z6522,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3378,Z7468,Z3378,Z3378⟩,(R (R Z5017 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5204 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),Z5738,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2157 u46 46),Z6580,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3531,(R Z7594 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z306 7),Z5358,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1223,Z5958,Z1223,Z1223⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6789,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3805⟩,⟨⟨(R u12 Z551 12),(R (R Z5449 u27 27) u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1649,Z6138,Z1649,Z1649⟩,⟨(R Z2690 u20 20),Z7046,(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨Z758,(R (R Z5613 u106 106) u117 117),Z758,Z758⟩,⟨Z1853,Z6334,Z1853,Z1853⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4937 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5263,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5771 u106 106),Z1076,Z1076⟩,⟨(R u43 Z2248 43),Z6638,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3596,(R Z7732 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5378 u106 106) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5996,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2518 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3861⟩,⟨⟨Z632,(R (R (R Z5471 u27 27) u91 91) u106 106),Z632,Z632⟩,⟨(R u65 Z1703 65),Z6178,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,(R Z7097 u28 28),Z2826,Z2826⟩,Z4415⟩,⟨⟨(R Z806 u76 76),(R Z5647 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6392,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7282,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4958 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5821,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6698,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3671,Z7772,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z415 65),Z5405,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1433,Z6034,Z1433,Z1433⟩,⟨(R Z2612 u116 116),Z6884,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3883⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5500 u27 27) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,(R Z6226 u116 116),Z1750,Z1750⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7159,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4531⟩,⟨⟨Z882,(R Z5683 u117 117),Z882,Z882⟩,⟨(R u104 Z1966 104),(R Z6444 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3333,Z7440,Z3333,Z3333⟩,Z4986⟩⟩,⟨⟨⟨Z247,(R Z5336 u117 117),Z247,Z247⟩,⟨Z1182,Z5854,Z1182,Z1182⟩,⟨(R Z2342 u110 110),Z6745,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3758,Z7819,Z3758,Z3758⟩⟩,⟨⟨Z472,(R (R Z5428 u27 27) u91 91),Z472,Z472⟩,⟨(R Z1574 u27 27),Z6092,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2662 u116 116),Z6911,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4255 u27 27) u91 91)⟩,⟨⟨(R u7 Z719 7),Z5574,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6292,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u121 Z2953 121),Z7211,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4674⟩,⟨⟨Z909,Z5705,Z909,Z909⟩,⟨(R u104 Z2074 104),Z6532,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3388,Z7475,Z3388,Z3388⟩,(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5211 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5745,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2162 u46 46),Z6592,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3547,Z7615,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z319 71),(R Z5363 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1227 84),Z5968,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6808 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3823⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6148,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7059,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4331 u27 27) u91 91) u106 106)⟩,⟨⟨Z774,Z5629,Z774,Z774⟩,⟨(R u104 Z1862 104),(R Z6342 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z3046 121),Z7265,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5270 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5776 u106 106),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6648 u116 116),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3616,(R Z7740 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z363 71),Z5391,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6004,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2556 u117 117),Z6856,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3866⟩,⟨⟨Z644,(R (R (R Z5484 u27 27) u91 91) u117 117),Z644,Z644⟩,⟨Z1718,Z6192,Z1718,Z1718⟩,⟨(R u63 Z2839 63),(R Z7129 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4450⟩,⟨⟨(R Z810 u76 76),Z5655,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7292 u116 116),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R (R (R Z4962 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5315 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5828 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6708,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3708,Z7791,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z424 65),(R Z5412 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6046,Z1447,Z1447⟩,⟨Z2623,Z6888,Z2623,Z2623⟩,Z4058⟩,⟨⟨Z680,(R (R Z5506 u27 27) u91 91),Z680,Z680⟩,⟨(R Z1760 u106 106),Z6240,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u104 Z2920 104),(R Z7172 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4547⟩,⟨⟨(R u84 Z892 84),(R Z5689 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1992 7),Z6498,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,(R Z7450 u28 28),Z3351,Z3351⟩,Z4996⟩⟩,⟨⟨⟨Z270,(R Z5342 u106 106),Z270,Z270⟩,⟨(R Z1205 u20 20),Z5860,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2347,(R Z6754 u28 28),Z2347,Z2347⟩,⟨Z3763,Z7827,Z3763,Z3763⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R (R Z5433 u27 27) u91 91) u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6102,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2667,Z6937,Z2667,Z2667⟩,(R Z4274 u106 106)⟩,⟨⟨(R u7 Z725 7),Z5584,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,Z6306,Z1821,Z1821⟩,⟨(R u121 Z2957 121),Z7224,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4687⟩,⟨⟨(R Z940 u20 20),(R (R Z5713 u106 106) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z6546 u28 28),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3452,Z7535,Z3452,Z3452⟩,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5047 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R Z5728 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z6562 u28 28) u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3489,(R Z7566 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z291,Z5349,Z291,Z291⟩,⟨(R u84 Z1213 84),Z5894,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u63 Z2409 63),(R Z6762 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3782,(R Z7832 u116 116),Z3782,Z3782⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z5439 u27 27) u91 91) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1614,Z6120,Z1614,Z1614⟩,⟨Z2674,Z7021,Z2674,Z2674⟩,(R Z4298 u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z5598 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1832,Z6314,Z1832,Z1832⟩,⟨(R u121 Z2962 121),(R Z7248 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5218 u27 27) u91 91) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1054 85),(R Z5763 u106 106),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6602,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3566,(R Z7630 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z330 71),(R Z5369 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z5978,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2489 104),Z6817,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3833⟩,⟨⟨Z609,(R (R Z5462 u27 27) u91 91),Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z6164 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2812 126),Z7074,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4350 u27 27) u91 91)⟩,⟨⟨Z788,Z5638,Z788,Z788⟩,⟨Z1883,Z6366,Z1883,Z1883⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7274,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5288 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1108 85),(R (R Z5783 u106 106) u117 117),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u12 Z2257 12),Z6664,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3633,(R (R Z7752 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z368 71),Z5397,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z6020,Z1322,Z1322⟩,⟨(R Z2585 u54 54),Z6866,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3876⟩,⟨⟨(R Z651 u69 69),(R (R Z5491 u27 27) u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z7143 u116 116),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4486⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5664 u106 106),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u104 Z1951 104),Z6418,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7359 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5321 u27 27) u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1165 71),(R Z5839 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6731,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3719,(R Z7801 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z436,(R (R Z5420 u27 27) u91 91),Z436,Z436⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z6062 u28 28),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2655,Z6894,Z2655,Z2655⟩,Z4094⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5543 u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,Z6264,Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z7195,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4583 u106 106)⟩,⟨⟨(R u84 Z902 84),Z5695,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z2067 104),Z6510,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3372,(R Z7459 u116 116),Z3372,Z3372⟩,(R Z5014 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5054,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R Z5734 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2128 121),Z6572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3505,(R Z7590 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z296 u69 69),Z5355,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1220 84),Z5942,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6783 u28 28),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3800,(R Z7849 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1637,(R Z6132 u28 28),Z1637,Z1637⟩,⟨Z2683,Z7040,Z2683,Z2683⟩,Z4307⟩,⟨⟨(R u71 Z749 71),Z5606,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1845 104),Z6324,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4932⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5248 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R Z5768 u106 106),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u43 Z2245 43),(R Z6622 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3591,(R Z7693 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z336 7),(R Z5375 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R Z5990 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2509 57),(R Z6842 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩,⟨⟨Z628,(R (R (R Z5468 u27 27) u91 91) u106 106),Z628,Z628⟩,⟨(R u65 Z1698 65),Z6172,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2818 126),(R Z7080 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4361 u27 27) u91 91)⟩,⟨⟨Z800,(R Z5643 u117 117),Z800,Z800⟩,⟨Z1894,Z6378,Z1894,Z1894⟩,⟨(R Z3120 u128 128),Z7279,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4953 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5299 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5818,Z1121,Z1121⟩,⟨(R u12 Z2261 12),Z6690,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3661,(R Z7765 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z389 1),Z5401,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z6028,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2608 u116 116),(R Z6879 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3880⟩,⟨⟨Z657,(R (R Z5496 u27 27) u91 91),Z657,Z657⟩,⟨Z1739,Z6218,Z1739,Z1739⟩,⟨Z2885,Z7154,Z2885,Z2885⟩,Z4502⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5669 u106 106),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1960,Z6434,Z1960,Z1960⟩,⟨Z3325,Z7419,Z3325,Z3325⟩,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5325 u27 27) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5848 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,(R Z6738 u28 28),Z2334,Z2334⟩,⟨Z3738,Z7814,Z3738,Z3738⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5425 u27 27) u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1496 u94 94),Z6078,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2659,(R Z6899 u116 116),Z2659,Z2659⟩,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5562 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6284,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u121 Z2950 121),Z7201,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4643⟩,⟨⟨(R u84 Z906 84),Z5700,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z2071 104),Z6524,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3382,Z7470,Z3382,Z3382⟩,(R Z5018 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1010 84),(R Z5739 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2159 u46 46),Z6586,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3534,(R Z7596 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z315 7),(R Z5359 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1224,Z5960,Z1224,Z1224⟩,⟨Z2454,Z6790,Z2454,Z2454⟩,Z3806⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5450 u27 27) u91 91) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6142,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2691 u20 20),Z7049,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R Z4322 u27 27) u91 91)⟩,⟨⟨(R u12 Z764 12),(R Z5615 u106 106),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u104 Z1855 104),Z6336,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7257,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4938⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5264 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z5772 u106 106),Z1088,Z1088⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6642,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3611,(R Z7737 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z342 7),(R Z5379 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u91 91),Z5998,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862⟩,⟨⟨Z635,(R (R Z5481 u27 27) u91 91),Z635,Z635⟩,⟨(R u65 Z1704 65),Z6182,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2827 63),Z7104,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4422⟩,⟨⟨(R Z807 u76 76),(R Z5648 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6394 u116 116),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7287,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R (R Z4959 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5310,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5824 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6700,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3675,(R Z7774 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z418 65),Z5406,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1435 84),Z6036,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,Z3884⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5501 u27 27) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1754,(R Z6228 u116 116),Z1754,Z1754⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7167,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R Z4539 u117 117)⟩,⟨⟨(R Z885 u20 20),Z5684,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1969,Z6446,Z1969,Z1969⟩,⟨Z3335,(R Z7444 u28 28),Z3335,Z3335⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z267,Z5338,Z267,Z267⟩,⟨Z1184,Z5855,Z1184,Z1184⟩,⟨(R Z2344 u110 110),Z6749,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3759,Z7820,Z3759,Z3759⟩⟩,⟨⟨Z483,(R (R Z5429 u27 27) u91 91),Z483,Z483⟩,⟨Z1581,(R Z6094 u116 116),Z1581,Z1581⟩,⟨(R Z2663 u116 116),Z6913,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4262⟩,⟨⟨(R u7 Z720 7),Z5575,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6296,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2954 121),(R Z7217 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4679 u117 117)⟩,⟨⟨Z910,(R Z5709 u106 106),Z910,Z910⟩,⟨(R u104 Z2075 104),(R Z6536 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3441,Z7483,Z3441,Z3441⟩,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5748 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u43 Z2194 43),(R Z6594 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3548,(R Z7621 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z320 71),Z5365,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,Z5970,Z1228,Z1228⟩,⟨(R (R Z2479 u40 40) u64 64),Z6811,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3826⟩,⟨⟨(R u12 Z561 12),(R (R Z5456 u27 27) u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1659,Z6154,Z1659,Z1659⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7069,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,(R (R Z4339 u27 27) u91 91)⟩,⟨⟨(R u12 Z775 12),Z5630,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1868 u116 116),(R Z6344 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7266,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,Z4944⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5271 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5777 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2253,Z6650,Z2253,Z2253⟩,⟨Z3617,(R Z7741 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5392,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1312 u28 28),Z6006,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2560,Z6859,Z2560,Z2560⟩,Z3868⟩,⟨⟨(R Z646 u69 69),(R (R Z5485 u27 27) u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1720,(R Z6194 u28 28),Z1720,Z1720⟩,⟨(R u63 Z2840 63),(R Z7130 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4458⟩,⟨⟨Z811,Z5656,Z811,Z811⟩,⟨Z1931,Z6408,Z1931,Z1931⟩,⟨(R u63 Z3231 63),Z7298,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4963 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5316 u27 27) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),Z5829,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6709 u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3710,(R Z7792 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z427 65),(R Z5413 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,Z6052,Z1459,Z1459⟩,⟨Z2632,Z6890,Z2632,Z2632⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨Z683,Z5513,Z683,Z683⟩,⟨Z1761,Z6244,Z1761,Z1761⟩,⟨(R (R Z2926 u116 116) u128 128),Z7188,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4562 u106 106)⟩,⟨⟨(R u84 Z894 84),Z5690,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1993 7),Z6500,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R (R Z7451 u28 28) u116 116),Z3352,Z3352⟩,(R Z4998 u117 117)⟩⟩,⟨⟨⟨Z287,Z5344,Z287,Z287⟩,⟨Z1206,(R Z5863 u117 117),Z1206,Z1206⟩,⟨Z2401,Z6756,Z2401,Z2401⟩,⟨Z3775,(R Z7828 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5435 u27 27) u91 91),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1603 u127 127),Z6110,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2668,Z6943,Z2668,Z2668⟩,(R Z4275 u106 106)⟩,⟨⟨(R u71 Z733 71),Z5587,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,Z6308,Z1822,Z1822⟩,⟨(R u121 Z2958 121),(R Z7225 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4694 u117 117)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5714 u106 106),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z6548 u28 28),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z3456,Z7548,Z3456,Z3456⟩,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5048,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z998 84),Z5729,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2089 57),(R Z6566 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z293,Z5350,Z293,Z293⟩,⟨(R u84 Z1215 84),Z5902,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6769 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3786,Z7837,Z3786,Z3786⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5440 u27 27) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6126,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2677,Z7023,Z2677,Z2677⟩,(R Z4299 u117 117)⟩,⟨⟨(R u71 Z745 71),Z5601,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z6316,Z1833,Z1833⟩,⟨(R u121 Z2963 121),(R Z7249 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4723⟩⟩,⟨⟨⟨Z35,(R (R Z5220 u27 27) u91 91),Z35,Z35⟩,⟨(R u85 Z1060 85),(R (R Z5764 u106 106) u117 117),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z2242,Z6614,Z2242,Z2242⟩,⟨Z3568,Z7631,Z3568,Z3568⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z5370,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u57 Z1253 57),Z5980,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2498 104),Z6835,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3837⟩,⟨⟨Z620,(R (R (R Z5465 u27 27) u91 91) u106 106),Z620,Z620⟩,⟨(R u65 Z1692 65),Z6166,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2813 126),Z7075,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4351 u27 27) u91 91)⟩,⟨⟨Z794,(R Z5639 u117 117),Z794,Z794⟩,⟨Z1885,Z6368,Z1885,Z1885⟩,⟨Z3107,Z7275,Z3107,Z3107⟩,Z4949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5290,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5784 u106 106) u117 117),Z1114,Z1114⟩,⟨(R u12 Z2258 12),(R Z6666 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3642,(R Z7753 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5398,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1328,(R Z6022 u116 116),Z1328,Z1328⟩,⟨Z2596,(R Z6867 u116 116),Z2596,Z2596⟩,Z3877⟩,⟨⟨Z652,(R (R Z5492 u27 27) u91 91),Z652,Z652⟩,⟨Z1732,Z6208,Z1732,Z1732⟩,⟨(R (R Z2876 u103 103) u127 127),Z7149,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4490⟩,⟨⟨(R u65 Z845 65),(R Z5665 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1953 104),Z6422,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3318,Z7382,Z3318,Z3318⟩,Z4976⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5322 u27 27) u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5840,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6733,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3733,Z7802,Z3733,Z3733⟩⟩,⟨⟨Z440,(R (R (R Z5421 u27 27) u91 91) u106 106),Z440,Z440⟩,⟨(R u85 Z1484 85),Z6068,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2656,Z6895,Z2656,Z2656⟩,Z4098⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5547 u106 106) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u43 Z1773 43),Z6268,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2947 57),Z7198,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4622⟩,⟨⟨(R u84 Z903 84),Z5696,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z2068 104),Z6512,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3373,Z7461,Z3373,Z3373⟩,(R Z5015 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5193 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),Z5735,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6574,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3506,(R Z7591 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z297 u69 69),Z5356,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1221 84),Z5954,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6785,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3801,(R Z7851 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5446 u27 27) u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1638,Z6134,Z1638,Z1638⟩,⟨(R Z2688 u20 20),Z7042,(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R (R Z4314 u27 27) u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z5609 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1849 104),Z6326,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5250,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R Z5769 u106 106),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6626,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3594,Z7714,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z337 7),(R Z5376 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R Z5992 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2512 57),(R Z6844 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩,⟨⟨Z629,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u117 117),Z629,Z629⟩,⟨(R u65 Z1700 65),Z6174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2821 u117 117),Z7081,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4362 u27 27) u91 91)⟩,⟨⟨Z804,Z5644,Z804,Z804⟩,⟨Z1902,Z6380,Z1902,Z1902⟩,⟨(R (R Z3123 u116 116) u128 128),Z7280,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4954 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,Z5301,Z88,Z88⟩,⟨(R Z1128 u94 94),(R Z5819 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2262 12),Z6692,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3663,(R (R Z7768 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z392 1),Z5403,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),Z6030,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2610 u116 116),(R Z6881 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3881⟩,⟨⟨Z663,(R (R Z5497 u27 27) u91 91),Z663,Z663⟩,⟨Z1741,Z6220,Z1741,Z1741⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7155,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,Z4506⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5670 u106 106),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u104 Z1962 104),Z6440,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩,Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5329,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5850,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,Z6741,Z2336,Z2336⟩,⟨Z3739,(R Z7815 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5426 u27 27) u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z6900,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4247⟩,⟨⟨(R u7 Z713 7),Z5566,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u103 103),(R Z6286 u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2951 121),Z7208,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4658 u117 117)⟩,⟨⟨Z907,(R Z5702 u117 117),Z907,Z907⟩,⟨(R u104 Z2072 104),(R Z6526 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3384,(R Z7472 u116 116),Z3384,Z3384⟩,(R Z5019 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5209 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),Z5741,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2160,Z6588,Z2160,Z2160⟩,⟨Z3545,Z7597,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z316 7),Z5360,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1225 84),Z5962,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6791 u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3808⟩,⟨⟨(R u12 Z555 12),(R (R Z5451 u27 27) u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6144,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2692 u20 20),Z7050,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4326 u27 27) u91 91)⟩,⟨⟨(R u12 Z770 12),Z5626,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u104 Z1857 104),Z6338,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7261,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4940⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5266,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R Z5774 u106 106),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u43 Z2250 43),Z6644,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3613,(R Z7738 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z361 71),(R Z5380 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z6000,Z1288,Z1288⟩,⟨(R u121 Z2541 121),Z6848,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3863⟩,⟨⟨Z637,(R (R Z5482 u27 27) u91 91),Z637,Z637⟩,⟨Z1706,Z6184,Z1706,Z1706⟩,⟨(R u63 Z2830 63),(R Z7105 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4430 u106 106)⟩,⟨⟨Z808,Z5650,Z808,Z808⟩,⟨(R (R Z1922 u69 69) u117 117),Z6398,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z3197 126),(R Z7288 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4960 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5313 u27 27) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5825,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6702 u116 116),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3677,Z7778,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z421 65),Z5409,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1438 84),Z6040,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2619,Z6886,Z2619,Z2619⟩,Z3885⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5503 u27 27) u91 91) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1757,Z6232,Z1757,Z1757⟩,⟨(R u104 Z2907 104),(R Z7168 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4543⟩,⟨⟨(R Z887 u20 20),Z5685,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1975 u110 110),Z6448,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3337,(R Z7446 u28 28),Z3337,Z3337⟩,Z4989⟩⟩,⟨⟨⟨Z268,Z5340,Z268,Z268⟩,⟨Z1197,(R Z5857 u117 117),Z1197,Z1197⟩,⟨(R Z2345 u110 110),Z6750,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3760,(R Z7821 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5431 u27 27) u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1582,Z6098,Z1582,Z1582⟩,⟨(R Z2664 u116 116),Z6923,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4266⟩,⟨⟨(R u7 Z722 7),(R Z5577 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z6298,Z1818,Z1818⟩,⟨(R u121 Z2955 121),Z7220,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4682⟩,⟨⟨Z915,(R Z5710 u106 106),Z915,Z915⟩,⟨(R u104 Z2076 104),(R Z6538 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3443,Z7487,Z3443,Z3443⟩,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5214 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5750,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u43 Z2196 43),(R Z6596 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3550,Z7622,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z321 71),Z5366,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,Z5972,Z1232,Z1232⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6814,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3827⟩,⟨⟨(R u12 Z564 12),(R (R Z5457 u27 27) u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1663 1),Z6156,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z7071,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,(R (R Z4342 u27 27) u91 91)⟩,⟨⟨(R u12 Z777 12),Z5632,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1871,Z6348,Z1871,Z1871⟩,⟨Z3071,Z7269,Z3071,Z3071⟩,Z4945⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5273 u106 106) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1103 85),(R (R Z5779 u106 106) u117 117),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2254,Z6652,Z2254,Z2254⟩,⟨Z3618,(R Z7742 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z365 71),(R Z5393 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6008,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2576,Z6860,Z2576,Z2576⟩,Z3873⟩,⟨⟨(R Z647 u69 69),(R (R Z5486 u27 27) u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1723,Z6198,Z1723,Z1723⟩,⟨Z2858,(R Z7133 u28 28),Z2858,Z2858⟩,Z4462⟩,⟨⟨(R u1 Z814 1),Z5657,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6410 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7304,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,(R (R Z4964 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5832 u117 117),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2295,(R Z6710 u116 116),Z2295,Z2295⟩,⟨Z3712,Z7793,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z428 65),Z5415,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z6058,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R Z2634 u59 59),(R Z6891 u28 28),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z4074⟩,⟨⟨Z689,Z5516,Z689,Z689⟩,⟨(R Z1762 u106 106),Z6252,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2935 57),Z7191,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4566 u106 106)⟩,⟨⟨Z897,Z5691,Z897,Z897⟩,⟨(R u7 Z1995 7),Z6502,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z7452 u28 28),Z3353,Z3353⟩,Z5000⟩⟩,⟨⟨⟨Z288,Z5345,Z288,Z288⟩,⟨(R Z1207 u20 20),(R Z5864 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2402 43),Z6757,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3776,Z7829,Z3776,Z3776⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z5436 u27 27) u91 91),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6112,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2669,(R Z6961 u28 28),Z2669,Z2669⟩,Z4286⟩,⟨⟨(R u71 Z736 71),Z5590,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,(R Z6310 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2959 121),Z7241,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4698⟩,⟨⟨(R u84 Z947 84),(R Z5715 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6554 u28 28),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3458,Z7551,Z3458,Z3458⟩,(R Z5043 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28977 ok28977)
