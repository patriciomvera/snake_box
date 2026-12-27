import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080990361923141643) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 1117019159479009382) (lf 12148056197) (lf 12148056197)) (node (lf 13893214409) (lf 6493920523659648335884) (lf 13893214409) (lf 13893214409)) (lf 3195163)) (node (node (lf 352267) (lf 8043645201829859950636) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1130511268676403222) (lf 7449485359) (lf 7449485359)) (node (lf 1558295504352788506) (lf 6272613642368306118676) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125)) (node (node (lf 3422773267) (lf 105560230330422) (lf 3422773267) (lf 3422773267)) (node (lf 1414162721943142426) (lf 1130514568956166192) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143297191) (lf 7305793441184017317910) (lf 131407143297191) (lf 131407143297191)) (lf 85770967105564)) (node (node (lf 87971467575444) (lf 1117019159478976570) (lf 87971467575444) (lf 87971467575444)) (node (lf 57730333745221) (lf 7305604282303086018568) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 8781415882289246978086) (lf 811091) (lf 811091)) (lf 105562444922938))) (node (node (node (lf 1204359) (lf 981870486713974812) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 1130491476527284232) (lf 12416508069) (lf 12416508069)) (node (lf 1080987069697327248) (lf 8191029985643268849676) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3162411)) (node (node (lf 95118293049477) (lf 1008905279020384308) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 1130522264061280282) (lf 62125695672337) (lf 62125695672337)) (node (lf 123160269373646) (lf 101165002719252) (lf 123160269373646) (lf 123160269373646)) (lf 3514795)) (node (node (lf 12147990677) (lf 119853881704502) (lf 12147990677) (lf 12147990677)) (node (lf 1597507) (lf 1130534361507938372) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 7305631313796454940698) (lf 66528037642313) (lf 66528037642313)) (lf 981879286095626284)) (node (node (lf 10805829783) (lf 8486529200181396406336) (lf 10805829783) (lf 10805829783)) (node (lf 50033081294923) (lf 7305649318299359805448) (lf 50033081294923) (lf 50033081294923)) (node (lf 958565) (lf 8781623047872106397734) (lf 958565) (lf 958565)) (lf 900825487919087680))) (node (node (node (lf 2483134469) (lf 8855301932278463594524) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 1130491476795719692) (lf 58827831877675) (lf 58827831877675)) (node (lf 14497120404) (lf 828753600296828940) (lf 14497120404) (lf 14497120404)) (lf 3424565)) (node (node (lf 1695889) (lf 8855301945472603127860) (lf 1695889) (lf 1695889)) (node (lf 16174686353) (lf 1130534359092019232) (lf 16174686353) (lf 16174686353)) (node (lf 1859683) (lf 7305631311597431685142) (lf 1859683) (lf 1859683)) (lf 3375473)) (node (node (lf 5972959253) (lf 136347495776310) (lf 5972959253) (lf 5972959253)) (node (lf 11953832472922519257092) (lf 5534653800828964536328) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676909) (lf 7231862355198526914592) (lf 15906676909) (lf 15906676909)) (lf 1026919677798285323)) (node (node (lf 864779649745649808) (lf 1035937872572366920) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1679437) (lf 7453277314084833198088) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 999907981276201030) (lf 2056429) (lf 2056429)) (lf 1117002667811340360))) (node (node (node (lf 73735) (lf 9150395803058917769260) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 1130494775867523092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510288969) (lf 6051207677487115059220) (lf 6510288969) (lf 6510288969)) (lf 3522881)) (node (node (lf 3288473609) (lf 105557411708982) (lf 3288473609) (lf 3288473609)) (node (lf 101167217918116) (lf 1130522264866586662) (lf 101167217918116) (lf 101167217918116)) (node (lf 125909316706469) (lf 6494019608349008805910) (lf 125909316706469) (lf 125909316706469)) (lf 3375485)) (node (node (lf 711654513434574986) (lf 1117002666804314170) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 8191020976244990836744) (lf 1630279) (lf 1630279)) (node (lf 131957436235982) (lf 7453376406470775062560) (lf 131957436235982) (lf 131957436235982)) (lf 112159514787894)) (node (node (lf 12013854883) (lf 1035947768177016922) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 891787499989942280) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 7969903275824812474438) (lf 3211529) (lf 3211529)) (lf 1026943869403299936)))) (node (node (node (node (lf 286731) (lf 136348770959466) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 137998776573974) (lf 125906229502117) (lf 125906229502117)) (node (lf 16175079631) (lf 7453151215494289850380) (lf 16175079631) (lf 16175079631)) (lf 3490077)) (node (node (lf 1400971) (lf 9150449846254446313516) (lf 1400971) (lf 1400971)) (node (lf 385063) (lf 1130525562327777302) (lf 385063) (lf 385063)) (node (lf 1126021967331868826) (lf 7453205263087864905748) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3424599)) (node (node (lf 12013707411) (lf 981894675969933366) (lf 12013707411) (lf 12013707411)) (node (lf 3959873583) (lf 108864000139334) (lf 3959873583) (lf 3959873583)) (node (lf 1108012517094375590) (lf 8191246163922941165590) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900805696441352220)) (node (node (lf 1302559) (lf 8265042170506912530496) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 6493974564656153624584) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 909828290939273254) (lf 2056439) (lf 2056439)) (lf 123154631229498))) (node (node (node (lf 1335435) (lf 1116978477548355612) (lf 1335435) (lf 1335435)) (node (lf 12416508041) (lf 1130500272620437512) (lf 12416508041) (lf 12416508041)) (node (lf 745555) (lf 6272586616372495335436) (lf 745555) (lf 745555)) (lf 3309867)) (node (node (lf 7526974222789667537028) (lf 1080962874132054068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491191824) (lf 1130534358689366042) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123160269275294) (lf 909808495569223700) (lf 123160269275294) (lf 123160269275294)) (lf 3539301)) (node (node (lf 450583) (lf 1035951066443415606) (lf 450583) (lf 450583)) (node (lf 13356277955) (lf 138001997692998) (lf 13356277955) (lf 13356277955)) (node (lf 13282196226605860028488) (lf 6272640667264605274138) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 94567328989228)) (node (node (lf 14966579351) (lf 8855473088855513284672) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 828753600028393480) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 7969786166841337839658) (lf 2039929) (lf 2039929)) (lf 1035933476740448320))) (node (node (node (lf 4630814725) (lf 8412697168098940895260) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 1130500272888872972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973270551) (lf 8191120057635816423436) (lf 5973270551) (lf 5973270551)) (lf 3359031)) (node (node (lf 1302663) (lf 8412697181293080428596) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 138001058660388) (lf 3959873587) (lf 3959873587)) (node (lf 15504023779) (lf 720658410730946582) (lf 15504023779) (lf 15504023779)) (lf 3539313)) (node (node (lf 1261056275651919880) (lf 981890277923356730) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125907840311491) (lf 6272523563778688778248) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 8781415878990712094752) (lf 62129856929895) (lf 62129856929895)) (lf 98965375500340)) (node (node (lf 1008911880453062800) (lf 1117002666804592712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1495237412451287052) (lf 909828288926007304) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3187075) (lf 999910180299456586) (lf 3187075) (lf 3187075)) (lf 112157300195339))) (node (node (node (lf 1122439) (lf 981879282806997036) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1130512368053829652) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950553) (lf 7969669061156398088212) (lf 16711950553) (lf 16711950553)) (lf 3162439)) (node (node (lf 11879456909) (lf 123151745237046) (lf 11879456909) (lf 11879456909)) (node (lf 3691405351) (lf 1130500274902138922) (lf 3691405351) (lf 3691405351)) (node (lf 125909249589412) (lf 8191120063133374562326) (lf 125909249589412) (lf 125909249589412)) (lf 3473789)) (node (node (lf 981871590588432522) (lf 1008926169741606970) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 927851487757353094) (lf 6272568599774962565128) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080995317645164718) (lf 7969903254934091546656) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 125353386082358)) (node (node (lf 1351717) (lf 9150666044325327929434) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 909801898499457032) (lf 7449731143) (lf 7449731143)) (node (lf 3178765) (lf 972886378143219782) (lf 3178765) (lf 3178765)) (lf 1117015862219309152)))) (node (node (node (node (lf 548899) (lf 810733698457960476) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 138000521404464) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15101173905) (lf 8781316788803793485836) (lf 15101173905) (lf 15101173905)) (lf 3178789)) (node (node (lf 42333143965709) (lf 8855473077860397006892) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702695) (lf 1130493676758532122) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 6493992585651732906004) (lf 1826911) (lf 1826911)) (lf 3440987)) (node (node (lf 14161207443) (lf 109958276907062) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 138003608961118) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 972859989864153110) (lf 66527500755045) (lf 66527500755045)) (lf 1116978477548142599)) (node (node (lf 6375612447) (lf 8486484164185122619456) (lf 6375612447) (lf 6375612447)) (node (lf 13490512009) (lf 7453205256490795139080) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 1071957877524906022) (lf 2056419) (lf 2056419)) (lf 7114014727))) (node (node (node (lf 1597603) (lf 981870486714007580) (lf 1597603) (lf 1597603)) (node (lf 12416589961) (lf 1130514566271811592) (lf 12416589961) (lf 12416589961)) (node (lf 14698569875) (lf 6272613637970259607564) (lf 14698569875) (lf 14698569875)) (lf 3178801)) (node (node (lf 385041) (lf 1008905279020417076) (lf 385041) (lf 385041)) (node (lf 12953460911) (lf 1130500274231050272) (lf 12953460911) (lf 12953460911)) (node (lf 1585320401457315872) (lf 6272586621870053474326) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342697)) (node (node (lf 10604437638) (lf 1035953265466703926) (lf 10604437638) (lf 10604437638)) (node (lf 13624729795) (lf 138002266128458) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 6494019610548032061466) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98965375074356)) (node (node (lf 6509830173) (lf 9150503904843137646664) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 7969741112153366380552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905775325369) (lf 8781541985277836836906) (lf 136905775325369) (lf 136905775325369)) (lf 1116998269764829248))) (node (node (node (lf 13221568645) (lf 8412724189696705167388) (lf 13221568645) (lf 13221568645)) (node (lf 94569476931722) (lf 1130514566540247052) (lf 94569476931722) (lf 94569476931722)) (node (lf 1540279456575832086) (lf 972878683977744396) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3359035)) (node (node (lf 1695903) (lf 1008905279691817012) (lf 1695903) (lf 1695903)) (node (lf 98968060313746) (lf 137999715991588) (lf 98968060313746) (lf 98968060313746)) (node (lf 15504007331) (lf 7231862349700968775702) (lf 15504007331) (lf 15504007331)) (lf 3375481)) (node (node (lf 50031738740763) (lf 105560230330426) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369576645) (lf 7969624018563054534664) (lf 15369576645) (lf 15369576645)) (node (lf 7584211047) (lf 909828290536620064) (lf 7584211047) (lf 7584211047)) (lf 1116991671687872523)) (node (node (lf 2886000675) (lf 1117004865827848268) (lf 2886000675) (lf 2886000675)) (node (lf 13758980237) (lf 1071957875511640072) (lf 13758980237) (lf 13758980237)) (node (lf 3293443) (lf 1071975470918910040) (lf 3293443) (lf 3293443)) (lf 1117004867103031372))) (node (node (node (lf 1122313) (lf 94565113970732) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 1130488178931875862) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1794139) (lf 6272586620770541846548) (lf 1794139) (lf 1794139)) (lf 3162443)) (node (node (lf 1187977) (lf 131948912001078) (lf 1187977) (lf 1187977)) (node (lf 12953526453) (lf 1130514568553513002) (lf 12953526453) (lf 12953526453)) (node (lf 57731273482311) (lf 8191147084731138834454) (lf 57731273482311) (lf 57731273482311)) (lf 3383707)) (node (node (lf 15944730714125) (lf 1080983764853276730) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 7305586267904576503816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723713640) (lf 999887085186564128) (lf 202317723713640) (lf 202317723713640)) (lf 9060565046)) (node (node (lf 12148056227) (lf 1080987063388291168) (lf 12148056227) (lf 12148056227)) (node (lf 1827023) (lf 999873891047030792) (lf 1827023) (lf 1827023)) (node (lf 3162383) (lf 1071965570348154950) (lf 3162383) (lf 3162383)) (lf 125351439925259)))) (node (node (node (node (lf 1204357) (lf 85765799723036) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1130480481410842632) (lf 15503515811) (lf 15503515811)) (node (lf 16174882961) (lf 6272568601973985820684) (lf 16174882961) (lf 16174882961)) (lf 3211559)) (node (node (lf 81000834017446539126980612) (lf 98959939256372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 138001058578458) (lf 16040452263) (lf 16040452263)) (node (lf 778331) (lf 882806691967041556) (lf 778331) (lf 778331)) (lf 3375457)) (node (node (lf 3557007381) (lf 1117004865827602486) (lf 3557007381) (lf 3557007381)) (node (lf 12953518256) (lf 1130514570298343492) (lf 12953518256) (lf 12953518256)) (node (lf 66527500755017) (lf 6051252716781923729434) (lf 66527500755017) (lf 66527500755017)) (lf 94567328563244)) (node (node (lf 253975) (lf 8486511185782886891584) (lf 253975) (lf 253975)) (node (lf 119310502109321) (lf 8781370829800298774536) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859763) (lf 8781541983078813581350) (lf 1859763) (lf 1859763)) (lf 131950724382778))) (node (node (node (lf 1409359877) (lf 7379562406379015110684) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275464) (lf 1130534357481406472) (lf 101166882275464) (lf 101166882275464)) (node (lf 14564237461) (lf 7969714092754625363980) (lf 14564237461) (lf 14564237461)) (lf 3309873)) (node (node (lf 1187979) (lf 8043645206227906461748) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 1130514567882424352) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025179297) (lf 6272613643467817746454) (lf 123710025179297) (lf 123710025179297)) (lf 3457387)) (node (node (lf 2214780937) (lf 126450951569462) (lf 2214780937) (lf 2214780937)) (node (lf 15235375299) (lf 138003608305758) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 1071957876719599642) (lf 16175177957) (lf 16175177957)) (lf 918833285130780683)) (node (node (lf 123708011454623) (lf 8486529204579442917448) (lf 123708011454623) (lf 123708011454623)) (node (lf 927853687049044106) (lf 7305676339897124077576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905708208312) (lf 999906881764573252) (lf 136905708208312) (lf 136905708208312)) (lf 1026930675263766600))) (node (node (node (lf 11074183301) (lf 9150611967044938924060) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1130485979774369812) (lf 26941055131661) (lf 26941055131661)) (node (lf 794713) (lf 8191264172823892541452) (lf 794713) (lf 794713)) (lf 3277119)) (node (node (lf 1140957193) (lf 8855473082258443518004) (lf 1140957193) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 138001058676774) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 13134604255219359170628) (lf 7305658333195195957270) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3506553)) (node (node (lf 85232590957989897410068490) (lf 1026930672914726970) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13758931077) (lf 5903624711100845686792) (lf 13758931077) (lf 13758931077)) (node (lf 7449960527) (lf 1071957877122252832) (lf 7449960527) (lf 7449960527)) (lf 105557411676171)) (node (node (lf 11476967587) (lf 1008926170412744794) (lf 11476967587) (lf 11476967587)) (node (lf 15906480269) (lf 882780300735184904) (lf 15906480269) (lf 15906480269)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795)) (lf 1035947767908483083))) (node (node (node (lf 900799099506311300) (lf 900814488306401324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1130496975025029142) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 7453178241490100633620) (lf 50033349713947) (lf 50033349713947)) (lf 3342667)) (node (node (lf 1204243) (lf 981890277923356726) (lf 1204243) (lf 1204243)) (node (lf 136352328261812) (lf 1130534359763107882) (lf 136352328261812) (lf 136352328261812)) (node (lf 57731273252903) (lf 972878684648833046) (lf 57731273252903) (lf 57731273252903)) (lf 3506559)) (node (node (lf 88521223397517) (lf 125351439925306) (lf 88521223397517) (lf 88521223397517)) (node (lf 40136939708425) (lf 675614717875765256) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194289) (lf 7969786163542802956324) (lf 16175194289) (lf 16175194289)) (lf 136348502523958)) (node (node (lf 125906229436579) (lf 9150621013826612281444) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714443) (lf 5903624713299868942348) (lf 16040714443) (lf 16040714443)) (node (lf 3293455) (lf 1071975465952804952) (lf 3293455) (lf 3293455)) (lf 1117018061242564708))))) (node (node (node (node (node (lf 155653) (lf 1117019160485757030) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 9150666050922397696102) (lf 15369412773) (lf 15369412773)) (node (lf 15101190349) (lf 828743704692031500) (lf 15101190349) (lf 15101190349)) (lf 3244315)) (node (node (lf 614411) (lf 8265006130714777223212) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1130512368188047382) (lf 3154468903) (lf 3154468903)) (node (lf 12765570287405265141786) (lf 828750302298767380) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3539277)) (node (node (lf 5570256915) (lf 1080969471201902646) (lf 5570256915) (lf 5570256915)) (node (lf 4362559543) (lf 1130525564072607792) (lf 4362559543) (lf 4362559543)) (node (lf 1108016365720846534) (lf 8191237156723686408214) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85771235541020)) (node (node (lf 87971467575436) (lf 131948912394298) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166948361) (lf 8191047997842755108872) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 828759099599880230) (lf 811059) (lf 811059)) (lf 119855827861562))) (node (node (node (lf 1335431) (lf 1008892084880850972) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 1130493675550572552) (lf 11208532105) (lf 11208532105)) (node (lf 1080987069697294480) (lf 5903651734897633214476) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3195179)) (node (node (lf 112711552835717) (lf 1026919677798301748) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446929) (lf 999883787524096026) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008928926708908190) (lf 7969885233938512265236) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391845)) (node (node (lf 12147925125) (lf 1080983764853276726) (lf 12147925125) (lf 12147925125)) (node (lf 4765294659) (lf 1130514570432561222) (lf 4765294659) (lf 4765294659)) (node (lf 13282196226605860044900) (lf 7453205266386399789082) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1008900883859898412)) (node (node (lf 14966595743) (lf 1026926275271098432) (lf 14966595743) (lf 14966595743)) (node (lf 58829174317131) (lf 8191093033839028895752) (lf 58829174317131) (lf 58829174317131)) (node (lf 958517) (lf 999890383721447462) (lf 958517) (lf 958517)) (lf 981890281211904064))) (node (node (node (lf 4630618117) (lf 8043681221830785957916) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 1130493675819008012) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973368903) (lf 6494019602851450667020) (lf 5973368903) (lf 5973368903)) (lf 3473717)) (node (node (lf 1302667) (lf 9150449850652492824628) (lf 1302667) (lf 1302667)) (node (lf 8855301943827497320592) (lf 1130494776941264932) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6913040483) (lf 7453205264187376533526) (lf 6913040483) (lf 6913040483)) (lf 3408241)) (node (node (lf 5972860937) (lf 1117024657037197366) (lf 5972860937) (lf 5972860937)) (node (lf 13490495683) (lf 5682227753418909384712) (lf 13490495683) (lf 13490495683)) (node (lf 15906480301) (lf 738678306798600224) (lf 15906480301) (lf 15906480301)) (lf 1026919680415924276)) (node (node (lf 1008894837821505680) (lf 8855473093253559795784) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 42336231399437) (lf 7969786148149640167432) (lf 42336231399437) (lf 42336231399437)) (node (lf 2048236) (lf 108864000032838) (lf 2048236) (lf 2048236)) (lf 1026932874287022156))) (node (node (node (lf 188423) (lf 94561892745260) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1130496974890811412) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967257) (lf 6272568606372032331796) (lf 8120967257) (lf 8120967257)) (lf 3547567)) (node (node (lf 3288604689) (lf 109955995090998) (lf 3288604689) (lf 3288604689)) (node (lf 101167217918100) (lf 1130525563401519142) (lf 101167217918100) (lf 101167217918100)) (node (lf 130307497435301) (lf 828755799991205910) (lf 130307497435301) (lf 130307497435301)) (lf 3391869)) (node (node (lf 8043492070650799079562) (lf 981896874993221690) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6912811079) (lf 666607518621007880) (lf 6912811079) (lf 6912811079)) (node (lf 131957436235950) (lf 7969885240535582031904) (lf 131957436235950) (lf 131957436235950)) (lf 119856096297014)) (node (node (lf 15235080355) (lf 8855473103149164445786) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 8781541966586139164680) (lf 6375989323) (lf 6375989323)) (node (lf 3227913) (lf 909835983359918150) (lf 3227913) (lf 3227913)) (lf 1035951066443415563)))) (node (node (node (node (lf 548875) (lf 1117024658043895920) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 137999447662624) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101173961) (lf 7969660049559096819724) (lf 15101173961) (lf 15101173961)) (lf 3522845)) (node (node (lf 1663115) (lf 9150503889449974857772) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 137998776467478) (lf 7449468967) (lf 7449468967)) (node (lf 1126021967331803290) (lf 7969714097152671875092) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3490135)) (node (node (lf 14161191059) (lf 1008916274136809526) (lf 14161191059) (lf 14161191059)) (node (lf 3959873567) (lf 138001998348358) (lf 3959873567) (lf 3959873567)) (node (lf 1108016365720617126) (lf 891795196571336726) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 981870490002604060)) (node (node (lf 2214846491) (lf 900825485704495168) (lf 2214846491) (lf 2214846491)) (node (lf 119310502125765) (lf 828750301493461000) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 972878685722574886) (lf 2023651) (lf 2023651)) (lf 125353654517818))) (node (node (node (lf 1597579) (lf 864776894657544220) (lf 1597579) (lf 1597579)) (node (lf 12416589989) (lf 138001058430984) (lf 12416589989) (lf 12416589989)) (node (lf 1794259) (lf 6493947545257412608012) (lf 1794259) (lf 1794259)) (lf 3440941)) (node (node (lf 7527046280383705464964) (lf 1116991671687888948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333678096) (lf 1130493677161185312) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610177917086) (lf 972858890352525332) (lf 122610177917086) (lf 122610177917086)) (lf 3178857)) (node (node (lf 86871553228934) (lf 123152416636982) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624713411) (lf 1130534361642156102) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 828753601236353050) (lf 61030076801099) (lf 61030076801099)) (lf 1116987274648551468)) (node (node (lf 999887088878043286) (lf 1080969471202246720) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 58829979607107) (lf 7231871349203642138632) (lf 58829979607107) (lf 58829979607107)) (node (lf 1693419988130267224) (lf 891813892698193962) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 105560230330375))) (node (node (node (lf 9463472261) (lf 8486484144393913319452) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 138001058463756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376022039) (lf 7305703363693911605260) (lf 6376022039) (lf 6376022039)) (lf 3408183)) (node (node (lf 1433735) (lf 8486484157588052852788) (lf 1433735) (lf 1433735)) (node (lf 3959840803) (lf 1130512369127571492) (lf 3959840803) (lf 3959840803)) (node (lf 15369789635) (lf 8781370837496880168982) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 1269787) (lf 1008911876090232890) (lf 1269787) (lf 1269787)) (node (lf 15369543875) (lf 6493884492663606050824) (lf 15369543875) (lf 15369543875)) (node (lf 7584211051) (lf 7969786161343779700768) (lf 7584211051) (lf 7584211051)) (lf 1080962874132037643)) (node (node (lf 1335331) (lf 9150666034429723279432) (lf 1335331) (lf 1335331)) (node (lf 182524098150412) (lf 972878683709308936) (lf 182524098150412) (lf 182524098150412)) (node (lf 3195139) (lf 1071967774337515594) (lf 3195139) (lf 3195139)) (lf 112159515033676))) (node (node (node (lf 1237127) (lf 1008900880973873196) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 1130514567077117972) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885001) (lf 675621314945531924) (lf 16711885001) (lf 16711885001)) (lf 3211591)) (node (node (lf 1187981) (lf 125351036928054) (lf 1187981) (lf 1187981)) (node (lf 3691405335) (lf 138001058709546) (lf 3691405335) (lf 3691405335)) (node (lf 1062975421309026468) (lf 8781415873493153955862) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506557)) (node (node (lf 1286173) (lf 1026940568519524410) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 6493929528659879837704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 8191327234213792120864) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726518)) (node (node (lf 55528894341157) (lf 8486529217773582450784) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 8191327221019652587528) (lf 7449862223) (lf 7449862223)) (node (lf 3195149) (lf 8781623065464292442182) (lf 3195149) (lf 3195149)) (lf 1035953267681312868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527082315773431414812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 138002266234954) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16174915729) (lf 5682272791614206427148) (lf 16174915729) (lf 16174915729)) (lf 3195173)) (node (node (lf 42334217805837) (lf 9150620983040286703660) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 1130494776270176282) (lf 16040468655) (lf 16040468655)) (node (lf 6510338139) (lf 6272640663966070390804) (lf 6510338139) (lf 6510338139)) (lf 3473755)) (node (node (lf 12013756563) (lf 1080973869248479286) (lf 12013756563) (lf 12013756563)) (node (lf 4362477601) (lf 16845832296) (lf 4362477601) (lf 4362477601)) (node (lf 57731273498697) (lf 8781623039076013375510) (lf 57731273498697) (lf 57731273498697)) (lf 1116978478555529244)) (node (node (lf 2080595991) (lf 981890278997311552) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125705) (lf 7969714090555602108424) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056403) (lf 7453376409769309945894) (lf 2056403) (lf 2056403)) (lf 9060565050))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880883740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166882275492) (lf 1130522262853320712) (lf 101166882275492) (lf 101166882275492)) (node (lf 14564352197) (lf 828750301761896460) (lf 14564352197) (lf 14564352197)) (lf 3211569)) (node (node (lf 647199) (lf 98963160514612) (lf 647199) (lf 647199)) (node (lf 16174686383) (lf 138001058627616) (lf 16174686383) (lf 16174686383)) (node (lf 193520556818464) (lf 828747003898052630) (lf 193520556818464) (lf 193520556818464)) (lf 3359083)) (node (node (lf 2214780949) (lf 125351439925302) (lf 2214780949) (lf 2214780949)) (node (lf 14161600707) (lf 1130534361910591562) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 828755800259641370) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 98965375107124)) (node (node (lf 6510092321) (lf 8486484168583169130568) (lf 6510092321) (lf 6510092321)) (node (lf 113813212455107) (lf 747672311913824264) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712122584) (lf 972878686393663536) (lf 16712122584) (lf 16712122584)) (lf 1116998270033264704))) (node (node (node (lf 10000375941) (lf 1008892085552283676) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 1130525561656688652) (lf 95668988559498) (lf 95668988559498)) (node (lf 1540282755513368598) (lf 999900281742016524) (lf 1540282755513368598) (lf 1540282755513368598)) (lf 3440955)) (node (node (lf 1695919) (lf 8486529193584326639668) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 1130534359360454692) (lf 1482805) (lf 1482805)) (node (lf 1035953273856082082) (lf 8191093041535610290198) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408249)) (node (node (lf 85231410240267290920763402) (lf 1080969471201902650) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13490495621) (lf 8190984947447971807240) (lf 13490495621) (lf 13490495621)) (node (lf 7584211023) (lf 972878685319921696) (lf 7584211023) (lf 7584211023)) (lf 1116991672963498036)) (node (node (lf 3422904355) (lf 9150666036628746534988) (lf 3422904355) (lf 3422904355)) (node (lf 130305886871749) (lf 7305793433487435923464) (lf 130305886871749) (lf 130305886871749)) (node (lf 3318163) (lf 1071978769453793374) (lf 3318163) (lf 3318163)) (lf 1008926172627337306))) (node (node (node (lf 1140924421) (lf 1080958476085542956) (lf 1140924421) (lf 1140924421)) (node (lf 1062946280693907596) (lf 1130491477466808342) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232909905995) (lf 6493947549655459119124) (lf 52232909905995) (lf 52232909905995)) (lf 3195211)) (node (node (lf 11879587985) (lf 136347495383094) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184565) (lf 1130522265135022122) (lf 136902151184565) (lf 136902151184565)) (node (lf 57731273482279) (lf 882806692101259286) (lf 57731273482279) (lf 57731273482279)) (lf 3408255)) (node (node (lf 18143888187405) (lf 1117012562409111610) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 7453160220494521352200) (lf 1646665) (lf 1646665)) (node (lf 1657386792662138928) (lf 7305676355290286866468) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 9329000502)) (node (node (lf 15369281699) (lf 1117015860944126048) (lf 15369281699) (lf 15369281699)) (node (lf 1958095) (lf 1071931485487693832) (lf 1958095) (lf 1958095)) (node (lf 3211535) (lf 972888577166475338) (lf 3211535) (lf 3211535)) (lf 1080989262411497483)))) (node (node (node (node (lf 1335429) (lf 864776894657511452) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 1130484879457419272) (lf 15503581351) (lf 15503581351)) (node (lf 1080987069697327304) (lf 6493929530858903093260) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3227943)) (node (node (lf 81000834017453136196747268) (lf 864790088797044788) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071953480082866342) (lf 1130511268944838682) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6376087631) (lf 891813891221798932) (lf 6376087631) (lf 6376087631)) (lf 3408225)) (node (node (lf 10537312403) (lf 1008926169741606966) (lf 10537312403) (lf 10537312403)) (node (lf 12953518240) (lf 1130522266879852612) (lf 12953518240) (lf 12953518240)) (node (lf 66528037642341) (lf 6272613645666841002010) (lf 66528037642341) (lf 66528037642341)) (lf 94561892663303)) (node (node (lf 6375596055) (lf 1008911876761583680) (lf 6375596055) (lf 6375596055)) (node (lf 14564270217) (lf 6272631650169745866760) (lf 14564270217) (lf 14564270217)) (node (lf 1728691) (lf 909818391173873702) (lf 1728691) (lf 1728691)) (lf 136348502523962))) (node (node (node (lf 2483101701) (lf 8043645193033766928412) (lf 2483101701) (lf 2483101701)) (node (lf 101166882259080) (lf 1130484879725854732) (lf 101166882259080) (lf 101166882259080)) (node (lf 14497235140) (lf 8191075021639542636556) (lf 14497235140) (lf 14497235140)) (lf 3326257)) (node (node (lf 1187975) (lf 8412580087702768582708) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 1130522264463933472) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101321377) (lf 6493974572352735019030) (lf 15101321377) (lf 15101321377)) (lf 3506539)) (node (node (lf 5972959255) (lf 1080990361923141686) (lf 5972959255) (lf 5972959255)) (node (lf 8338874188302428700867) (lf 1130534363252768862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 7969885237237047148570) (lf 16175177933) (lf 16175177933)) (lf 981883680853491723)) (node (node (lf 106113677893777) (lf 1026930673317609544) (lf 106113677893777) (lf 106113677893777)) (node (lf 981897982156300426) (lf 8191120055436793167880) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16711876792) (lf 1071964475802632260) (lf 16711876792) (lf 16711876792)) (lf 1035937874518523976))) (node (node (node (lf 13221666949) (lf 9150620974244193681436) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1130488178797658132) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901705) (lf 1071933684510949388) (lf 8120901705) (lf 8120901705)) (lf 3309887)) (node (node (lf 2214731789) (lf 9150620987438333214772) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461588500) (lf 1130511269750145062) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 13134604255219359170596) (lf 7969741119849947774998) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3539321)) (node (node (lf 87421711769747) (lf 1035937872303685690) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840311429) (lf 828743704423596040) (lf 125907840311429) (lf 125907840311429)) (node (lf 110620845065368920025317422) (lf 7305793446681575456800) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105562444922934)) (node (node (lf 12013838499) (lf 8855446081551400173658) (lf 12013838499) (lf 12013838499)) (node (lf 130305886822541) (lf 7453376393276635529224) (lf 130305886822541) (lf 130305886822541)) (node (lf 3547567) (lf 891820485338775620) (lf 3547567) (lf 3547567)) (lf 1035947770391609434))) (node (node (node (lf 1138699) (lf 981879282807029804) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1130500273559961622) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275530) (lf 7969687075554907602964) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375437)) (node (node (lf 1543675923) (lf 1008911876090232886) (lf 1543675923) (lf 1543675923)) (node (lf 3959840811) (lf 138001058758704) (lf 3959840811) (lf 3959840811)) (node (lf 61029808365607) (lf 999900282413105174) (lf 61029808365607) (lf 61029808365607)) (lf 136348770959367)) (node (node (lf 86322065875085) (lf 1117018059967332410) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745223) (lf 8781325793804024987656) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177905) (lf 7969885242734605287460) (lf 16175177905) (lf 16175177905)) (lf 136348770959414)) (node (node (lf 12148121765) (lf 1080989262411546724) (lf 12148121765) (lf 12148121765)) (node (lf 14966972615) (lf 6051198665889813790732) (lf 14966972615) (lf 14966972615)) (node (lf 3326223) (lf 1071978764487688286) (lf 3326223) (lf 3326223)) (lf 126450951569419))))) (node (node (node (node (node (lf 286725) (lf 1117019159478976523) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1117024657037197418) (lf 15369281669) (lf 15369281669)) (node (lf 16174932173) (lf 7231790286609372577804) (lf 16174932173) (lf 16174932173)) (lf 3277083)) (node (node (lf 1155211) (lf 8412580083304722071596) (lf 1155211) (lf 1155211)) (node (lf 385067) (lf 1130514567211335702) (lf 385067) (lf 385067)) (node (lf 122610245001371) (lf 7231844334202947633172) (lf 122610245001371) (lf 122610245001371)) (lf 3359063)) (node (node (lf 10134659219) (lf 1116998268757737526) (lf 10134659219) (lf 10134659219)) (node (lf 532539) (lf 138000521297968) (lf 532539) (lf 532539)) (node (lf 1108016365720846502) (lf 882787997316579350) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85771235573788)) (node (node (lf 86321998758028) (lf 136347495776314) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259970569) (lf 693629116385280008) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 882806693175001126) (lf 679987) (lf 679987)) (lf 119856096297018))) (node (node (node (lf 1597575) (lf 1035913683047727132) (lf 1597575) (lf 1597575)) (node (lf 12416589991) (lf 1130494775062216712) (lf 12416589991) (lf 12416589991)) (node (lf 1080987069563076752) (lf 6051225687487578062860) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3244331)) (node (node (lf 112711552966797) (lf 1035926877187260468) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 1130525562596212762) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123160269373598) (lf 8191246162823429537812) (lf 123160269373598) (lf 123160269373598)) (lf 3424613)) (node (node (lf 810733704834072708) (lf 1117012562409111606) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5033730115) (lf 1130522267014070342) (lf 5033730115) (lf 5033730115)) (node (lf 13282160193960349040712) (lf 6272631660065350516762) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1035922479140667403)) (node (node (lf 10671579287) (lf 8855464081656258527296) (lf 10671579287) (lf 10671579287)) (node (lf 50032947060803) (lf 738665112659066888) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130791) (lf 8781650069469870669862) (lf 16712130791) (lf 16712130791)) (lf 1026926277217255488))) (node (node (node (lf 2483200005) (lf 9150503880653881835548) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 1130494775330652172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376071239) (lf 7305676342096147333132) (lf 6376071239) (lf 6376071239)) (lf 3506485)) (node (node (lf 1433739) (lf 9150485879449511854132) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 1130496975964553252) (lf 3691421747) (lf 3691421747)) (node (lf 7181475939) (lf 7969714098252183502870) (lf 7181475939) (lf 7181475939)) (lf 3457393)) (node (node (lf 5972959241) (lf 900825483422728250) (lf 5972959241) (lf 5972959241)) (node (lf 125907571876035) (lf 5903588682303826657288) (lf 125907571876035) (lf 125907571876035)) (node (lf 1080994217999302828) (lf 828753601639006240) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035926877187244043)) (node (node (lf 1008911880453079196) (lf 9150620998433449492552) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 182524098199620) (lf 882806691161735176) (lf 182524098199620) (lf 182524098199620)) (node (lf 909407) (lf 1071965575314260038) (lf 909407) (lf 909407)) (lf 1026932871938015243))) (node (node (node (lf 319495) (lf 864785690750533676) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1130500273425743892) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120901705) (lf 828744804740546580) (lf 8120901705) (lf 8120901705)) (lf 3178821)) (node (node (lf 9731940489) (lf 112155286782006) (lf 9731940489) (lf 9731940489)) (node (lf 99517749035156) (lf 137999850209318) (lf 99517749035156) (lf 99517749035156)) (node (lf 129757741859012) (lf 7453250300183650320406) (lf 129757741859012) (lf 129757741859012)) (lf 3416479)) (node (node (lf 981871590655615114) (lf 112157300195386) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 98531217785703672605851654) (lf 5682272789415183171592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317645164718) (lf 8191246169420499304480) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 123154362794038)) (node (node (lf 12013887651) (lf 1080983764853407834) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 7969903241739952013320) (lf 7449731147) (lf 7449731147)) (node (lf 3293449) (lf 8781560015069509140550) (lf 3293449) (lf 3293449)) (lf 1080987065200279648)))) (node (node (node (node (lf 286739) (lf 7379472334386467536924) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 137999850315814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16174915785) (lf 8191020978444014092300) (lf 16174915785) (lf 16174915785)) (lf 3178785)) (node (node (lf 1155085) (lf 9150566939844758159404) (lf 1155085) (lf 1155085)) (node (lf 909359) (lf 1130534358420930582) (lf 909359) (lf 909359)) (node (lf 1126020317460381850) (lf 720657311219318804) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359067)) (node (node (lf 10403111059) (lf 1026930672914726966) (lf 10403111059) (lf 10403111059)) (node (lf 483383) (lf 138002266783818) (lf 483383) (lf 483383)) (node (lf 9076870067985174806694) (lf 8781541974282720559126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913683047514123)) (node (node (lf 2214846487) (lf 8265123235300205346880) (lf 2214846487) (lf 2214846487)) (node (lf 110514274869385) (lf 7231844327605877866504) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635)) (lf 126452897726522))) (node (node (node (lf 1335443) (lf 900805692213379100) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 1130511267736879112) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 828747003226963980) (lf 1728707) (lf 1728707)) (lf 3457325)) (node (node (lf 7527046286980976582794) (lf 864790088797077556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 1130494776672829472) (lf 11879702701) (lf 11879702701)) (node (lf 1843297) (lf 999880488116797460) (lf 1843297) (lf 1843297)) (lf 3228009)) (node (node (lf 86871553228934) (lf 1080987063388209206) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161584323) (lf 1130522267282505802) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 7305658335394219212826) (lf 61030076604459) (lf 61030076604459)) (lf 1116987274916986924)) (node (node (lf 1318945) (lf 1116998268758081600) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 7305658325498614562824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 206716307144808) (lf 972878685991010346) (lf 206716307144808) (lf 206716307144808)) (lf 1080969471201902599))) (node (node (node (lf 10000343173) (lf 8855419025868775440412) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 1130511268005314572) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375923735) (lf 7969786150348663422988) (lf 6375923735) (lf 6375923735)) (lf 3506487)) (node (node (lf 1695879) (lf 8855419039062914973748) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 1130514568150859812) (lf 12148170915) (lf 12148170915)) (node (lf 15369789603) (lf 6272631657866327261206) (lf 15369789603) (lf 15369789603)) (lf 3539315)) (node (node (lf 50029725442067) (lf 1026926274868150330) (lf 50029725442067) (lf 50029725442067)) (node (lf 13758963909) (lf 7305541231908302716936) (lf 13758963909) (lf 13758963909)) (node (lf 62129856929871) (lf 882806692772347936) (lf 62129856929871) (lf 62129856929871)) (lf 1080962875944468532)) (node (node (lf 2617548835) (lf 9150566957436944203852) (lf 2617548835) (lf 2617548835)) (node (lf 13758980293) (lf 999900281473581064) (lf 13758980293) (lf 13758980293)) (node (lf 3227907) (lf 999917876880851032) (lf 3227907) (lf 3227907)) (lf 1080976068271767563))) (node (node (node (lf 1368199) (lf 1026915279751790636) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 1130525562193559572) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930377) (lf 5903651739295679725588) (lf 136904298930377) (lf 136904298930377)) (lf 3227975)) (node (node (lf 10805715081) (lf 126450682773558) (lf 10805715081) (lf 10805715081)) (node (lf 3691307031) (lf 1130511270018580522) (lf 3691307031) (lf 3691307031)) (node (lf 129757741613220) (lf 7305703369191469744150) (lf 129757741613220) (lf 129757741613220)) (lf 3539325)) (node (node (lf 18143888236565) (lf 1035947767908483130) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035937878814244998) (lf 828744803935240200) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 972865487422292000) (lf 1974385) (lf 1974385)) (lf 126450682740747)) (node (node (lf 10773348923200854310916) (lf 9150612004428334268512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695947) (lf 972852293282758664) (lf 1695947) (lf 1695947)) (node (lf 3244301) (lf 999907975907491910) (lf 3244301) (lf 3244301)) (lf 1035953265466703883)))) (node (node (node (node (lf 1106053) (lf 8043591149838238384156) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 138003608412254) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16175079625) (lf 5903633720499123699724) (lf 16175079625) (lf 16175079625)) (lf 3227941)) (node (node (lf 80999653353768227677749252) (lf 1116987273641803820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1130496975293464602) (lf 11745452199) (lf 11745452199)) (node (lf 6510338139) (lf 828753600833699860) (lf 6510338139) (lf 6510338139)) (lf 3490139)) (node (node (lf 7748434236364146507923) (lf 1117002666804314166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926222913568) (lf 138004682702958) (lf 175926222913568) (lf 175926222913568)) (node (lf 66528037642343) (lf 999881587628425238) (lf 66528037642343) (lf 66528037642343)) (lf 1116978478823964700)) (node (node (lf 253979) (lf 8855419045659984740416) (lf 253979) (lf 253979)) (node (lf 14564270277) (lf 8191075019440519381000) (lf 14564270277) (lf 14564270277)) (node (lf 2056371) (lf 7969885243834116915238) (lf 2056371) (lf 2056371)) (lf 7114014731))) (node (node (node (lf 1089541) (lf 85769020981276) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 1130525561388253192) (lf 96768164659336) (lf 96768164659336)) (node (lf 14564352149) (lf 7305631306099873546252) (lf 14564352149) (lf 14564352149)) (lf 3244337)) (node (node (lf 647215) (lf 1116991671687921716) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 1130511269347491872) (lf 12953460909) (lf 12953460909)) (node (lf 193520556769312) (lf 8191048005539336503318) (lf 193520556769312) (lf 193520556769312)) (lf 3391851)) (node (node (lf 1543675913) (lf 1080989262411497526) (lf 1543675913) (lf 1543675913)) (node (lf 15235342531) (lf 1130525566756962392) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 882806692369694746) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 900818890580885556)) (node (node (lf 87046201075363972919820304) (lf 9150566955237920948296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410282221763) (lf 8781397851398063046664) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712122552) (lf 8191246178216592326704) (lf 16712122552) (lf 16712122552)) (lf 981894679258415176))) (node (node (node (lf 11074117765) (lf 8855446047466539712540) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 137998105378828) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 101164465848332) (lf 1777753) (lf 1777753)) (lf 3211583)) (node (node (lf 7600842271574581133446) (lf 8855464075059188760628) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703204) (lf 1130496976098770982) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1876069) (lf 738672809240461334) (lf 1876069) (lf 1876069)) (lf 3424633)) (node (node (lf 85232590831888008332066826) (lf 1116998268757737530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 5534689829625983565832) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 999900283084193824) (lf 7449960551) (lf 7449960551)) (lf 9060171830)) (node (node (lf 6644129827) (lf 8412724223781565628506) (lf 6644129827) (lf 6644129827)) (node (lf 15906480325) (lf 7969876220142187741192) (lf 15906480325) (lf 15906480325)) (node (lf 3416479) (lf 130854232637544) (lf 3416479) (lf 3416479)) (lf 1026940570868416602))) (node (node (node (lf 9740205138888510980100) (lf 1116987273641377836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 1130493676490096662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909905947) (lf 828747003763834900) (lf 52232909905947) (lf 52232909905947)) (lf 3260747)) (node (node (lf 1319057) (lf 900825483422728246) (lf 1319057) (lf 1319057)) (node (lf 16711622837) (lf 1130525563669954602) (lf 16711622837) (lf 16711622837)) (node (lf 61029942616135) (lf 891813891356016662) (lf 61029942616135) (lf 61029942616135)) (lf 3441023)) (node (node (lf 1279038238836817932) (lf 123152416636986) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964805) (lf 7969669054559328321544) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 7969759141945038684196) (lf 202317723713584) (lf 202317723713584)) (lf 131950455947318)) (node (node (lf 99517413499043) (lf 9150666047623862812768) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893198023) (lf 5534689831825006821388) (lf 13893198023) (lf 13893198023)) (node (lf 3244303) (lf 1071967769371410506) (lf 3244303) (lf 3244303)) (lf 1080989264223535204)))) (node (node (node (node (lf 1597573) (lf 900805692213346332) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 1130485978969063432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008919579920498832) (lf 828744804203675660) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3309863)) (node (node (lf 95117487743109) (lf 900818886352879668) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 1130512368456482842) (lf 1450033) (lf 1450033)) (node (lf 778319) (lf 972878684514615316) (lf 778319) (lf 778319)) (lf 3440993)) (node (node (lf 12147925139) (lf 1026940568519524406) (lf 12147925139) (lf 12147925139)) (node (lf 12953452704) (lf 1130525565414785092) (lf 12953452704) (lf 12953452704)) (node (lf 62129454227529) (lf 6493974574551758274586) (lf 62129454227529) (lf 62129454227529)) (lf 94567328596012)) (node (node (lf 778271) (lf 8855446067257749012544) (lf 778271) (lf 778271)) (node (lf 972888033719779464) (lf 6493992579054663139336) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1126035161941164210) (lf 8781559997477323096102) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 136348770959418))) (node (node (node (lf 4630585349) (lf 8412580074508629049372) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1130485979237498892) (lf 1400875) (lf 1400875)) (node (lf 14497235092) (lf 7305649320498383061004) (lf 14497235092) (lf 14497235092)) (lf 3375413)) (node (node (lf 1302673) (lf 8486367063997741006900) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 1130525562998865952) (lf 12953460881) (lf 12953460881)) (node (lf 15101272225) (lf 828750302432985110) (lf 15101272225) (lf 15101272225)) (lf 3285391)) (node (node (lf 5972877321) (lf 1117019159478976566) (lf 5972877321) (lf 5972877321)) (node (lf 1613893) (lf 138004682096744) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 891797395594592282) (lf 16175177901) (lf 16175177901)) (lf 981883684142137396)) (node (node (lf 123708011454621) (lf 8855464086054305038408) (lf 123708011454621) (lf 123708011454621)) (node (lf 981896882577490058) (lf 8781415865796572561416) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056411) (lf 909835988728627270) (lf 2056411) (lf 2056411)) (lf 1035937872303685643))) (node (node (node (lf 13221798021) (lf 1116978477548781596) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1130491477332590612) (lf 26941055082509) (lf 26941055082509)) (node (lf 729161) (lf 5682272796012252938260) (lf 729161) (lf 729161)) (lf 3350935)) (node (node (lf 3288473613) (lf 1116991671688314932) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1130512369261789222) (lf 99517816152213) (lf 99517816152213)) (node (lf 13134604253569890156580) (lf 747680008495218710) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3187075)) (node (node (lf 120407194837147) (lf 109958276907066) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369543813) (lf 7305577260705321746440) (lf 15369543813) (lf 15369543813)) (node (lf 132507192058063) (lf 8191237162221244547104) (lf 132507192058063) (lf 132507192058063)) (lf 109960223064118)) (node (node (lf 15235063971) (lf 9150593986731289870426) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 7969885227341442498568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3383707) (lf 972885278631592004) (lf 3383707) (lf 3383707)) (lf 119856096428122))) (node (node (node (lf 106507) (lf 94565114003500) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 101165137043478) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275482) (lf 693635713455046676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440973)) (node (node (lf 1812111379) (lf 1026926274868150326) (lf 1812111379) (lf 1812111379)) (node (lf 3959840795) (lf 1130511270421233712) (lf 3959840795) (lf 3959840795)) (node (lf 56631493189671) (lf 101165136936982) (lf 56631493189671) (lf 56631493189671)) (lf 774704907143184412)) (node (node (lf 88521223348365) (lf 126450951569466) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964745) (lf 5903651732698609958920) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507124990128) (lf 7305676356389798494246) (lf 132507124990128) (lf 132507124990128)) (lf 105557411708935)) (node (node (lf 11611185285) (lf 1117018059967381604) (lf 11611185285) (lf 11611185285)) (node (lf 16040714439) (lf 6124985642184786214924) (lf 16040714439) (lf 16040714439)) (lf 3408153) (lf 126453166194790))))) (node (node (node (node (node (lf 548869) (lf 131950724382826) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 137997837049864) (lf 99517413499013) (lf 99517413499013)) (node (lf 16174932169) (lf 7305577262904345001996) (lf 16174932169) (lf 16174932169)) (lf 3293467)) (node (node (lf 1269899) (lf 864785693569187884) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1130522263792844822) (lf 7449468971) (lf 7449468971)) (node (lf 1126021967331868874) (lf 7305631310497920057364) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408215)) (node (node (lf 10403094675) (lf 918844280247222326) (lf 10403094675) (lf 10403094675)) (node (lf 532535) (lf 1130534360165761072) (lf 532535) (lf 532535)) (node (lf 1071983720075411622) (lf 7969885235038023893014) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864776899690758172)) (node (node (lf 87971467526284) (lf 1117024657037197370) (lf 87971467526284) (lf 87971467526284)) (node (lf 57730333745161) (lf 6272613635771236352008) (lf 57730333745161) (lf 57730333745161)) (node (lf 1666395640378834994) (lf 891813892429758502) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 123154362794042))) (node (node (node (lf 1204363) (lf 85769020948508) (lf 1204363) (lf 1204363)) (node (lf 11879637129) (lf 1130496974085505032) (lf 11879637129) (lf 11879637129)) (node (lf 1728595) (lf 6125012663782550487052) (lf 1728595) (lf 1728595)) (lf 3260715)) (node (node (lf 6346382602072256233604) (lf 98963160481844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 137999044902938) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008928926708908190) (lf 891794097059708948) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457381)) (node (node (lf 1237015) (lf 1026943867054456886) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 1130525565549002822) (lf 5033746499) (lf 5033746499)) (node (lf 13282196226605860044872) (lf 6493992588950267789338) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 94565113888779)) (node (node (lf 14966579355) (lf 1035933474525855808) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 6272640657369000624136) (lf 58829979623499) (lf 58829979623499)) (node (lf 16645021926) (lf 7305703380186586021930) (lf 16645021926) (lf 16645021926)) (lf 1035933476472012864))) (node (node (node (lf 4630683653) (lf 8265123215508996046876) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1130496974353940492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376071191) (lf 7969759128750899150860) (lf 6376071191) (lf 6376071191)) (lf 3522869)) (node (node (lf 1695883) (lf 9150503893848021368884) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 1130500274499485732) (lf 3959857203) (lf 3959857203)) (node (lf 7181492323) (lf 8191075027137100775446) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 1261056276323024916) (lf 918839882200645690) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 13758931139) (lf 6051162634893771505672) (lf 13758931139) (lf 13758931139)) (node (lf 1957999) (lf 7969741125347505913888) (lf 1957999) (lf 1957999)) (lf 98963160465419)) (node (node (lf 1008911880453079184) (lf 1080973869248757832) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 182524098199564) (lf 891813890416492552) (lf 182524098199564) (lf 182524098199564)) (node (lf 25636487262) (lf 972888582535184458) (lf 25636487262) (lf 25636487262)) (lf 1035940071326973963))) (node (node (node (lf 581639) (lf 900814488306368556) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 138001058529300) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272265) (lf 7453160227091591118868) (lf 15101272265) (lf 15101272265)) (lf 3195205)) (node (node (lf 10805715085) (lf 119852807700534) (lf 10805715085) (lf 10805715085)) (node (lf 101167217803412) (lf 1130534359494672422) (lf 101167217803412) (lf 101167217803412)) (node (lf 129757741858980) (lf 7969759134248457289750) (lf 129757741858980) (lf 129757741858980)) (lf 3441021)) (node (node (lf 981870491076804746) (lf 1117004865827602490) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 127007083520195) (lf 5903633718300100444168) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436039342) (lf 891800694129475616) (lf 131957436039342) (lf 131957436039342)) (lf 123154631229494)) (node (node (lf 15235113123) (lf 1117012562409242714) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 8191264170624869285896) (lf 6375989319) (lf 6375989319)) (node (lf 3326217) (lf 8191327255104513048646) (lf 3326217) (lf 3326217)) (lf 1117015861950873696)))) (node (node (node (node (lf 548883) (lf 9150359765465805717532) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 138000118751274) (lf 1368103) (lf 1368103)) (node (lf 16175079629) (lf 666609717644263436) (lf 16175079629) (lf 16175079629)) (lf 3277089)) (node (node (lf 24740957921293) (lf 9150593961442522431532) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702699) (lf 1130491477735243802) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956382669815962) (lf 6272631656766815633428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391835)) (node (node (lf 12013723795) (lf 1035937872303685686) (lf 12013723795) (lf 12013723795)) (node (lf 11732417493144888000542) (lf 122058139672670) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 62129454243941) (lf 8191327228716233981974) (lf 62129454243941) (lf 62129454243941)) (lf 85771235967004)) (node (node (lf 270367) (lf 8412697187890150195264) (lf 270367) (lf 270367)) (node (lf 14564270279) (lf 7305631303900850290696) (lf 14564270279) (lf 14564270279)) (node (lf 2023603) (lf 101166210678822) (lf 2023603) (lf 2023603)) (lf 126453166161978))) (node (node (node (lf 1597587) (lf 918820090991296540) (lf 1597587) (lf 1597587)) (node (lf 12416491657) (lf 1130512367248523272) (lf 12416491657) (lf 12416491657)) (node (lf 1728659) (lf 7305604284502109274124) (lf 1728659) (lf 1728659)) (lf 3522861)) (node (node (lf 7527046286980775231620) (lf 981883680853540916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 1130496975696117792) (lf 132503030849709) (lf 132503030849709)) (node (lf 193520556818520) (lf 5903651740395191353366) (lf 193520556818520) (lf 193520556818520)) (lf 3309929)) (node (node (lf 10134634630) (lf 1117015860944044086) (lf 10134634630) (lf 10134634630)) (node (lf 15235326147) (lf 1130525565817438282) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 8191102050933888303130) (lf 58830516477995) (lf 58830516477995)) (lf 98965106638900)) (node (node (lf 4362346525) (lf 9150666030031676768320) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 7453232278088559411208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 206716307144792) (lf 1071957877793341482) (lf 206716307144792) (lf 206716307144792)) (lf 1080969472745799744))) (node (node (node (lf 11074084997) (lf 9150566931048665137180) (lf 11074084997) (lf 11074084997)) (node (lf 95669055742090) (lf 1130512367516958732) (lf 95669055742090) (lf 95669055742090)) (node (lf 1540282755513466902) (lf 891813890684928012) (lf 1540282755513466902) (lf 1540282755513466902)) (lf 3522871)) (node (node (lf 1433759) (lf 9150566944242804670516) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 1130525563267301412) (lf 12148170899) (lf 12148170899)) (node (lf 15504007363) (lf 6493992586751244533782) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 50031738724379) (lf 1035933474257109050) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 7453115184498247565320) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856929839) (lf 891813892027105312) (lf 62129856929839) (lf 62129856929839)) (lf 1116991672695062580)) (node (node (lf 2885984291) (lf 9150611993433217990732) (lf 2885984291) (lf 2885984291)) (node (lf 15906480331) (lf 101164197412872) (lf 15906480331) (lf 15906480331)) (node (lf 3252619) (lf 118759604682840) (lf 3252619) (lf 3252619)) (lf 1117004866834595916))) (node (node (node (lf 1630343) (lf 1035922479140749356) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 1130534358286712852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136354476007624) (lf 6051225691885624573972) (lf 136354476007624) (lf 136354476007624)) (lf 3293511)) (node (node (lf 11879456905) (lf 7114014774) (lf 11879456905) (lf 11879456905)) (node (lf 1396146124410372118) (lf 1130512369530224682) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1892455) (lf 7969786155846221561878) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 18143888236557) (lf 119853881704506) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035941177416278150) (lf 7231799291609604079624) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856913457) (lf 8781623044573571514400) (lf 62129856913457) (lf 62129856913457)) (lf 126453166161974)) (node (node (lf 11611185315) (lf 8855473106447699329120) (lf 11611185315) (lf 11611185315)) (node (lf 1695943) (lf 8781623031379431981064) (lf 1695943) (lf 1695943)) (node (lf 3293453) (lf 8781650087062056714310) (lf 3293453) (lf 3293453)) (lf 125353386131556)))) (node (node (node (node (lf 1138821) (lf 9150395794262824747036) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 138004682154094) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101141137) (lf 6051207673089068548108) (lf 15101141137) (lf 15101141137)) (lf 3162407)) (node (node (lf 81000833945388945089052676) (lf 9150666019036560490540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1130500273828397082) (lf 16040452267) (lf 16040452267)) (node (lf 794719) (lf 6494019607249497178132) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 1220629) (lf 981896874993221686) (lf 1220629) (lf 1220629)) (node (lf 106115288670369) (lf 1130512371275055172) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243913) (lf 1071939182069088278) (lf 62129454243913) (lf 62129454243913)) (lf 810742500255236140)) (node (node (lf 6375596059) (lf 8412724209487914467392) (lf 6375596059) (lf 6375596059)) (node (lf 13490495625) (lf 720650714149552136) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 8191246172719034187814) (lf 1859795) (lf 1859795)) (lf 9329000506))) (node (node (node (lf 872488965) (lf 1116978477548388380) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 137997836943368) (lf 101166211170440) (lf 101166211170440)) (node (lf 14161584277) (lf 7453205258689818394636) (lf 14161584277) (lf 14161584277)) (lf 3260721)) (node (node (lf 81605370723245044590002182) (lf 7379562419573154644020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 1130512368859136032) (lf 16174686381) (lf 16174686381)) (node (lf 15101321433) (lf 6125039690877872898070) (lf 15101321433) (lf 15101321433)) (lf 3441003)) (node (node (lf 5972877333) (lf 1117018059967332406) (lf 5972877333) (lf 5972877333)) (node (lf 14161633475) (lf 1130534362850115672) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 891813891624452122) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 900818886352863243)) (node (node (lf 106113677910173) (lf 9150593976835685220424) (lf 106113677910173) (lf 106113677910173)) (node (lf 8043708269824413548682) (lf 6494019600652427411464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905708208312) (lf 909834889216999492) (lf 136905708208312) (lf 136905708208312)) (lf 1008916276754251848))) (node (node (node (lf 13221601413) (lf 9150593952646429409308) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1130534357749841932) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120967257) (lf 7969885229540465754124) (lf 8120967257) (lf 8120967257)) (lf 3244351)) (node (node (lf 1187857) (lf 9150611980239078457396) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703188) (lf 1130500274633703462) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 57731139018789) (lf 828753600967917590) (lf 57731139018789) (lf 57731139018789)) (lf 3449251)) (node (node (lf 85232590957989897477251082) (lf 1008916274136809530) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369609413) (lf 5682263782215928414216) (lf 15369609413) (lf 15369609413)) (node (lf 61030076833871) (lf 101165808025632) (lf 61030076833871) (lf 61030076833871)) (lf 9328607286)) (node (node (lf 11208532131) (lf 8486511200076538052698) (lf 11208532131) (lf 11208532131)) (node (lf 13758931085) (lf 8191237149027105013768) (lf 13758931085) (lf 13758931085)) (node (lf 3482023) (lf 7453376426261984362564) (lf 3482023) (lf 3482023)) (lf 1035947770123173978))) (node (node (node (lf 13490069641) (lf 864785690750566444) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693858444) (lf 1130494776001740822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232909840411) (lf 7305604288900155785236) (lf 52232909840411) (lf 52232909840411)) (lf 3293515)) (node (node (lf 1450129) (lf 918839882200645686) (lf 1450129) (lf 1450129)) (node (lf 16711688377) (lf 138000118644778) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616103) (lf 909828289865531414) (lf 61029942616103) (lf 61029942616103)) (lf 3473791)) (node (node (lf 88521223397525) (lf 1117015860944044090) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259987013) (lf 8191029983444245594120) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194349) (lf 7305703376888051138596) (lf 16175194349) (lf 16175194349)) (lf 131950724382774)) (node (node (lf 125905692565667) (lf 8855473108646722584676) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 5682263784414951669772) (lf 14966972619) (lf 14966972619)) (node (lf 3260687) (lf 999917871512141912) (lf 3260687) (lf 3260687)) (lf 1117018060974129252)))) (node (node (node (node (lf 1138823) (lf 918820090991263772) (lf 1138823) (lf 1138823)) (node (lf 11879637157) (lf 1130488177992351752) (lf 11879637157) (lf 11879637157)) (node (lf 1080977173958426768) (lf 7969669056758351577100) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3326247)) (node (node (lf 112710479126669) (lf 981883680853508148) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446957) (lf 1130514567479771162) (lf 62126769446957) (lf 62126769446957)) (node (lf 123710025195727) (lf 999900282278887444) (lf 123710025195727) (lf 123710025195727)) (lf 3490145)) (node (node (lf 10537312389) (lf 1035947767908483126) (lf 10537312389) (lf 10537312389)) (node (lf 106115221553312) (lf 138001863475268) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500738633) (lf 828750302701420570) (lf 66527500738633) (lf 66527500738633)) (lf 900814492534374444)) (node (node (lf 10805829787) (lf 9150593972437638709312) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 7231862342004387381256) (lf 1663051) (lf 1663051)) (node (lf 991349) (lf 972868785957175334) (lf 991349) (lf 991349)) (lf 900825487650652224))) (node (node (node (lf 1409392645) (lf 864776897476165660) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 1130488178260787212) (lf 32438747504683) (lf 32438747504683)) (node (lf 14094467220) (lf 7969732107153134878732) (lf 14094467220) (lf 14094467220)) (lf 3391797)) (node (node (lf 1433745) (lf 864790091615698996) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 137999447556128) (lf 16174817457) (lf 16174817457)) (node (lf 123709958062240) (lf 7231844335302459260950) (lf 123709958062240) (lf 123709958062240)) (lf 3342703)) (node (node (lf 2214764553) (lf 131948912394294) (lf 2214764553) (lf 2214764553)) (node (lf 55530505183301) (lf 5460866824533992112136) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 972862188887408666) (lf 15906676941) (lf 15906676941)) (lf 1008905279020367883)) (node (node (lf 123708011454609) (lf 9150611991234194735176) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982089117834) (lf 7305703361494888349704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3113076) (lf 972886383511928902) (lf 3113076) (lf 3113076)) (lf 1080973871060746312))) (node (node (node (lf 1105927) (lf 9150666010240467468316) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 1130493676355878932) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 991321) (lf 5903633724897170210836) (lf 991321) (lf 991321)) (lf 3408193)) (node (node (lf 2214731785) (lf 9150666023434607001652) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 1130514568285077542) (lf 101716973625493) (lf 101716973625493)) (node (lf 13134604255219358924836) (lf 8781397859094644441110) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3219847)) (node (node (lf 120407060603027) (lf 1080973869248479290) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412634141899923931268) (lf 7969660047360073564168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192058031) (lf 882793494874718240) (lf 132507192058031) (lf 132507192058031)) (lf 109960491499574)) (node (node (lf 11476983971) (lf 9150612001129799385178) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 8191246156226359771144) (lf 1695823) (lf 1695823)) (node (lf 3178761) (lf 999906876395864132) (lf 3178761) (lf 3178761)) (lf 1117012563684425818))) (node (node (node (lf 221195) (lf 1116987273641410604) (lf 221195) (lf 221195)) (node (lf 401455) (lf 138001058545686) (lf 401455) (lf 401455)) (node (lf 1558297154224209946) (lf 6125039689778361270292) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457357)) (node (node (lf 1812127763) (lf 1035933474257109046) (lf 1812127763) (lf 1812127763)) (node (lf 3959775259) (lf 1130512369932877872) (lf 3959775259) (lf 3959775259)) (node (lf 61029808136231) (lf 1071957876451164182) (lf 61029808136231) (lf 61029808136231)) (lf 810733704162213916)) (node (node (lf 720662262378037388) (lf 1080990361923141690) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259986953) (lf 828747002958528520) (lf 57729259986953) (lf 57729259986953)) (node (lf 958547) (lf 8191120071929467584550) (lf 958547) (lf 958547)) (lf 105557411708939)) (node (node (lf 15369347237) (lf 9150666049822886068324) (lf 15369347237) (lf 15369347237)) (node (lf 16040845519) (lf 6272559594774731063308) (lf 16040845519) (lf 16040845519)) (lf 3490073) (lf 1080990363466727526))))))
set_option maxRecDepth 524288 in
private def p28594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d3c110822b143e2a4c5538a9700c2038473c82590c3a28fc34b808500aa179407580ab07ae2a6c7adc385007a01d27acca91153216442e084e7120224cc0f58f4a9ea70c347a94ad183d6146c5684f57847a0c5c74e8ac51492096c5634f53810e0bec2de83051ea607a47ab822b12023d2c17b831d0b4625040cf82d502ca191c0de866312561b6c7094f57810e16f42c489010636067c2da8165128206f42cf892b08c616be2d785be9ea7021c2de85950b263d4c17088a7124224042d1831b035a067c0b48165020e06f449584950b7e1b8c372869b0962115421e4f538b2a3d4c72089009ea716442e088a712020bdc4a08f531eab07ac27389329ea7168c16a8f518c8e198c36d8e009c1714447054f4f846208bc54b8257152139de0d28e769e9b021c2de810702f6059a7a5c2f1114d3aae0738eaa9e932a542968a9e9c3b387450f488d893222327a3c5910b123d16284856a9e870fcc06a4f418272289a793c3e707c63c9a79fc0e51dcd39b605e80c31cd93cf679e8f3f147605b451f4f3f82e605bc52d4f3d94ba2a3c0b88a409e1b038c5204ef39de6142252fca5f026629d2562cac51e1a291a79dc5bd1c863ce609c8a829e6f16f45788e4315dd3cd62de83bb1e320f0401b80969e67074427f82169e631b3c30d4f1394f23c4c5314f2f81c2037450c4ac584ba09645624f2d8d9e178a795c5bd1462390c5174f298a5a2b7a793cadf1c862b72792c5bd089a12ac5714f238de21942790c0f51e3f12f40e34f1d825224e278dc44d15e93c662de808b1c860eec1e88a4e9e2f038c0708a209e2b269c2a88eb69e2704d45134f118816071a787c6231d7a0a9a786c25714853c2e0268e349e1324fc2a889389e0f2b7c27f8b229e0b1b7c2f54e739ce60a9a781cadd09ea2b92780c4ff09ee2ca277fc5bd15262a7c27f8e43153938362c385bf1c1a1b2a77ece3109b53bee0758ef980aa029a77bc08100ca074476a82470c323bd636f86229de7012c778c39100f13ace759861a9ddf019476a4eed87f63b120c5c18b02de3bae05b80971dd317c436e85e89dcf021402580a69dcb152c4be4ee380d601e4770c04b009a0612741c3ed1d05174e1f283e91645172630b861d0b92174c2ef866f1d61173e2e78edf8bea02da76ec0b70be217d42e485cf0bbe19b4758ceb100e93b6e367866c9db301940338adc9daf072c1294ed583a2084a769c06b02613a0e04285bd1d053b460be81c09d9f09044bf4ecd9d3a2ac2765c5bd07ca0fa4764cb011c862bfa763c0d5004e04b273bc0871ced3b162de84aa9d87390c5934ec18b7a0fac70d8af49d7f2a747218a9e8c7318e405b4ebd8dbe18ca75dc08b1d730fb406a4eb7935615544d44eb58b8215f2759c6cf0be918e62fc82a90ba618e2758c00706c93abe2968a849d5b01fc0408a949d533aa45644eab810a05f47364ea984ae2baa753c08502d605b4053805314bd3a9635e86049d47077c1294ea187120d7a024c1cf01020f5c1e88b211666012419280129d3f38f41524e899d12185a73dc5bd1cea39ac73d4e9d82f23a4274dc6dd0c2d3a6636f86009d2f09dc74ac1d904a53a4e1fb84aa8cd31b743344e918b7a3a3e04381649cdf39bc0b7808514ad3a3609c8a8c9d1704140954e898dba177a743c3c107593a1623b8b331c8611345954e8387a20eea740c5d30c3939fe26285310bbb177435946b58de61b9435a4e7d8c3a02dc2e985f89cef16f473b4e7b9c362cea73cc1d1042139de08681689ceb0a94739c0b71ce318c436e85f09cdf05ac0b6816f14de295c736c053014d39ae2de83e707c61b165958e431665175e2eb86c49cd3080c7204e678b7a399604381689cab0fec255464f869a10ea2edc5db0c9d078e72a865083c307840f1859c9cc739742574d0d9a1a336427b8d0a9cc30bdc2da4e5f88d616ca708c1b1096117562ea86e31c213966369863f8dca18fa259c5bf0966396437146ef8dde17762ee86e18dc216fa72ec5ff0d35396e0ed80328c931bc432446e78dce16fa72cc6e50d35395e3778e558de218f2320c2d703bb16fc0ee86408bff175437185be8bb317642ff468d8de21a32342c6f10d09394e36b86409ca300b401784d29c9f06ec04f81829c9b1164725c129089d39262c885c29c8f0a541264e458b161b0623485b2884b171c2b886ef0de21b0220dc41b01821092721c08b07ea0cc41df4e4185e20b8271fc105024938f630b8e3b8dba18c271cc0c101a2070a71bc06f06d138d603480ed00f138ce06380cd006538c62df86a503bb1b5c37341db83b607742ce4e2f80de0fd41b44e2d85be0492715c06901ea0e6c03c4e298346128a2dcc5a50b71389e07681a1038538960768069073201e20e4c4711c3638720e2c1c9017a0712711c46d0b75388625d8e1f87e2108a70eca3108ee28d21dbc08b06560eda252c3ef00de0e24194836a8943129406884a09c37068c25d83f1094d386603483ef07220daa70bc06901e20e5c03c43b7879a0fb41db4e1587de0e441b445af8dc6175436985ae9c27118c2d74e118b3e16fa707c3a708f616fc3468e0d8de21b82705c59f0b5a136c704c6d30d471b943514e078a86170a702c6d11c071bc43774e018b3e117c2d74dff885a10bc019454f8b3e16ba2a6c54d0a9e02da6fec493085211ea2d5c59f0b55) (q (ReplayFast.packedGroup 6 0x67c2de813915723e1e721844d156d3ac6784877f029605940cf8eb10a5a04e45574f7d95a6088458a4eb18efe067c06880cf1d6215ac226850102722ada758c13915811dfe3ac814b02ca067c0d38e770312018453b8a7315123c2406f8f7914f2020414280b70be217d436e86cf0bbe19b47588a850a5a1dfc5464eb181a2033c06480c300c216f472183bf150600c4190832b043a2a04277879586f20d923bfc0d1019e01842b5850109de2a0c545837f1d611d660cf81a71cee062406780610efe1e545398a8901be0a247bc87591efa02dc2fa86cf0c363cd606780c31cf2084476b8a788eb339dc3ca8289033e29cc06f877f00c20c7453d83130eb224823cac19f00e23e1c3ca80df1e2e2ac23cac77f033e069c73b818901a2030c03085bd05121e5409c8a5d157a3d340838a4102ce01f40b58f8d0c3a1a5c79a4f8d819e030c73c82111dae2aba7c3c19f034e3e1c7c5c13915793e261f58e6a9f0f12647c34eb39d6608527c3c77f033e034406785bd1f0a171447c8139057e159c5604f858b7a3e0e18288e69eff2ae47218ab68eff0bb40cf8e7700c229cc06f82891efe0c747bb831312420c343bf49219cee067c5398313034e2a247bc8189019e02dc2f886dd0c620aac2b689209eff39dc0d38a891ef20a240cf8a7301be052c0b2818901a2033c06180610b7a3df405b85f10dba17a47bf8a3d006e1e5452c810702ce05ac04b8095078209541dd82cb150a29e42968f818e522a327bfce77033e29cc7a6813f14b13df6040807d14f23dee1328a3c9ef316f41f183e7150a390c5414f7785da29ea7bac5f9048a18a634b86289ee33dc4554426383b2098a7b9c06b035204b27b8c2ff15f13dbe1df8b009edb07641394265810a09941274ee99dd202da7b5c5f3016d3da617f8ae89e13022455d42638112098c1284795826a3c223b8c7950ee13d9e186893a9ecb0bfc0a94f6381be03645588aab1c7629027b0cf2d0bd93d7e17f824488fb10a4249847c9ebb020412245ad8b3e16b27abc28f04a53cd62fc85ef016e0f8c1f38f3515713c2609f8a729d471a5c2f74e3b810a03a41348ef89577077c14a8252950f18a400989798d2e1742490ce7701a2069c2b386e59512171454646e38b7e1b4c37286e290e30064025818702cd1e563ca8a73028a28723cac13d027628823b8ca87157604e451947298af2159a347c6e50d1d1b5636b86d485ab17e405b423f858e0b5a0b2c23f05aa1dc439485bd0b2216242e085e510e222cc18c831d05ee067c0b481651d3a00b40de827304ee094c11081ff01a60a5c28284a70afa1e542de830d12422504495893312723c2424a85111bf51e562de896f130a25d44bc897d092a144459c47718ee2179618885e50f291dc611f887105aa2a5c13f85c111660c643b88a951d5a3d741388a93045e074450f824701c218863108e3b05491dc616a88b3063a1dc414b8aa90b7a171470d8aa4910f21f418288868ee30b5411f8ea315262b443b88f5706393a8e3948ea31ebb1704438827104422a62438c87110f91dc611f82d50e522b441888319063a0bdc3b847298b82022404282730e513d5e2de81a1034606e45388aa505da248424a892a8ee30b5454b827f047e16f47ab87711306185c36e8631054a035c06a83f31c363d6655485c515493d5e18682d5152e09fc11f85c110fa1e4c477898505da29c4095802d04a62a541388ef703fe2a9c288897895a317947a7498380ca39e41088ed7152922ce2f2895085ab08fc16a85e5056a21c618688708bcb0c34182890085ab21f415a8f4e847f0b5411f85950b2217042f28a9904562a44273897903d622cc7208f4e8bcb17944778983060e25424c1c7930f2e16f44b7831b05620af40cf816501aa06f44ba849507e22c422f2c5910b8208ac27388ef12f20c1c4a882f705e20afc4c288b315a2260a16ac23f0bca0b547a7825505962ba473b8a7b1eb20c74477819f1eae0bb41108ad685ab3d6412a82cb0f2e16f43ca895105ee0bc418e88ef130a22cc0cf859f058a059474e81bd158a25d40f48e131cb20b527acc3191e9f25443cac30711dd179654c8a97047e1e5c12a85bd1e9e02fc06780d30bca2a4412b825d152a28fc128829700362aa405580a70b8a2a94253840f13060a7c4a88791837a0c722f2c23f152e3d3c3cb8255044208bc50f80e10bca2a4c0698a9704fe1e543c88a95053607447aac24b0c4a188c36786df0c3618cc73c8ed5060e13bc7a9c2ab0ada15827a7c27f047e1e543cb879104aa093c54a82571e9e2a4450f822101c22a4c55381d10496189431186cf0dbe186c3198e791daa0c1c27784f705562aa42b685629e970b1c328c5a305a90b2e04382ca8bcb0764128423f861a08fa165c251049e00b40678e66847f08fc7ac86510de218f412a82cb060a3d2c2f2808712020c64158824f15d5179612a8a950bca02240e582509e9716442e089011e96168c16a81e91ea90b2e11f82cb1ea53d6611f830105960b247a9c2c70bca0c147a98f4b12013d4e04385bd0b2a2404453831b05c6067c08381688bcb09542de8a9501120944127801b006207640ef80bf01a609e41478297077e2a445498a9715522a7c12e80650422020c1f28a3f0c3a02ac34b83c10cee0ebc19283d7153508fe12a823f1ea60c341828f591532) (ReplayFast.packedGroup 6 0x3cee2b68e7b04260f8c30b86dd0af218c47c88b009ce302dc1898e710555195e14480d1019e0da42b380c3050a09fc56a8ad7056e093a1b4c3690c230a341448ae686d3195c03981a10a9a1d640c480cf018601841b48ae715522b0459d8e6b00fe02dc2f886dd0bbe184479d8af904a6093c0e581d904aa2b4c01d8e7b00ea07b42898b3c9e771d64554807f0312018473580b70be61b7c311860101a202f406185bd05fe074412282551cde054c0ab800308ee2ccc1dd83c103163a0c52b43698cae15343ac85bd0b8a2b8c552836915ea0bfc79d83e507d23b0e7618b2e9e770da457a81d10eb22a9403f818901a2030c03085bd016e17cc2fa86df0d9e188c336824b0a5a2cbc72183bf164e0c8419584ff0f2b1e5458e43698eb22a9403f818901a2033c06480c300c216f41298031039607641df8acf165e00ec1f28e7b016e13bc27f85f1164e1b741b44f3588ee2c021b4c5df06d13be6282836e85d30ba470645578b7a155a73ec52d12dd195e03981a10a9a1d6406785bd01be038406c8a8f157a2b045588a4104ca3a0c557855795720bfc296847712dd01ce2a680730eb2062406780c300c229c453b8a8900fe195c7bc855714f2094c0188e7d151a0a2c77c8e7b01c203647bd8a7a9df3034406484ef09fe0dc45414e7d80e61d64538854d1512030c06880cf0aae29e453b824f1ef2195c03f818900c215ac2b384ef130639ec13e82b714f539ee73e82128aaf01cc2a68a891ef229dc32b875914e201fc0c480d1019e01841418557151a15ac2b384ef0426187434b85f9016e260e070857914f5155e039854d0b8a2a222a6c073035229dc0d18a7301a2033c2a683130bca3ea453d8f810cae1d64538807f0512037c0c480610aae187434b85f9016e0ea41f48f3b1509155e144821309ee2a2a2a6c073035229dc32b875914e201fc14481a314e6037c0c480d1019e01842de854d042613bc2ab856b14f62a3427f8a831c862a141f280b70be217cc36e86df0bd2188c4c18a7905fe14b412545578cae1d64538807f14e6037c0c48061053a0c744598e3d151a155c7b14657819e030c0e581d104a629e22a6c06100e606a43ac8a7114ee068c53980df0cae01fc144818901a2033c30e86170d2e1b742fc86311cf63ddc18e82ab116615b42a68567151939ee0d48073034629cc06f875914e201fc53b82890312018430e86970bf202dc30d86cf0c4a17bc06880cf130629e40e882ff049615647c049838eb206a4538807f034629cc06f80cf0186093c13282551f3e28f232bc07f0512062406880cf018616f479a861d0c2e186c34b86dd0d9e17e43188657016e0c3c17f8a7904a6093c0188255077e0a945428a7b07ca3e02039c1391df23e14176898300e63e8c17681270eb206ac73d82ed1f5d3ee62e28af89f5f16f424b84991f5a06e448d4ea38b7a0f941f48f7e9cf71d640d58b1116060c5c7d68ea311c101ce09c8ef91f0a0bb44c1828900c203843b880731f462cec03f82890b7a39ec57a82ff11ce3ee44774e7b8312034406780c30b7a094c127803104aa0efc73a83e5165d01ce030828905da03843b8898300fe1d640c480cf018601cc7d785c51cf63dc47ddc255049d1dc606880cf0ad6159c277856d0ee208524c1c2890eb2034406780c31f62260c30b86dd0c62171455485670ada3edc54b80e105553ede06880cf0e513ebe2de8f878932239a7b1c28b00c2038405b85f10bea1b7436786310c360aac109856d0a9213bc78a4e3d84fa0344067856b0ace13bc2b682130ee338f4155460784a62aba1b4c36b06e601d2039c06101fe3e1c55c847707c601fc093818901a203240388f8d0c3a1a5c2fc85d10c0e02dc0aa8f1700e61dc4226816b156e3d8c1c781cd06d20c840094f878b7a3e1a7c2c3111df204e43ac806105120bb47c285e51f5e3ec403f8fa31f6e2c0c0708fb98312034406785bd1f72085430e86970bf202dc1d48559165e2cec7218f469f7303440678fb89f6f049c3ac81ab05da0a240c480d1019e01847518fb70d2e187410a8fb989de15542b58b3a9f6f03fc03f860702a604f40b58b351f6b12f40e24ea380fe0a2406780c300c20bfc0a78af504a6093c13281cb04aa294c10880d9006e0254751861c9f47049c03881a31f461dc27d9c25504893e8e2de8fa29f632a940d18a8e9f5f0bb424c8f849df304e43ac85bd15262ab40d18ae31df23ea423b8adf1c86113456e4fa9860e3e1277cc139155a068c5718f27019e1d64549807f0312034406180610b7a3ea457385670ada3be456a8253049e00c412a83bf15be11dc7d682b915ae038413f86389f5b16f47d5c8f9061a252277cc139155a068c5718759152616f417f8ef90932252277cc0cf02722ab414280d11f522b9c2b3856d03462b8c79381b71df22b5c18b8ad89df31d64549807f031202f4061806101c218e412a825904ae291477c8ac29f5304e455681a31f4f17145714e2d80b238b27d2c2ff061d3e8e25b84a09f430f5c0544f9f806e05bc04a4f9d95f2098c5694f9b8ad62c1a7c5c08101063e3a3bfca411e9a29723acc77f033e069c3ac8f8a9f33034406783e107ca2c9c59d8f978a0215aa7cacb3b1d6314b459747598efe1d640cf8eb102722ab2793c5bd1e4d3e4e1468af89f230c4c1554f8f889a3cda758ceb10efe))) (q (q (ReplayFast.packedGroup 6 0x1cc7848e6b0bc72be47b785e29f03171457a4f7f85fa3832793c0731e123c9a2f1c5e3155d3dbe0d081a31e773c6c53c4edd850a3e4a332ce8d1cd61d640398f091d5a062406880c300c216f41dd83bf079a3a0c1e0866515f22bb41468a819dba02da332c3211d1a1d640398f091d5a06240308285016e199476e8a9b149a00dc540818b03422ad2540c44d15013b762f886dd0bbe018476046658eb201cc7848ead1d1a06240308285016e17c436e85df0cca068c58e8ec1807a0de403a46658eb201cc7848ead1d1a06240308285016e17c436e86651d822ad401e837906813b061428e8d0eb201cc7848ead00c23b740d48aa5163a3b045294edd850a3a343ac80731e123ab40308139150228f45388ec1807a062a746ce6b07d20f9c742cb3b034606a47468ac09cd73edc154444b877e2bc2154c0731e120aa45748759152e034406780c30b7a0bfc2258ecb160e159c7cb8b0515fe0dfc1f383e116062c040d183bb1d062ac42068183149220b60b7882c889701cc78482a915d20a143ac8a9705fe2844756818901a2033c03085bd016e17cc36f862308962bfc7218b011f2e2c1c4d5c52d12de0756125847903a707540e98e0c801f0a1417f800f002205641d5824a88971d640398f091d5a0aa457482850312018405b85f50d9e19b406880c30b7a2c141bf844b06ca0c841938f6e8897034406784ef09ea3e6a154c75900e63c24756818901a2033c154844b0ad6159c27785010ada09fc73581a1034626ac7428ea3167211345454ea386fe1e52742c75900e63c24756827f0312018405b85f30dbe18040688a9d164e2bbc54182ff01fe0564739847704b23c6459149ab8b8201cc784875901a2030c2de89ab153a2c9c5778b2907c60bfc59183bb1e323a0c1db840d04b209cc58b838510f126ae2e080731e121d6406880c30b7a0f9c1f08fb115ea2ce459782ff06fe0eec741840d14a609cc4d54e6b84fe0344067844b0ace1704039856b0a0213bc15487591e123ab40c480c30b7a2a3c5578abf156e0bfc1bf879507c22ae41dd8e83081a09cc52089ab84b221e23cac0611db9112e22580731e1209fc15487591d5a06240308e6b0ba602dc4d585f5151e2abc18e86cf05fe2544336852d0f29174e1f285d29357068c15480731e1209fc2258e6b0eb23ab40c48061016e17c436e86310b8a2bd4588822113562b3a735c75900e63c24756818900c22b0457c81a3167639ac05b85f10dba18c47be89ab84ae0a92225c0731e1209fc15487591d5a062403085bd08962aa45608f710342068c5468b3b01fe39ac05b85f30dbe18047428158889701843ac807305523c2413f8ead03121794225852d0ba602dc2fa86cf0cda1e562e980d1018601842de85c50aaa1e540d18ab91c860efc55b832106560d941bc8ab48f2b034406180610b7a2cbc72183bf164e0c8419587948ba716f475183eb0ba50bae1758e0c88973ab40c48aaf152a283c76081a1034602dc53c8af50be61b7c3008f8f01fe11dc295815905fa112c70645d387d2068c76145539c862cba154c313055201cc06880cf0ace06b418e85d313563c2413f87591d5a062403085bd0b82154c5548af91ee2195c4a4895104e639d41d48e831665154e3ac80731e123ab40c480610aa639d24d5c29f11660344067856700e63c242a58af904ae3df22e9c1ad00e6034406782a90ace0c7478485d30626254c4d5824115f2178e2e285e29e4f06a41b445d380e63c2406880cf0552159c13f81ad063a1d640c4806106263ab431c8953135615647b842a98b820aa42be454d8ba62cac1f08b32855315341548f2704ae3cea7a0c5f1016d3cee0398f3b03522b3c1108b109e7704e453a822114fd3c9e039854d1e12178e0388af503523d0453c42a98b8201cc06880cf0ad614042b687591e123ab40c480611e4e09cc74182a915de2bc41f0827f1ce50aa62e080731e123c9c1398e8301a2033c2b585010ada1d64756818900c209ec1548313153a2a7c1f08638855309ec2e080731e123c9c1398e8301a2033c2b585010ada06b43ac8ead031201842de831d06260bfc31c82a91292254431a863307521b3c36f8b311646178c311837f048a001403a4f27835a0c74189880d90ee0c34432465786260bfc43b454d835a01cc784875901a2033c06185bd0b8215341f583e307ce3afc7358f370ad614045918b2907763a0c1db8f19081a060c1398b1702de09641c2880c8a9b15b43ac80731e123ab40c4806104fe39c21b4c13914f101ce3ac818901a2033c030854d00e606841b485670ada195c79d8a93155a2b8c793807f01be02dc2f886dd0c623dfc7c88ad69eff0344067872906d13cee067836900e606842a680c300c23cec55e80df1f6e2c0c1898e3d039607441298af49e77195c06880cf06d215ac277807303421d640c480c300c216f479d8a8f01be3afc7bd82530062072c1df8e7b01062a7a7bdcead152a3de60e88e7a9d7f16f41f183e71d7d3cee32b80d1019e0da42b584ef0ace01cc0d0818900c216f403f8f3b0c0e3d8c73d83e307ce3dfa7b1c0e10af22ac2303c0cf0186072c0e886069e7701fc32b80d1019e0da42b584ef0ace062406180610b7a16442c480df0a120d847218f3b039600340e882531e6e0f8c23b80b70be617d436f86cf0c02186c0ac830d0429) (ReplayFast.packedGroup 6 0x1d64756855705fe2af40d48a7301fe075410f8aaa83ab018401d81cf150e092a05ac04901be03440678f630acd0126039875901a2033c2de81d500922a747218f971f4101260ea82a90eb201cc7848ead031203440678061016a01240d081a306d23dbc05b85f30dbe1804311867307423e5c2de83a11c8617ec79383af9e722a321d0ca831e722bba024c0b503aa1d640398f091d5a062406880cf00c216f473581a906d23abc02483af1c860e842e686010dbe17cc05b85d305fe25bc09c85591581173617f815680933abc73581a9016a07543ac80731e123ab40c480d100c216f475885e31cde390c2e980ff05fe25bc0ac85590c062b0436286cf02de0e8c2e68a5712c601247be4e6f956e15340b78f188bc73ac475780cf01a201cc0ea8e6b06d206a405a82a90eb23c247568189017a01842de80b70be61b7c30086230ce639bc2f18e431e4f3c9c79cc0ff05fe0562793ca85001e0ec22f1c2ff0bc53ac61d08e6a9d5f033c06880731cd63e5c1d74e6b80e639ac06780d103aa0da2735ce6b00e60aa40ea8f6f016a1d647848ead0312018405b85f30dbe188c3008ead03123abc0ab82ff0bf53abe0c480bd0bf639bc2de82ff0bc625bc7218ea78b8a3ac2737cac11cde0bfc12a8159001a09122fdcfb915e909262fd80b6816b0754154875900e63c24756818901a2033c03085bd016a068c1b48e851ede02dc2f986df0c4639ac1248e431596074c746c5c5165d074e17f852d08ee11e41258a1503a538ee544847715092b2e59d84770d8909261128b0a816b075403980d1019e16f474681a906d202d41d78e431f2e174c09c82488ba72a341f28a84875f06a479c4369850a3c245778f971db902d605a8e8d035207543ac80731e123ab40c480d1019e01842de80b70be61b7c300862306d2390c7cb83a1075e054c00680ff04963abc54643af9d1a0bfc1d0c0731e123c9c557436995062bbc07f8f64816b3a340d483691d4e02d4124c5d3158102d60398f0903aa0ebc15487591d5a034405e806102de02d41f28f191f1d02d60b780b5029a053c3628e6f14ae0ea41d0825504d225941248ad300921894332c6cf0b990ebe79b83e515f10da674681a900e63c247538edd1d1a06a4753814f02d60754154875900e63c247568189017a030c03085bd016e17cc36f86010c4619cc1b485e31c8619945608ab9001e14b41d782490782024c12a80ad148119960a7816b03520aa43ac80731e123ab40b6816f0272296451e8e3b0cc9178e0b58ab702da05bc5348a4f1c7639b42f18aca86d301cc7848369155d3a9e0ea807301a2033c7cb8ea69f1f04e45424f3983aa3a9e79c8ab69d1b01cc15481d51ede3c2474287591d5a062403085bd05fe0a1405b8ea70be61b7c30086231cd6054c006824b1d1a2c9c59d8e431d613a360ea8e8c9edf034406785bd0e523e245938f990aa53a9e0b580731e120754742828505fe1d64756818900c216f405b85f30dbe188c7358e8d164e2cec55e8e4302da05bc5978a6d14a614b4736825504913a3623b85c50d8b16f43624e859e6e11dc57a46e59d5a3a140ac80ff0dc93a1617f8f3a950302dc2f886dd0bbe01d2504c3c10775199653c8a3d14ea39b42f1c1cf1f6507560398f091cd6178c73586651f421d640398f091d5a3a340c480611dba02dc2f986df0c460bfc504824504aa0752504ce6b0eb201cc7848ead1d1a06240308edd016e17c436e85df05520014540837f00e907560ea8e6b0cca3e8417f8073055228241bf8a81844a2c4a504c75900e63c247568e8d031201847358edd016e17cc36f86010be21b742ef82a9017a087c03a8003006e00ec0a98aab1d4e290a4d5c0611501075673586651f420bfc3ac80731e123ab4746818900c23b7405b85f30dbe19cc3118601017a030c0d081a303aa3ef458e8a8916762cbc19280ff0a5a054c12483af02d609541e08093015a294a0eac1a3034239ac3328fa105fe1d640398f091d5a3a340c480611dba02dc2f986df0c02172c0ea803500b6017402b89ab0b8a2ccc5468ad3064e03fc0e7801293572a245368a5301fe05c40a941d5834639ac3328fa105fe1d640398f091d5a3a340c480611dba02dc2f986df0ce6188c30081d50396092c7ca8f93064e3e120eac1a31cd619947d082ff03aa1d640398f091d5a3a340c480611dba02dc2f986df0c020324061803301f205647c78e6b0cca3e8417f81890eb201cc7848ead1d1a018476e80b70be61b7c30080c903aa030c01980f902a605ac7cd86730c463a145978a53064e3efa0eace6b0cca3e843ac80731e123ab4746818900c23b7405b85f30dbe19cc311860106c216442c9801d06420cec7b782ff1f263a144d581a103462a2450a8b2f01fe14b40ea815893570bfc3ac80731e123ab40c48061016e17cc36f86230b7a28240d48a1513562cba504c2ff0eb201cc7848ead0312018405b85f30dbe188c2de8fc1150a28244d54fc185fe1d640398f091d5a062403080b70be61b7c33986230c0203fc0a9816b1f3604e45208ab91f7f14b41248093075d3e4e7c981a11f7b17147dbc44d15193e8e2268a849f4301cc78487591f3f05947a48aa89f2706247c9816b1f363e7c0b7855715813e7e5288a5708ee0ec629683b09f3702f40618fa09f270bfc0ab8f8f88ee3e162e28b329edf)) (q (ReplayFast.packedGroup 6 0xffc255401f803e126405884fb02991e3627f8e7a89f71e3403f819505fe13ea3c6c0d912c913ee59d82870b7a390c59383e90116018405b85f10dba17a427d8b031d060fb45048a5289f716f47218b3b164e0fa41438061016e17d4367861b09f60124148844a89f72cec1438b27009201842c8858915c614340e884ff042e1e34279c2ed02622a220a6c01f09322cec2de80b11c862c9c1f4808b00fe2bd455d8ae3051613fc2798195029913ce24c8af501620384279828f160505360a685bd1c861e54593414d8b7a390c5938379076e2c72058c01f09322cec03f80490b221624597814d01ae038406c8b0314a602140e98af50a5a0bfc3c980b1052203541f78b270a062ce41d2c4f512f902c60708b0301b2294c0e98af501622cec57181d104961894367861b074a13dc59c43a58162018476a42a995c62cec2c88589164e1434132c4ff12f9074e1478264829b1264597801f09322cec1f2807f00c2065414680b70be61b7c311814d1e12074c57a414d803e126459d83e500fe0654030828d016e17cc36f862315c6053457a852d05fe0744125414d89322b8c00f8b3b07ca01fc0ca8061051a02dc23c814d16060aa42b78b3885d314ac70642a981120a3405b85f50d9e186c50a8e7304aa09440e58e7b042213ec174414d811217cc36f85cb0be21b742f4849900fe01841478265049e094c5298255039600dc1548095074a05340094a0984b22824154444b811616f41f680f708960efa509c4f9167919b60308b2b1d822c82279c08b0092035c06c85cd04a6008c75c42a9806e026200fc07f009201842de801f055213cc0458e4307f207541df8b2715ea0cac58e803d06f23a0c52980d90b9e09e4149829916062b8c12c81d1048a01d479686248b9f022c1fc85bd077e00941d0c3a10acd13ce154801f00fe018459783f309e609e41498299052e2c0c5718af501c207440ca85cf164e19b41d48f548cdb018405b8e7b0be213bc36e84a50bbe2c747ad8b388b9f0f8473d84f9167113ce1f982a9165e007c03f80490ace15e458180b516722bd40ca827b01c215ac277806106422c9c7cb8ae303a23b5473d861b07521b3c312824a864303841f08ea285530aa414b8299052609e406980c508ea11dc0cb801f00fe16f42798e4307763a0c1e683bf0642284c58c85cf081e1034735866d162e0e14594466d86fe0de458f45cf80c2158427785cf1d5e2b722e7c06107ce173c3364b1981c20364524466d80c219b430d836506f23b5456d4a1388ee065c03f80610b9a3cdc57680d9006e0f9c74244f3852e0a64149827901a601845098af116022b7c07081d11d5e157c5988eb11646129458c803d070a01d42ef86dd0c2e3b5410884f305d13ac607083e709f23a8a757c1d10ac213bc24d8e7a9d0b0de45404e6b892a255a154c477003e01242de83f30ace15ac2bc84ef016a0aa459a808b077e00941d04b3580920fcc2b38579016a2cd473580d500da01bc7a34e6b9602170473542a988ee065c03f8f370b9a0aa457b83e701b209fc75140b58112094c01180b49cd70214528827304b21c7259acb0115e2170407a80eb15720c744c1ca5104e61d6612c8656874316f40458983077502d62e08089049e094c06a81d90741007e05a801f01961d6200fc2ff0eb22bd4011801f04a5112e01280d4816b11dc2de82ff016a008c00f802501960334129844a8eb301242e082ff15ea022414b824f04a607641f987589307104c06a40b588ee01242e082ff016a3a140448297049e094c0ec81d516460fbc3acc56701aa15e41d0c0eb04ed0756044829704a600c42de83f9077d05462778e7a816b0bfc23b814f02a201fc02480610b7a0d841f380b501ea0fcc0398af10b9a022c1dd80d9006e03541e0809704f23ba205ac3e706c211dc03f80610b7a0fcc0398af1155e173404583bb01be00dc1e0818b04f209fc154856680e70fcc2c8858901122aec14b8f448093033c06887590092038406c8073152e28fc74187291f4101ce02480d901c201cc06880cf0b7a02d40d181d51e320e842e98983166a2cbc59d82ff1cf92cd62e283a10b7a2cd406780d100e6012407081d50ba602d40d08a8d088e125c59b84bd12d12cd617f8983819e0344039804901c207542e980b50346257678485fa8ba7159c7cb857915fd0e860ea80b50346033c068804901c203641d08acb1e323a340ea80b50346033c06880730092038406c83a115963c2474282ff0342174c23b852d164e257409e8b3492bb01240d180d914a6034405e838f097a257420e83d7163a0e1459c43a186d2159a0eac0b50346068402480d900e63c242de83a103aa3cec17f896f150e14b42e285e313062a22543cfb7167507561d080b50346068402480d901c2174c4c185e308ee07545814983889a25967418a528bc73a3459941d580e63c2402480d9016a068c2e682ff0342174c07f83a101621d64756832708ee2cec29681d5043e2b3a2e9ce3b1d0628f22e6caf5148e11dc2abce8315e10e8605a81a30342012407080d1019e159c4c18579089a2c0a1b4c57914922c0c7418f34855315e457440b58092037c06c8a411d062ae40398f09155e02d4560852d0b7a0aa417f832512de2ad41d283d712c90aa602480df01b229047418ab900e63c2455780b5158214b40708ab10162) (ReplayFast.packedGroup 6 0x3407e816b0aaa0914537866d04aa096402d8a5715b703ac053467384a2095473944fb80e6065403f80610c2202dc27d8ae715aa19cc5948fa68ce7034c1f68adb064e2b7a27dc01f00e6065403f80610c2202dc2f886dd0c62040427d8f7d0b1216441b0850d003e16f433984ff1dba040a339c07f02022ca459d8eb1167913ee039819500fe018430880b70be61b7c3398101018e034c1f88fb915f2171427d4073832a3bec0394e7d80c202dc2fa86cf0c3617c436e86311cf205441838f5280e7065403983f30202003c03f804900c209fc05b85f10dba18c47d98f3715aa39f41b98e870ada0aac7c88af706222abc1c380f51e3e2bca743c07f00c202dc2f986df0ce60fcc00f85670ac202fc0a8841f00223a1a039c0731df70a14080801f00fe01842de80b70be61b7c30086231e8a0bfc3c2815902ae00340b5824504aa096412b8a451df62b0a7a2c5f50d9e186c2f886dd0c620fcc0308ed509de3df42b0407386c204041f980731e8a065473e837f15ed04060078101163a3aca080c00f032a3e6c78481009f37003c1f981951422007c03f804900c216f43c980b70be61b7c3008fbf1d9202d45748f691f353efe007819506c201cc080c10115d13ef617f82ed11cd3b262de8ec89cdf17147374fb7860a0aaa003c07f00c202dc2f986df0ce6180400f8035000e000c01b83ad02aa3edc52b83c102d609540574fb9849e09547dbc07f00c2007c7d48e749f67012405a4f7d8ada3ea41554edd8a962782759cb070b8a2c0a080c07f00c2003c14280b70be61b7c300823d003e01242de8f690f06056407c80ff020139f603f8061016e17d4367861b0be61b7c30085f10dba18c42ef801f15aa3e3c03a84ef000600142b08159042215b418182aa93cb2c0c2268a7a820716f44f2855513c504060968a7a801f012414e800f1e120a4408083df0206174c7c4801f00922c941ddceed0775040e1ef829106c2112c394854c82030654080800f05223c24036829d003e012459085d31cfa3ee42de810296430fc41f98a17162f17145924a1787e60fbc59549ab87de2bba4bec0b71f2e17ca080c00f1e1201fc03081010e523b7405b8b1700fe01840078f09052204043948edd016e01b400f80490b7a25f4081c2ff0f0a03dc06a4101801e3c2403f806102020fcc76e80b70be61b7c33983f3001e3c241f884fa8203003c78483f31dba01fc03080b70be61b7c300801f0b7a25f417f896f135605642e28b210206040450b83b71f0a14bc706497d8b8a25f273ecf09003e01242de8e6f89562c962de8b2715ea2cec72182ff1cfa2cba58bc5f30dbe19cc0078f09009216f425584fb803e01fc59d8af509f62cbc1d8c3270761276624b89d890873acc05b4553850639e2007c0490b7a003c1ef84ab0aa50eee2de83df0092129c00f814b0a9a022c1dd8e83076e386c25b840b03062c5c7378b250706210a2a9c5bd1efa3e2459d83e907ca154c7b24f7d87be1ca2007cb1d001d3b5e15c824e801f3b5c3948f6f032a01fc0308ed70e52184405b801f0b7a3df41b08e43001e3ecc17f8ea712dd3ece03780491f43171457a8f9d81ee3e52007c19500fe018405b85f30dbe19cc3118601003e16f44be86c501ee0bfc0e8800f075a1e140ab82450782024c0b58255015a295a7bec01f009216f42c885890a1a3d947ce84ff0fae27844b682ff0b8a152c57a8f7d13c53e762f986df0c02065400f807f0b7a285c4be82ff02b225b4081810109fa3832394c2930e513b5e1f986111dae0fbc7b24ed78b2216241b0850d1ede065403f8061016e17d4367861b01a6031c00f85bd1f3a13fc4b682ff061a171457a8ed7042d3e760ca807f00c202dc2f986df0c02007c2de8b3b142e25f41f68f8505fe3e6e4b781590a5e040c0808e0c9f2f1b7c3394f9581120a3c06a4f9381160eea1d7c12d075d3df61478f7c9f1f018405b85f10dba177c03a80051cf53df6044824f057603527bcc0f303853dbe57185c515cd3d9659385c516553d8e56a81d314893d6e5098ae69e8b16442c482791e893d562de8f3b81160efa4bfcee512fd2ade7768ab69e730bb479ac52d11dd3c9e036829101a93a162de8e1b15612c6e2de8e1b155e074c5204aed95f2074c52b48798b221624576482d811616f41fb83bf0656012425383bb05fe08f42e08e851d06386c25b840f081609cc18e882d1636257c43c829f12892c6e1be8379163520b60a5818315fa2924558837910593b0614c8f969d7316f457f8e1b156e0c74757c31312a13a162c88589052615ac7768508965b16f402483df094e0f8470d84b7157205145964e6b9cd612aa0a8c06102a139ae1fd83ff16552cc67838f7895db0a4c7a24839811616f41fb83bf0656012425383bb073e052c79b8aed07d20de457c8e830b9e386c2058a4703060a4c557831d02de2ba4189883896530124762401f963a007a570c0490b7a395456e4adb811217cc36f85cb0be21b742ef807f00c2094c0e581d9158600ec009807501fa0df41bc8a6115c210e456d4b1f839639ea3c6c0610f192c760248abb8b7a28261f884aa92fb17d4367861b15f2022455d8ae70c2201240308f9d051e07341298211004600b4176812b151925963ca807315dd1e561b083e100e62bc23c9c27f05122b5a05ac297016905362de80490163)))) (q (q (q (ReplayFast.packedGroup 6 0x2adc2de8087009205a408389e1052e29bc3944ae1800e01242de84ab001d2ade02480df01c23b3458c4a6f864e0f840418793009239dc03080b70be617d436f86cf0b96186c5378ab715b73c9453b4ab78b7a021c0248169020e03e473b806103a2004c01c8a5905da39e2537c5bd010e01240b481071cee20e2509c3f30206001c2de8a97153e09fc0418a13053215ac2778aa7064229a60c7800f1c362a3a509c103000e2a5c02485bd0956001c549808304fe003c5528eb1154d27861b08f4688970a1413f8ae88207112c00380490b7a2784081808b1c860efc54e802f02d1040e4f0801f089601245098103051e16f4043804902d2041c73b8a170e52293e2de8087009205a40838e77000e05942968838942f16f4043804902d2041c73b87d69427001c0248a9d0f1a01bc7ce49e1889601242de84ab003e112c00380490b7a278404583bf005e399c7ac49e1803e112c00381650092173c73b8103051e17ec4ae852d13573e8c597495d9cee2a1a081c5bd02051e360038f9e8897001c0b2804901a61e34784895d142e26ac296844b07de2c8a4aec0d3019a007c784895d0b7a031c0248169005a08742c8858906c2140a4aec00702ca0124554844b1e911e3600383f101a6031c00f80490b7a1e344f08e7702d200b40838253089625724f0c3ef15391e3606980490896001c007801f0c22034c06380490b7a1e3473b8169005a041c4d9c25312b91e361ef80d3018e001c0b28aa915262a7c7a4808303a6094c51f81cb01b21e32336c5c50cd905360a68a8292bb001c0b288390fae14b4394483980e23c4a416c52d14f11f5e5468783826a29ba394ca85026a29aa364ca89026a29b2330caf909fe2b522e7c0071eb113ce1448ad4877713e45534103810e3a440b48021020e040c06a43af953a39dc0b48a83020e053609a8a68820703a4079818680e719a42ef401f87e61ca2007c199033a2a2473b8aa4800f001c07080df001e040c024801f000e0534148844b00e6035c2de82ff12de1e1479383f11d4e012400f8007001e035c0a685bd0f0a3c9c1f785910b12170410f822509ce2cf428185b512d625b42888972829b01cc11e801f000e003c06f85bd05fe25bc1d783611c8605342e2852d164a386c55c414d8b7a012400380d7003e01cc17f87850f06037c00780e1047a053406a82b3056225c44a485750d92198c3308314875f16f400f807305fe003c4b785910b1214344b6855515ce284c595414d8b7a25bc2c8858907de2c84286896d0aaa3d6a039c00701c2003c06f807302073a147594073800e036400780df1636257400380d91ec6037c58d800f15da012400f807302063d940378fa0820716f42c8858906c213fc28687d71f4101ce00f800f0b2216241f7850d1eca13fc03985c506fe2ce2039c5bd13c226cc2a584070205003e1f98729000e038402480d7163202142de801f00e60bfc3c180d505322b5c47381311eed001e003800f003e16f40a683bb1f120ebc17f896f0ab22cec70d831d1582127618989488777053400383bb00da0a641ef85670092173c00f85bd05fe2cd44b78785074603542098962877720b41dd814d001e007c02485bd05fe127470d831d12920c4c55b449d893a16f400f814d05fe1e0c0248ae309e6239a24ec49d000d20b61dd814d000e0f9c1f0800f003e0bfc41c882d165920e611e85bd0b822cbc741827314a6174e12c887a8777001c1ef800f00920eec14c85d30b9e0f8458043bb801e0534003804907762bfc76483e31dda2c0a3cacfa91f590eee003800f07c20f9c580882d1605053600383df009205347c484fb07d20f941dd866c8dcb0c4c7d6466d8b7a3b0a27dc0490b7a2cec2538e1b096e2b040a28b36875f3b2c583414d800e003c0248101075e3cdc1f1814d15e90ebe1f3879510722bd2080c3df016901ce05a8ae8800f040400f807f009201840ca80071e1209fc05b85f30dbe1804311807309f60ebc590827f032a01fc2de82ff12de1e140ac8157001a03f40b5824504aa096412b8f190cda17142968b251dda2c8a336ca6f14ae2b4c02c8ada89f701cc0038f09003e01242de8af9075e2c8473743af800e3c24039819500fe0184080800f04fe02dc2f986df0c0201b400f814b009216f47d48fad063a386c09886e480e7065403f80610202001c13f80b70be61b7c311860100e60a64036801f00fe01242de82ff0f0a0564006824504b20fcc2e7856b01aa2cd427780eb14aa3b041908a4e80e70a6478483f30ad63b042778aef1d462bda003c195020201fc03080730c2202dc2f885f30bea1b7436f86cf0c621804311861b09f6001c00f823d164218440ca807f0b7a0bfc4b78159001a091412c8f19075e3ca457343af832a01fc00f82ff02b203e42de87830092018476a8e87075d001e27d8073000e2b9c5708fa6800f13ec0ca807f00c201cc30880b70be21b743188101003e2c5c044866d1652032c06984ef000e3a1e2de85550aa23edc4b74007820201fc03080b70be21b742ef86c51656001c03a837306dd2c5e27d8073003e2be458e8b169653022405b85f10dba18c473d81cb1f52094412a82a48cdb02247dc810089f7065403f806100e6184405b85f30dbe188c30085f10dba177c080836109f60bfc2c485910a1a007c03f85bd12de1e140ac815712da) (ReplayFast.packedGroup 6 0x17ec17f86610b7a23bc473852d159505360a881a90342007c336823106360532154c2ed0b7a0bfc7c342658b7a23bc47383a711c9040e2c4815101a221e42c8850d019e030c0818adf16663c1c23980d110f22ccc0d48e8c8207054406888790c2216242c8850d0a9a3b6403f8189019e030c08182a90346173c132823d04c6074c1278253030609540e583a50e522b7453b8aad1ec62b0c19380ff02de010406d801309f60252394c2ed150629cc51e84ff01b639ea1d2c2fd1e063c0417ec5bd11da247c0a7882484cb16242c8850d05fa099456e8ad515ca0bfc29683a48b9f16242c8850d0b7a2b9c5468b2b05da2cf427c88ed123e3dc40a781d303062092154c10302a2034443c80cf01860aa42fd85cf049d040e0a880d110f206840d4866d04620c6c081879488e72a1417688ed12720bfc182854b15e223fc76b893a84cb0bb413282ff14f10bf617e83bf85fe3cd21d7c007144e0bfc2394151875e001c0a843af875e0224147825300460efc362c0f707de03521dfc3af01120a3c12980230d8a007c2f183af01120a3c127801f077e173e39485f50b9d1ca62c485910a1a16f43948ae715ba2b8c572847709ea247a394c5bd0e52247c7808a8716551ca623b847916762854780893911da1b262958f7e8d8b03dc339c3f101a90efe1d78089051e0efc129466d800e28e4332c5c51469173e15a879489f719942f643bf805a008c09540999dd202621d7ced3003e3e7c1df84fb0b7a0ebc59985c51caa2cba1d7c2ff06c216f42e783af0cda25bc416852d05da2b9a336c3610b9e16f425585f4875f0fec1d746618bea2c943ca85c5062e2c522fac4771c760bb457145cf85fe16f447388ef08ee14b47358b3a89f7162400f85910a1a0efc7cf8ed305fe13ec56f8a8516663c1c17688ec89f70efc00f8f9f15760aa2279c819060e20aa132c2ed15062a34416826488e7001c5128a1d1e7228e21dfc01f1f3e3b4c2de8af115aa29e457c82ed05fa39547c042fd95f2283c2de85910b122bbc286866111da247c49c82e985fa11e417442fb85f611ca1ddc0070b7a289450e8e1d1f790e8615880d485530bfc1d0852d0b8a0aa21d0c5890b2214345958b3b08ee0e821d7c3ef0bc60ebc59d82ff0a5a0aa21d7c5890b22143423b8b21074316f417f85c51eb625b2133c28509e5054650f82311531053600387951c3a08c4586810388ee2c4205ac4770f290126122800d03a2056456f847715c5001e02480b5020601b40a685bd1c86022c1cf8007009205443628a9d02d200bc1df83f70cd905462de808b00920e841338007009216f45388151089a12ac55243a1809239dc0a88f55005e04b20a6c06d07f20a641d041038b7a02d4003804902063a4c00741038b7a02d4721808b000e01241d78103016a16f40458049029a099e0b4802f07da0efa0a6c793029a0e7c003806115522a5c5498eff07d203840a88f5506562a6c1bc8f8f0b920024109415187ee173a0a6c5bd1c86001c024806107f207547aa802f0656399c54d8a97153a2a4c54a803d06f2038403a85df0dba185c1dd8ed4816b02d40a68f090f1a16f4043804902d2041c73b8729016a0534784878d0b7a021c0248169020e39dc00381651e1220b43c1852d026a298a0a6c14d016a040c00380490b7a18443398e7702a206640078e551505054608180b5029a184433985bd010e01240b481071cee1ca405a86110206053433980871cee16f40248169005a041c364895d02a20f8c1f284fa82a30b2c2de8087009205a40838ab71cee1f5c4d581510106018405b85f50d9e186c2f886dd0c6217a412a800702ca0a9c73a85491f5239ec10a83a7000a0734176809914ea099c51e49ab94f604d4532495d8b7a021c0248169020e39dc52787d68ce7001c0248aa90f1a2a5c54f8a9d1526020c1f286731dda003a339c0e10112001c0b28061016e17c42fa86dd0d9e18c430d895d14e20bb442182110a92072c339495d81c20224003804912ba00b4082825104a6296c12a80bf054a04fc0a18311151e3c7c550495d809201bc096414d816a05347848b1d0f1a39dc0038165135620b478d852d150d20b64168a8c90732c04574852d160d0536003814d001e0fc4570414d820602d4308814d0b7a021c0248169020e00b473b86c9095602d43088103029a021c73b85bd009205a401681070d922b6c05a81030c22053473b89b3156e0d842a6883913ca0b2c12a895c9367020c4d5495d86c216242c8850d00c2257473a8e7309fe3b941818842907305340438e77156e16f40248169005a041c36483610a9a018453785fb142e020459846c981a626ca0a6c3610a9a001c2de8aa9153e2a4c53484ff0106001c54b80e11d462a9a05ac007009216f41f989e1016a01b414c8ec1153a021c748816901aa041c57640b587e62b841f980490b7a12ac08183f3016a021c73b80490b7a05a4083814d02a329dc09a8a60829b040c1f989e1016a021c73b80491d222adc2de81690042041c5098297005e1e4c41c814d06e21ca40e8808102a20f8c3644a1380922bfa05ac793000e01242de8a9f152612ac0038049016a2a540e88083152e03840078aa51d7e39f2239c4731c1927861f980490b7a284c0438e9102d2008408389e105322bfe06a8aed81ea03ac0c349e187e6284c73b8ae10206)) (q (ReplayFast.packedGroup 6 0xba629582a99efe2382125c0650112034c12782551ce904060818003020219b4154824b1edd0aa656085c51579092e072804b063a16f4189824b0552264c2a58eb513290aa618e85c5062601a47788479142a16442c4850d164e13fc4a786c9134d092e59d84770dc9040618e818302020c7405a8abc820316f4189824b0b8a28540808a52849716f459d8a5708ee05bc41d42458b7a2c1c2e28a091605074e032821282a302242e08e97049d04060b7883b10560ba441f4049800e28e45138a210a5a0bfc7574003820617040018089052e093c129802303b209dc02480e71e86000c044829704a6012401880230b221624068856b0202068c0d08007144a387451a815114390126081800301120a5c12981cb0062008c2c88589009203442b5814d0202001c5128a211e2e01941898e3c829b00c401180070b22162451481019c2a1422024c5c101120a5c127825303b209dc011825502021e4c0ca807f029a01240038a2514423c5c03283131ce905360038a29009303947a140038206000c0248adf15e205340d081a3150a0aa4597414d95e207440328b0115720c4c0718e3c8093000c06880cf0ad602f406485910b1201240d081a3029a074c77983ba83a7068c0d08ad515ea29e423b815185da3ea47d7414d820605340a88610829b170413980070b7a289c5748ad515ea29e423b82ed029a21a41178ac48093000c06880cf0ad602f406481030b22162418e8049035209140e982ff1de6001c5128a291442287418982ed11c1074e0d481d2848b040c18e800301a2033c2b5804903521e542778793032a01fc2e082730306074c17f83a5048a2ab43ac8a44848b019476a81d100ca187430d86970d9e17e4312824b048a0ea412c8f0d016d0e9656b8ab11eee0e9452441d38f262ba456a8aaf14f2019418980e305da1dc2058c5c104e6001c51385fb14510126081831d075e11cc02482ff093a173c57184770a99012624e8ad48007040c3c9819500fe16f40018adf15e201940e882ff0162126c70d80071462012c17f8adf0f26065402486df0caa074c1b0c3f301da01a403c8361038d074e0038a3100d206541888fa505da04c45424049800e28c4076807f0c02188c02482551dce3aac0b581d314d5126e5788b010b7a17041398a5104b2037443d82450c461b7c2f980b70936386c59740b195e20bfc58085bd063a2ae418980b104c50d862c88589072210541b042638b7a252424c8b2e82ab2bc458085c11305000e08185bd0b2216242e083f30c1a386c07a80030c22054404285d300d2012c13181550299098e02582ff01ea16f470d8793032a11dc571806504c61b7c30c86550bea18141838e788c0b01a417f80f512a20e9c4a38f1100f117d603485bd1c361e4c0ca83111f4a04c42fa426380fe180431182630091174e07a85bd1c36040c3c98007144a0eec70e81d1029a1e54035808505fe065403f80070b221704095802d003203e40ac86050d7a189c122825504ae02ac51183d705e21394106415185fe040c3c9819500fe16f42e082730ba6054412c80dd10f61c6c43e847707522b8c05b81d11ee9174e00385bd1c3a174c50c461185fe03d42de8e1b000e17042c98a29160601a423b814d0f0a08bc1388ac710f6096c524804b015601e4715864e800703d42de8e1b07e61e4c0ca80070b2216242e08a2715d22b5457a806900ca0f8c23b814d00060214025815580f208bc1c882710a1202ac20685608007001c51380690b7a386c57a80f500fe291c06e80b70be217cc36e86df0bd2180400181c3097a2bcc223844514f22bbc096802f1c29000e06e807f02d605541178003158a0252306c3f302061e4c0ca807f000e16f418e8611144a2b5456b8aad00d203c417f831301c61df44a88949074e0ea423b8947016e2b8c2f884a70dba12b4205860d036a05b40b78a61148a014c03c461187e616f4255849c8bf7001c5108759143112760328103063a1e4c0ca807f075e11cc24e82ff0b9e153423b8abd0626038c4a883a9016e17cc36f86010c46012412b8acf045e2c422a6c04b063a16f42c885c1029a25241898e17045e13ac55a8aab0a9a2afa2e7c04b0b7a16442e08b0308ee053470b822f15fa13ac5638b050a9b135c4b5449d811a0c745748aaf0b9a1b92239c5c104e6060c23982ff093a153423b8abd0eb2294a2a6c5bd129221ec1898259148112762de8ab114922c0c0b78477106111ce2de8ae9148e2abc57a816f062611dc41d43af800e16f45138a291442387417f849c86c314242b0426384aa3b9c755816b14da074e07e815282a3170413985bd1492294c23b887b158a08bc0a6c3190f29040e00381510186033c05e80d10312040c54f8a1f1526020c0328289003e3e7c554826303a6093c12983e5152228fc12a801b0082053404c80db1f622a3c0d08e2b14e2111c550414d800e287c1e083c315360e5c15b841e8207040c0038a3104622c32081c01f0c22040c0a880cf018616442c4814d06c2068c1d7826303a6094c0c1803108e601fc00385bd144a287451c8a211446286403282ed07ca01040b780db104e062c1d38820875f05442c4814d003e040c06880c90b220ebc1c88ef889f714b47a743a582de20621b0c589029a007c081836102a2033c061859103560e9412980310cda11ce2828e18874b) (ReplayFast.packedGroup 6 0x39dc058879304c6021c2de816901f2041c1518aad1556297417681cd008a084400989790c390a8e2de808702d2041c0cc87931cee02c414dc29b01c60c4c73a8255059604cc52f825714c50a6e0998a6484c739dc5398a7b14ea063c07183131cea095412b82cb14f10916041814b02ca39dc0038a29143a092c13f806303320c7478b8a21048a0c4c165825505fa39d2125c083033e3a440bb816b1d3a39dc00385bd145228747978a19143609fc0318199007e092c04a85eb0dbe17cc05b83e31c3628d2125c00704aa09641658a26801f3c2403387ab1506003c41642459cee001c5148a1d14420c4c1228133143509160038a271452281c2de85c11e9a041c50c82731cce09644438881034e21dc29782fb146901260228012803f000c02480870b7a067c0b4802d1eae00647488177029605942c9801f039238ac21e401f8462007a0a6c14d0f29040e0818a7e8393001c515401f800e28c4513852d003e28e2024c003009203bc0aa81aa820304043ca41ab80d2164c03c8265073610ea0aac04d010e16f44384101874e29fc0818100829b0e9c080410385da2b62080c24511ed02c6031806514ed01260a58165010e001c518801f147214b4513828f04a600b473381a70cc9000e00380030092287c1148a98809301240018f090b7a17040588101020608a41118271161a386c17f85bd15f62c4423b887b04ae2b22081c10105fe02c402480031e12001c081814d044228aa0a6c007145216f42e08a2304e20532095c1a10255040e00381c88203000c7848007144e08a457540b18006089c05840b583420352058c007044a28aa024c101063a000c78480070b8201245188b0115722bc40aa831305fe254413180b11666152c2be89528163012c78485c105320ffc2b382a3044609c2024c101063a000c78485c1009202c4081822304e2092c05a8ac115a6095c32b4103832a0c74784844b1d5a17045748af9155e0f9407183130afa2bdc2b787ad1ce102c60018101063a01240ca8f0908963ab42e08299001e0fcc2b3856d0162040c17f81ab0452088c3ca827105520ba4151829b06c22ac406e8a4086c3038c06d8a4885d30f841d48eb88553019c58542a381e216f404280ab081e128214dc0b70be21b742f4829b15622b1c524816f0082096c04a429b958a39ca0d5c5bd0b8201340258ee100a23cf41ee8831106a0e9c417410395d22abc4b28aef01c6019c73840b185320fcc2b3856d01e2003c0ca831d1e12112c756806d08e6023404280d503561e5423b85cd06d22af45938f9905fe0c4c071806712a218e41d38255128e3b9c2068ee280933c2400385bd144e28a451083af01620bfc024831305320ffc00789511292159c51783a7128e28dc20683d7128a0ddc51641018006001c080801f0006089c0038a39000e3c245138225063602d2080c2271461003e1fe8ec0800716f40808e1b0202000c54f808302062a9400785c51551003e14d8a9915262a5c1f98aa51d7e003c0038a1f01da01a43c985910b8208bc1328a91154e139c54d84d705460aa406e8a3f009601e41b08391019e3d1a154c1cd00ca39ec73984ef04ae0ba42b542a3952e0fcc2e0856d0552159c15182a1052e09c4442429b95262a5c5528ebf001e001c50f80ed00ca01a43c98311063208bc548829b147e012c715807915420e442228a9c85d30a5c54a410180062a4c0328a9f0106040c3c98a9702ca0c74547818f0626038c17481011f3e2aa404483e5016e17c436e86311cea3e4412a8549163e0942080ca9302ca040417ec3a90dc90406041810101c6063c0328e7085d3040c0018a930f262a5c54780e3153e020c0c78065154a3afc05b85f10dba18c47c8856d05522aa42b78aa6855301941f985670ac20a5c2778f7a84cb014470b410187fe16f42b68567019e12aa001c5bd0202386c0014245860a099205ac2ff09f5000e00185e3048a000c08180b51d66171457185910b1217042be8505167215bc27b8eb7060a25fa05ac0b51675091600185e302060c640808003048a3e9c1228eb30b2216242e0857d0a0a171459c856f09ee3d9c4bf429b84ba037473a4245800e16f42c885890b8228e45738b3b045e11dc2be850509ce2cf414d82ed151a0684122429b923e248c287891c848b001c51c80690261053612b887a8203000c0818793032a01fc18e82450186033c0808adf16022ccc55c80650626038c7c28b2f03522a1445982ed11c20bfc2ac854b15e23eec31c4101848a033c0618103063a000c2e08101092206a414d824f04a605440a68aad14162b0453982ed05521794182857d0a9623c20a6c2550f2a11e43c9819500fe053418980e311660ea417e852b05d2283453b82eb05510bf657382e980ca39d20a6c79508f22b5c5088b071eee0aa42f28e0f060a23940528555029a0bf2154c79508f20ba4459429b863a1e4c125829b155a2abc5608a7305da0efa14dc79508f2065403f831301c622cc1d4882d00c602dc2fb86bd0cb20a6c296852b141e2b5417682a8853706545738af905da3e92125c8391ed23d3a080c1030006040475942458206000c3c9819500fe16f41228adf16022ae418980e305363e1459784ab07be092a14dcb0115720c4c0038a3100d20c7414d8af102aa0bfc04280e50ce6098a122c103000616f41228a090201))) (q (q (ReplayFast.packedGroup 6 0x16842a9445788ae16be2cf85ae8dbf0ad418c46dd8106020429c87ed0ff61b5e26285368d9f01943378edb1d023b7c00481d28d9b0ca41c58e368d97015c05446c9833206540ce8cb48d8f0c9c1bf807386ca01cc03a46c5834603d433946bf807a03841c28074861f09fc18982d500820c3a35ec04b01511ae6149857907e61592359c54307b91ac606080bf0acd1abe0898160848f095c0e782468d5b034c20f46a7800e170a352c019025d1a86703841e8d3f11c4251469787e212a234ac26319ed1a2e755826b0b851a2619a83330b391a0674481d28cff17c43224679872601e2338c1dd05b119b625d81c6816b01ac05a466789861372332c0d30839198e2bd85c28cc314ec2e1465d85fe06540a9465987de196232dc3ef1c6d19661948e368caf138c2e1465580620d7a323c02d041918e60ee865083b7076c106463387fa0352123c27b1e1e091a1edce3109b90cbe07583d701550a6e0408257039e0a6a196c32f065a1672136c05504da0f6c055462f84da170a316c5f7095d189e07a841c8c4b0f142f88558801f0194007429b84f60a6a04cc07d0131188e0328e7a8c430194421418b81b6062a0d5c04d03550c8604183208c3b09f475845c980ce172230dc0811ebd185e13f8f908763020c1d8461580ce3cca309c06f0d8918461418ef68c1f001c70e407580c201d226ec5a109b9054e03f81528423019410842478102091a0acc07f02b10d96033836482af01fc0ab421780ca085a10ac06504290eb604183ac812f01f404b42d98b460b6216bc5a305ad0b6e2d182da89bf168426f44d98b42136226dc5a109b5183636b86888c171b5c35246098d9e1ab2303c6dd1e81181636e86708c03198c32345fb8cc618ba2fcc6630c1517de350869e8beb1a8434a45f38d421a2a2f8c6a10d0117be35086088bdb1b1c35c45eb8d8e19fa2f2c6c70d4d14ae378852a8bc71bc435945d38cba1afa2e8c65d0d61173e34b86ae8b9b1af430740138dbe004a2e5c6df0ccd16fe36f86128b0f1bb42df45598dd616fa2a9c6e90b7d153636685868a571b2c2c340138b96004a27dc2ff032a0a14187449d80ca154a11fc5a3047d126e2d28e5e891f0224723448d81ea3882057c085015d02ae04280aa8773022c1dc43bd81160ef210ec06d0439094e0448252849b0224126424f8112093a128c08904a112262de8488891716f424544878b7a123223cc5bd090d0dae037836a80f301a403c40a9810a02a2053c085014d02b604280ac825b01ac0964163810e058a0b0c08702c1059e043816688e716f4247436d80de0db21b7c06f06dd112e0038f2a877f16942d943bb866238ba1d7c0511c490eae0038a388753001c51a43a5800e28ca1b8c007145d0da60038a2c86c3001c51042fd800e287217dc00714350ba60038a188553001c50f42a3800e28da14dc621048d099e29f85c284c70684125c06b1d150916082812f80d604ba109c6c70c5905a61ec85c282cb170c29f82f1041904ae035812a82ab05540b7816d1811055661b81711911053613f80e306260a92098c06b034204c2081cebd0c45040625e8422816f068c25c81c2816312e40e2409b80de0dc204ac4b90093068c25440459c7212a2020c6970cb5007e32e8678800701040018b0c801f39e41208e9e8007003c001819f1d2205dc74e8083029639dc0208165003e0c64125879507520e9c0248f09089629fc0318199012a088c5628ac914ce292c02280dd0131025600f804115f50126001814b1cee01040b2801f0632003c125819f1d3a170408180b70299003e001801f00820724041814b02ca0c643ca83a900923c24111844b001e112c57d8ab30332018c07183131d5239d2007c0831cee29cc53d82630626003a024c003029639dc0208165003e0c643ca83a90392020c04380b102061e4c0808049012a033c0c4809b15f605545598e9501c60c4c73a88e1048204cc5314155800617047a680b784ca0f7204dce7714e629ec0718920812b39dc0a581650202055403480870b7a16542c885c11d2205a40168107030e0b8c07280a5041a13941a780788083007c0018e77000e026c5188b01150a08a4117879300c62b7c56682ed039a084430e86970bde02dc0cf8e9d1d2229440b5807d01ba09740208094816f000c00f809b000e28c41148adf045e2b340e687931cee2a1403182ed0422185c36e86311602052c0b2831d1572038c18988e1054a090412a82cb15e1026e0a581651cee021c2de85950b82020c1228069045208bc0588049033e3a740768e9102d209dc0b5817700320b2c172807904ce02dc04d8ac504260c440de80830b7a066414d8e7507be0f8c1d484a715c60bb4434429b8b22170427380dd148a295452182ed04ca21b426b8a4c842716240e382f901f711b42d9409b84ce170413b80b1010616f456b8a6514922b1c5748f77008a096c0e6821110d218741d386970bde026a05bc0b114ee29ec5458a75147a296456281cd01ba00fc04a85ed0bd61b3c36f86150c3618cc0f682130a1e0a9a024c31d1cee02c4041814b02ca1e4c3ca83a907560e9c13181990546033c14d8ab1155a2aac17686071f1a187434b85f90ba202dc06e877f01f6012214dc1990f2639dc05882a91e9a0a6a154c36102a20aa41898ac51ce90aa65248ac715d2096c02080988547) (ReplayFast.packedGroup 6 0xbc439982c509160494382811905ae18f434283a30f0a117c0948429089e318c63384771419122e39982c50b3e02140438309037a1e2470986d30c7e269c16b416585ee02441788165061a167c39889ab12910c0672c8e1282cb0bc412a82f7012227844a38085002e00a40438965062e0c0424582410ca60bfc4f2895d0442059450580930f95194e120877289170c5c0138017024a095404280890052122c398811917fe325c049825d0ec20594647448b804e005c09280850112021c245814f14121bec5ff825d0ca51bee1d181190e79194e37d8c8f05da0884649448b985232c469882ed04ba34a41108d248603021404480870e061bfc164848b0e1e0c046148d310ca609747298f4a8917117c094870f0172022c044808719ce339405b848b19d211dc3854965804e005c1788125128e2594381897f141e1c3e120870e941f009c00b81250112283c0948c62941f031c06180b90116005c04483a30e16283c0948cb8941f04cc09f814119ca2da4673847700f233a423384a292ff0224043870f048232c463881331a352596013801705e204944a38085010e25fc4b28a0d141e304c0998c2292cb0bc41d18027002e04944bf824112c9283e12c825b02e634741158d18941b02140438bf704b2096c639822b18dd282e60982ed184d28260428089188605c464b4a0783ba3d2a4f2c085010e096c12b8c2a92ff02244bf89e502de05c464049e592fe02140448bff02da30c24f0c08b000525964b2870e937b06f40c149b3874e11ea4d5c085010e269e08b8184932731745fa816f18bd1bee63182ff18b902463ce80910df61c540a787df8fbe0e8e045808707451bee3bd82c9010a021c17887530b46061408b86408613021404381828123021404380910e2a1bec185872d06120214044808712ba20241208c2904ba34c24aec0850112021c6128d2504b2349a37dc2f10ea61dec16481e904563d2c31e831d1e4606f418086fb0e5a090440446fb810a0224139853d12b90e8e215848686170214044808704de0c2618b818281230244184816b010a009c00b8089010e0bc4092875302322fdc637825b18e10c260b58085004e005c044808704560bc4092875302322fdc639825918e102463bd830906161cb4042808913261cb40b586fb0622022c042807b004e005c0448087045607ec13981250ea6150c08c88090fa22fdc63c8c7301220e8c73a4993856a09ba2ebc5530bae15c24aec0c7017225742a1842092bb0214044895c930714f4139497f810a02240438c291a3605cc6384979861a0c143ad46c787c21b1a4b7c5dd0a6515d62a985d70ae925960a787dc92bb0ad41394953898a146c26d495183f609d24a4c2c70c81251e01380c3025916ae2cf85aa924312543c248f780ae02aa477c5a30bfd07960f281e70b39239607b842091c30a240ce8ede916703740718b4487a70f4c2e1488787fa0dba41cc04f00f1201628f851b1385200628a85190a2226f23f6cdf91b3e13fc6f447e38a36137c70485ac8fb3131426e47c7981604f45fa415388ee0eb207fc19301fe054a009c0130bc11ef612c82a6854b073c12d8f5c820709ec15281031eb91eb61f484f506c904360d2810d025917e61fa85f88efb17d437c876d8a96171a135c26b0e8b03a40554725814a061a386ce030b8d1bae26184da8d2717dc37c462b856a0c7a2c2c2f70b75120e0fd82e088ff041c0b0417582ea120c37587ec82eb11fc0ba808300fa17c42fa877d0c9e10ec41c87c689071614402847f0c561f6403f80830b661624214849909061a4c2f688010b851bc62cb84e488ff18ac3ec807f01061bc43f1849508fe1a4430684291c9a1db2378c58508d22012376c1b309611ba6215864e8dcb10ac21d46838bda1b92315c5bd0b8618ac3d686ed0fda1f1c2d086f08cf711a4421462b8cf617ac2f188010dd117e6198836a82eb05d42fc858d087517e62c285b3100905d60ba85f90e4a150c2e18585100a16242d945f98f7a05d419e811706ae1fb42fc87450b0a201417a85ba8bf301f404081eb04c218ac729860b05b2160c26e4175867a01f404187c70f7a0f2434185f90bd6045c03f807d02ea1c340908745110b168c2a9487d81d602aa43dc5b30b16139a43cc2c510e3180432847bd90e21ef243bc59909d51bc62ee86f090e3210c3ec843d084e1df434884990c1a117422781290ed916162d7858508b61ef22c2c5850b5e1154041807d088210f419e834d0efa1f1c34985eb0791210e215843c90730cf41e44825885610fa400c083010214e44128800906b0824172482f86ae10fa3fdc2bf0af91eb604180810a7e14e43e388010ff61bb43d68534905b0d44220479384060b9a36ec5530bda14da2f7c35709d5161636e87d9022e167c03f808300fa1b8437385590d1a394c2f7848102ea16143c9870c8dbb167c40c882d1002177436e482d8b3e020c04086e10bc620963fd85358a9614d240cc5bd0b851f5e0de831a8f5b178c33d47ab8d3612ba3cac4cd006511fe24a847e8efb01fc041842708561df23c9c12105ae1d123c6c11f087d1e0e26684cb00651dfe21584788efb12043ec477182420b923acc6d51c011ca61a8843a8b571b8c2d5471b858e0c02378c53f0ff61b5c3f646ed810601f41e346eb8b42156236bc08301021b5a374c7ed0dcb)) (q (ReplayFast.packedGroup 6 0xbec50f84bb00de359c035806f0272342a51cc0cd01760f5451c841e943f01bc6f383871bd91f9e22d82fb0fce12ec037806b00d228f450f8a4f06f62dc409d8b8e949f287c037806917c201ac034844916f1287e05d8373019a107c50f806900de2f741b985c317da28e41bb8bd4949b005443e8a3f8a7a170a51ec2fb00de01a451e8a3f17ba2f541bb8bec947f28f41bac06f00d20dd45e9838117c10dd6034837506f62f6251ec2fb0fce287c51ac3d50b85287e06680c91d891f9e037806917d62f7c1bd8bf085f7116c17d806f00d21f9c25b8bdf17e20ddc21c8bd68fcf116c3f38379070a01bc25b8dec8fcf0bec22d843900d612dc25e8d030272357222dca3d08b5142e5e783771789116e22d87e706fe142a3f3c0cd019212a450f47e1870a37a222dca3d0fc20334064806f08b6379c51f843a8fc328d417d8a130fce2934037843906ae1f8428f8de908b728d4509845b0fcd29361b980cd0176107217dc2fb00d201bc5ae8ca5019a03246538387194612dc25442fb80d20bec1b98a4d06fe0df46558cad096e2842526c06916c20dcc5268a130f6e11bc5af4a4d80d201ac5aa8449096e2d7a51ac4ad146a0dcc5084a4b8992139a0c5c07f031528767cb86188c5b18b42e3450b86fa28746fb45078a16162c2834a4999e604e46a64a458cc608e2521ca431a4205c461a4a4382e605b46174a418272356a4b2c06f00d625946604a3d86e628f251fc42b094528f6509846e9473009400a853b0a720d7a51bc0cd004a01ca51ac0cd019201a42de84a7075128ce395874f03d61fda518c6d30c7e1942517ca2f16b22cfc0b78b56945f28bc5a2817116f928be0b9816d1685137e0f584de80e714ec1dc4005802200140394a2d8272359a391c2c50e4528ae29c84e4942f01ac0348a16945315042e14a278252343a512c1391ac5288e29786ea942728745094a2180da01ac0348bb119b604e46a347b788b211743db4a1d819a03242544a13943a0bdc5098a2100d6343c50f80c90176071c09c8d6a9443284c5108a23143e01ac06480bb038e05146634a2385ee2872510ca13027a287e037806b00d22fac5bb844917bd28765098a1c884b15442124a1d819a03240358a1d143e04f42548cfa943f033406484a91b99287606680c900d212a45e64a1b979604ec5b64a13819a03242548a12942f285450b8b5b00d601a450cc13316d9285e0358a1500d22e2a50aca15027204fc6324a15990604d465e4a1380d20ea42358a11941a170a507c1391aa9283606680bb084614ec20e4a0996ee28245ca4a0b85ee071a504c13316c127965e68cfb026a327a4f0c3cf0b8526f64d58da31b2e13d46d249ab935637b427b8dee935713e427f8dfa8e1b1c3434c462d8c5a1be24d3c015004614fc2a1820c9307168c7314807900e39324bfc7b703661e7a4b2c135190d25760948cb7199213e4660495380de01ac0348cf5178e04e46a748778a82082443b82e090e3132428448078d0a1a622e4c5c903a51fd60e6828b03a51f9602580e500f11f4e1fe836a8f97034406081c68f7f030405f856a8f3311dc0ac4611867216722e9c0bb01720cac02d8032842f0a0c10b455b822204b2150c0830a5a074431181d30c22187c15085d30ab51e2e1ae805909d51dde0c381071cc91d9e0358ec68ec711ac32744d9898a1362399c4950e66160429886b50b8d1cce24a877d0e651d860c1818100a602aa3a6c4c909c91d2604985530bd60f2a3a1c2cf023a0b92399c49508f50d562a484c70a610d161a2835500651cc602b80ae8ae70c6414e85728df736ec5e883791b891aa62d18a068ca7131426d852f90e21aa2239c47305d511d604280890a82082413a4473810a022415a81fb04dd0c2e0fd82e685d70c2c329879d0e4202443ab89470f32167c06380c50116022404385ff0de61e5c2b3854b19fe36bc6e58d390b8e14bc175849108ea109c23987848d031a0403a46538616024439885b5018e03142d2865309421e3c37d87970ad615546e9473188d202442dd430b861a0c2a391c4c71c191c86048871d857e0c6238bc5a50b691bee24c84970fa5194e06380c30116021c2c684a908e50c2e18586530ece021404386fb0e06060c0c281ad0242124c39884590b461bf672e84b08df7053c3b38471018e030c04384a308fa124c2fa8aa30ab10c2e04886530df61c0c0a7830b0e31194e1d187628617022404386531a650c060a7847c8593153c47786d282cb320c63a816f180502464a382f70122059418082c90e320c2c37d84570e450c2e1d1872105e21c5c04386fd061604640a7812918b91b6e16b86010db6153a164c2b50e66167c042808904e609bc2a081e90e3a1ddc3fa880705921314178874d1e96190c31e86010bca14ac36d84db09ba109c709851f067a1f943df873d88ce10ea38ec1e905e2380436986a30c7e3d2c3a489530e851c3e2f286428603059417b8091010a022438e87330f320c0436985ad0a360ad43c5870583fe09ba180c1650e3a0bdc048875706021c1431f870e8e67021404482b913051c3e17887330e170b1408c82d68dff0b1416b430b804e005c17881248603167c37d830b0f1207a4245811705be1ccc162830105b1122e04280870309059617b8091128e059424587568df7021404389bc8917022c01380170112) (ReplayFast.packedGroup 6 0xfb47c94a738b1e16642814a71889a303231cc2c50b4618e22e7c5cf0cdd29be24b85c694db130c7054795858a14aa1adc4ed09ce0d6c3ca4a6b8e1e0b6a534c1b306e9299e2ac85f714cb125c2574a3183d60b14518854e94c707ac26182c50a5e1372530c1eb058a1942308c3370c21297e0f5873894bb154c2f68a5494b307ac16d4a578e82143252ac4c70aaa14c243cc8790b0d1c9e393824c949b01540544a4186620fd41dc4a39879a0fb421d842d08563cea51bc45d139128b61f68422944701e411a4a1187da3cea506c1b11079282e237843c93df146c28e89c88f1b0d643c649c5820e04924e1c59f0b42235a4e0c0070f811e7e003879e929300b4017825301a63cea37ac0cf01a21bd23d5c68f0f55238615b82768fe7168c4a4474186721fca393c28f0e4d079e0f387408deb094c0188f3a8903120437a48b3869e1d32442c307114d201607a84228fe70cac27247f187f2159a3e6c4c90f8915c636185708e670ad439947c98aa2171a3e2c5a50a051ade35b8e5305b51e662a5855513851e4e0948cfe8ea3152c2aa89ee8e47168c391471b819e071a0f1c71b03c63d2a3a5c2b504ed1d1e34f89c68e830764273473f833e035239dc1e905b51cd600387348e73077416d473783fe13b2399c1ff04ed1c9e14b857c8dd70e3c28346dd8b42131436e46d78a1e288a032c06511c106ae07881aa8dab152c39946cd832e1e6230dc5111009185e142861a8c2b038c30b43b187c20ec2143c2870c291aee07088b28d07143c37543c985e21e4a0eac07f0b7a020c54f8e43153a020454a8f091526075455485910b120f222fdc5bd02ce00bc74780d11e76000a2eec01d0a1b0fb41dc43c989fe14340ba43c787f61b3219fc33f0792020c03e83c70bd62212130c1eb04c114d608b82da89031b542d643c98b46020c04083c90a7214fc3e487cd0bba14d21e4c4810b461f1429d87f30fe217741e444818b4617ec24085430d0517ee040807d03d609842fd85a30b0d12062d184810e4d1a0e24087c8867f0cfc34187408903177436b433f810601f429f87470e720cfc35d85f1078d0cfe19f874b0793020c0408534867f020c03e853b0a721d1c39c87410dae1aec2f885f507920cfc39b84810e7e1d446fe873a8ea31d1c29c87410dae1aec2f8808300fa14ec39c83c9067e1cdc19e86b70daa10ac21d845508d6153c3a846838e8e1a0c36b49bf8b4a3982240c07f01060cf4233843b084e10ac240873a9373036404b8f6100e925962cc8508900303842e440ad81d602b23dbc25702991af61fc82970ac9172600285c8842f074410b46a78a3a145c29089f88d3f15442a589c08af7132428145638a1e147428d89c48ac326fc40089b881cb039435e448f8856122222dc1a708fd0bf626880328543077c24741d78342039c768405f83ae0872021c56101a6158a003c06b0086017c00382a106fa0dfc68842a180d601a45ba837b16f1001e003805f06e601ac03482fd1421001e02f8043000e0a841bf84bd00d604fc66442a180d601a402f82fd0086170c1b98a391459017e021805f06e6116c34f804306fe0de42bd805f096e0a8234fc05f00860dcc34f845b88b611ba34fc57b00be010c03484b7089a2f5c1bb8bf08af70dcc51c850b944a170a22dc44d14250e0e2e38e050a9d0dd672e84b486e312dc34f42a1889a377a02fc05f0892010a02fc00700be045c220405f86e601a41d2845a80870e0c1b9804300de01a41b88a410b85010e003805f022e2594021405f808604fc003404380be01a4037806b16e2001c150804285f7163421e42a180d201bc0358b71097612f45ef844717b906462cb843e81330d5c378843e80bf01a40378007178e01a4037806b16e20dcc06480bb0f6e2f74237813314162e3a021c133171d001e1b9806f00d20bec52b80070086283452c8a548087001c52b837500de01a4021805f097a2e3a02fc06900be12f45c6405f80d20ddc25e8b968087001c52b806f00d2010c2858bc680871a9c0038a5705f601bc0348a5d17a62f84037806906e20dcc0218b4d149a170a021c06900de0dc40c8837301b6010c2e180cb00de01a4011805f0af614f42bb8a37177e09345f18bdb04fa2ee41f584f70541017e06680cb017601bc034805f0046107c1e08543079e09345ed8bb907c60a0c04c825904b62efc1158ba0949b033405d83d9149a107a52ec2fb14ae001c52cc44d145b01ac0348b6f06ee2de2353c00714ae01bc0368069175a2eac1bb8bb2800f1a9c003838514b20dd41b9806f00d6342c5168a41897a2832003c00706e628440378a5714b20dd40358d01097a290252dc5390e9929661bf837905f6295c035844d1a09295e1ba843900d2295c17d806b089a2d541bf8c6a94af0dcc51c8a56943f04e4643437586e60dd4003838306f20dfc1be8a1e87070dd4003837300de170c51c838286eb01bc034837517ba0e941b98bed06ee116c5ea437586e601a41ba8a3914ae0dec15185c294af01bc0348a5586e2170a512c0cd004a1f9e7aa80028fc31134688445b9472170a1c1c3831bb20e1c6ed438387061f8217dc7e708b60bec5124a5383a2188a51ec1391a2128961be837f06f2001c1b98a1f8b8628e46ee445b88b60bec3f38a1f00de01ac25d8a3d144a341a527c2831ddd28f63f3838708b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c21e416388e2058a635c13918d532761af802f02490aa62fd82a899270bcc2dd4c898712196262ec0bd01a2107a556c3ed1559188e00c862296af06a476946cf98ba04e45ab4103839e095c081429b98022fec14d8bfe8c4700bc1af432d806200bc168832c87eb3b4c09780bd003201e2198c3f50662026a008c4f70fea187c2e8852480171b3c1b2800b0022188a641c5390ff5127e24f83ed08f1320602e820c98f30bd41018ac905c115ce2a885728d8737fc21d46a3857e2b042be84ed07e615ac3df8299046a01441cb80788ae71a0c35186c30ae531d615c831c98e701745964c7189fe13dc6e1480184fa2002540c061150131be1cd80f1096e2c5243cc1e910f131a61768d8a88af115c3d8474d86a215043a64c67826a04fc6634a0f99f6283c5e64c63819a032c29e85648f371d9422b879a958f284c24b87648f371d945638779061a1e6a629c1290ef1314609a8133172d31361ca843e8027004c03a4c478a7a0ae42be4abb815209da3c3c35114551d963b2830d0f0d271e037806d0a0d270e29c83510e991ace05286b28e6f14e455d465f8a821cda2f7c53f0bdd07de2a081f6861f168c4e14243831e0c3a007c243001d0c562ff86e70cbe394c4e3831498870adc0fd823a987f07fc5254c37809a01e2618c467097d30be07a8f429857046436d4b3580ae016c0bf4b338a722ccc1018b349667308c5994c29810a022c1ee4beb9bee379c1bf8bea984f16342c78114984714e4724835709c92cd672484e6966714e46118b330afa157459a8b1096672ccc52ac53908122c442e18a551ea92cce29c8c231665309629c835d1575308e29c8c23184a292a611c53918463096116822b0392170a611c2b305820afc29c84ed09ce0d74266821d05f201e411b4c13821a28625ecc0c309512f560de818697a71e7c0038bb1860e1d725d5c42b085e399238dc0bf0e352d7e0cf8e6484bf090412f4b5d88b2223a50cca15171628645ad4b4594ea000a5a1c34b085a10fa59ec53909cd2cee6d68db304b23142596c08b16592ce659c8da9189a096c6bc4b399672095c12e8c46967330fc12c8d7490c70c1c1828862915b057c4564b37851e093a59aca5507712b5605e8ad496672c1c598c7bf0af92cbe5128183030e021c592810700b6000c596c32b00652cae5948c8b16be04e46344b29964e2dd409f8cc4964f04cc09a8b9296372c6c4304b25806200b42de8e6501a21f9a4eec499092e277251ecd6d147a2fb258bc15b0302068408a44318862057c58b8b23958a121a58bc47909120ee40af8e32960f2c5c2be4905960e2412590c30511c52c7e24b8976963b04442ce4b1b916a090446e4b19859a0b3c019432f80ae0cba58bc3f308392c561f8841c9623000c2e1495585320872482c955061a24120f3c1e704a52c366ff8033023610f2585cdb30626354a583c307060a23ca084c109021616724c5ce570b8d22b621884889137226c18688ac890312042e3490188ba262a348c59b087511ee21483a709322be4348847a91b304a448045118a22146c46c471f800e1c7a582c34708752c0e6e6844d1b7d2c06194836c95ff144c5014af989322be257ec12919f12bee30282e095f310a47254af7885214aa579c89703d6237a2b8c6a30ae12bbe179831a93c7144c4f140fb8b4a03ea576c11708792b9e2d086fc85b3168416c42fd899e0bf2561c4d115851f661a3843e88fb2b9c23e452f8a5e1f62575c5a103d61b9c305c60b1ca60b6c32881170b06137626e843e8c0b07c410080328bd318142f44ae98a8a170a343c2d70d0e113a4f1c9bf13c52b9e0a5818095cb11641ba4ae385ea16da26ec33d09b92b862a5870d8e1a12c2259c49709652b7e2d085fe95bb13142994adb85ee0c6a329c1eb0ca517f631f85fc8c6701bc3194ad7874e0f1236bc2c50dad2ad655a848695ab034420e4ad3822204ba403c807095d2b3e068842094d3167c5344575840613a214fc54b053e15d2566cabf00ae0612565c42909263932564c58f0b692b1e24b8a12958b0fdc1dc4ac384321422560c53914952afe0c0818501ce02aa55ec05104692aee10284ec957302e406384228f831cd400382c90f812ade67c8bcb026a327255ac3f709511df61d3877c8b57117c2d54ab3863608ac18e4ab18172030c0e38308955f0b1432047ab874e1eaa508ca1107b92ab619583b88dab0e9c36a4aab844216d23d5c4930f5637f2259c1b309652aa624b86ef8dde171a553cdc91b720f0c6294aa58b1a10cc2d94a9d8a961b847018a9c8c4b0e9c312473b822e1cea551c5090a0a2a861fe8e36916714fc4594a9f8a9629ba3bec42909321df423d4a9d8932171a54dc53f06ae1d3254cc11905b52a5e1ab8351083529962ac85f708aa29924fdc4971c21271e12e82da8d0f18fc34349bb8dc215447018a6e8d2318343484521938e146c29089ba938f27ec28f89c6952b0d5c549c53f09c90b660f582d88c83168c3204a918abe141c148857c8d6b125c35a463983d618e2542c4550b5d14d631f853485b31b9c729860b05b22a1426e4a8f8656016c1af4a8d899a07cc2734a8b8a72295a0fbc4cd03ee139a543ca6b0fb11d662cf87590dcd2a1619e8117087d2a0e2158a7f80ba29ee02c843e94ab14e43a046b594aa1ad453bc5550b8d08f611e827494eb) (ReplayFast.packedGroup 6 0xc221e5c203158103fe0f480fe86130d5c614415588ce20b2015c4670879003601586d31c020032015c5d5001b00343ef800d00561c540aa830908e62ac2184c00d00561c54184800d02aa1e743a985a3018e030c05c81c70796179c14e82b50e5a154c109825f0b9a0afc2f784208bcf003401587150f3a1d4c16385a3010a02242f3826f091607a408b86708bcf030c05c815505d6071a1e5c00d101100ae0068809001a05543f481b1018602e40b581c3079602140448087074e1f440158d1b0bce1e74120872d0a8625422f3c16b004e005c0438753024a046463643cb8116021c691802b829e1e72006c00d018e00ac04d800d018e00ac24d8e368317096c12c8c9082ab0034063802b170238dc07d809a818b168473f400d801a11cc0aa80c50f010556006847312f101ee01b8529197217442f3402981260f2a006c00d17020eb403d80290186009c09680b9002e021c09281c100e2055409a813f195d05563678c6c818b0c1433a407b82aa00a618483ad018e03140618027005204b431485b30b4a062c10e856b095601ec36483050f4619ac3d446c98186031c25587850f1e19ae24c89aa8c53030c7904155875a030c05c81c1018e031406180b902aa1d9c1d186c908d618a40458135027e319c6618cc108ee19aa364c07102862ca20aac017004e04940aa86c90e06030c0428027010e30cc09e812d1325055600b8027024a022c04280870e0e1c640aa86c906fe1c8423587a08e4303140428029035e2fe406c80370d8e13bc27c821d18fd1c1e00b8027024a1b24381c707060e1c0a364c0c3004e0bdc0968a148cd70dfc3da4629818e030c1d18469094501ee06380c50112021c2d2856b00f6365c6bf8da51a5e0bfc27a878e80f70314063856b00f612643ed407b8116022403d8c770c5236642268cde8c53021c27a852d1a5a11dc3ee45ef8a7e2ae41a78c2880f701ec27b84f51af901ee6d884f91b0100fe27c8be2801b003401f84c900f63404175407b8d9218a201fc00d0cd61c8406380c50ad601ec01f85ee8e4302143ab85410e66340411887208eaf08b411880c501720bac161853909ce1c862c585b50c511c665218c2c8e0b2d243828b4704ae2d2a382c25904b62e72366c87909cd19ae335800c80f70314063856b0052087403d8d308d93031c06287cd0cee14e42b3407b89f201ea33bc4c90b4a14245558a4a8cd719ac182866b0ceb0c1c3ab466b8cd61e04335830d0eb519ae04280890e0a0baa314c7b30cd61dea1d6c0911699003600683ad0ef618a41188b708cd70c0c3ce4629875a1fe42d08085011218a4137879d03d207ec50387528c531dec3ce82eb06061eca30bc58f12c90eb600b80b900f211ac72f858d072e10ea193c12918c10a9612b8c00850b2fec26b8c048317022c043858d090d055e1cd807881ff0adc137400d801a00fc38c408f818a031c2b5407b818a031c2b580c5005208740458baf011201ec5da84f50ff900fe01f8773061a1e5a01fc947018a00a410e80c7011215ac01f807b09f21dbc186878e80f72e9c2968bb4807f0314014821d01162dcc5d78c7705da1dba006c71900ce022c042807b0056005c04480871702251c5db86c9007e2d945a08b6916ee2dcc23b83e7064e00341d883ad16f60f041e188d516de0e541af400d850a11dc17f86770cea007c3148ea504921b340ab808f001a185a01fc5a50e2e13bc04280270112021c2268b5317062eec17f8285007e19ac77a8e99054a03fc5d1816b02e238b45b0403f81162f9c19383e1010e2e0c0428b5300ce031c06180b90056005c1b2844906e60ddc5f58bd706be0f04360843908462d84390803f038e062c5ca4bb78b4a2e6c25b85b29737031c5ec4b8197021dec04883070f652e063bd8b71860e1ecc5a6c6df05d52d265a48b9b04ba2eda38ccbdb0e32021c5c0808917720bfc3ce47198b4a16d417a871909de021c5c080891772005c0148bad03a2293c30c8ef5169a2e8410682550c2d2d360448bb903a2021c5c08085169a096c30b47198186009c0968b7101122ee4042822504422efc1378ba104ae04a438c4bdb97b6031c06280290ad60874698cbe309ee2eb25edc0c3004e04b45b881290edd235606380c5077e15aa2f7c0891772022c5ed8be30a5a20243e687fc86b714fc1ad4581806200bc16844dd884e160426e419186ae06442f748d381da20e2288c51111a6145446a4d29890a38a2693c5830ca134960de84be9a3f083c11a46cb81d60f5c365485b90b6143c42f4d1d85e21c7268cc2f70dbd3416084803288b7121c22d84788cab006c32a4d0183fe15042734cf786ae10ea677c06100c6019c5b84ce980aa21f261fc7e70656000a4d9c05b087518de21489b282e7150461f416d82e618dc0b64ce78a7e13b2672c50f0849331e0448297185d05ce0b9816c929f253c18688fe9973036403a4c8b852e094a643c3ef06dd31ee63b8d9b1bc613fc6fa4c7798ee364c27a8d9c98ef13e427b8de4985b30b46034c33981631ec0b78c8a985b321c0b78c7682db30cc0b68c2c8c6f05c468f45cd8ff21cb40f58752836b06d42e68636943732e450d4b6b96d6051409c8cee96d72dac09d8bc29973051409c8cf8996f00b40924cb586961512556c3cd155932c60848124994b07941264b5582762d522adc4b70352)) (q (ReplayFast.packedGroup 6 0x30441418bf5054a301c1ff8a7081f30a946038283089a2fd2020c0f9070200b40ac80410327094c5ff415985062fd4010802700160eba07cc381029630440588bfd05062fd40c982a5180e073c07c802f01a60a5c5ff82ed05fe0744020815907c211c479d8c08829702c45fe828317ea052c600838105da0a120a5c14b01a60a9460380b117fa0a0c5fa819301f2002c1478bff05fe0bb42268449050e303460586191d320dc40ac414b82960a0c5fa8129050b0a9460383e905062fd40c981cf00fe02c45fe84ff0c41052e1528c0705062fd401080270016035c06a83f114e102c601680b102960e046008243852208720a5c0b102960a0c5fa819300fe0a9460381cf048630446018229181e2cfc27a8ea2848702c4016895482970a94603802d07d2255460840b18296303a020c2a5180e0a0c5fa807f032603e40e7844918161134606806305aa01047b58e990cba0bfc27d816b04860c440588bf88297052c152828317ea0084013800b06ca0a6414283af87be0e4e12a80d4850b0a0c152814b06ca0a6414284ef05062fd40c9807f054a301c0e78c0304523a8c59f4365984e29cc2818597022900460088bfc85570a0c5fa8027001603dc79382ed17f90a961f7802f1c6e00d61418bf5006a2cfc1c787c680030004310403580120e4c01a8bf884230a945fe41d18c063cc40e882ed04210a1601080270016035c7a1428380163b4a12ac0f501e208c65fc8139167d073e11881cf18220a0415541cf87e608c413c8021004e00b400580d504a62ffc13d8c0104aa073c3d1425585821592118cbfd00420a2c608800b07e60a0a0f6c79d01aa2cfc07983ae834b0a4c7a14089803a01e201ac13b1815002e0058c010112173c59f400b981e022459f800917f206945fe818904fa038c01a837307360e446058c0709f2002c1f38c0d035211245fa4035817a06945fe827d181e022459f80cf04ca01e441c82850036007401a8bfb039a08c40e986190b7e07b412a8257049a2ffa118c4ef09f238646034089981e022406f8bf903422fd40d18c0d089a301c0708c0101a202f4118836518220e3c25e85790845022604481a517fa062425c8c0709f20dfc144800a897306945fe8089031212e460480830a4a08c4608860717ea2a8432cc02f025d181e14482ed0c4213bc4434525871e0d92280c1e504a502260448c0d07ce301c1f18c09097314941b240898352068c04441a5831206945fc80090342067c0d18b3f0f8e2fdc606823100fe304460182250442303c6008bfb01c209fc28041a58972062409c823106ca037c5fa8c11180606940d48221044a2fdc6068c0f17f6300413f807f0a0300ec2808c0706fe0f9c54045018a02148e1c78c8687d70f3456a438181c603845fc8009167d02d614080b486cb302c3e3814503422fe2118c3650462303a1b2c3eb0c3e30340d487c6846308c45fe838106ca2fd21c0c28b031206845fc80df0a4619d2118c06103120e041468bf5034a06845fb8bf900fe037c3038c030c6208c230fc3e907ca301c6048525871e0eea291c37306fe0e146038659180912e60088b3e870300441c043af82722fe21c0cb3f06cb04e45fc81a30b8a3032155cc01054b08946014231844a300418980b58ade0aaa044c7d117f1013e60283230a49002600480118452300a004cc0f01da2ff4008800918160ebc05a8c070726022471a883917fe007401a8bfb050a074402740b58012302c25c8c0d075e30140088bfd181e003403484f906ee0c8c1f383650cde3a045278bff052e02d45fa81a1185d02d60048c0b097229c2004cc0f0462301c008800d01da01a405a80cf08920022118c391046102d61f986c5016a2fd42238c0c84632ff4008808917fe0744607826501da20e403c8bfb050a007401a804f8fa613bc52786190b7e300c0f68231054900461328c0f17fa304460287db009e302c1c086810021013e60887db181e2ff427b804f17f60a1400887f506e6187c2e884bd0a4616a4237404f809e38aa3edcc0f0ade1e3a008cbfb050a00421fec373070a0dac1948c0481130ff4076806901120a5c06a80b503462fd4606844718160e4c71a801d1541073e0e780f1167d073e0e781e90a02301c60784ef01ae030401d837f00ea1b1c2f08c0901ee16fc600825703da0a1419583cd07711f4609c8bf48f6b04b40878b1c8f6704e43b347a9889a1d9a3d1cc0304422fea3d0c68117f51e7603480ef01a91e5e0c7827f0c0d0a0e13e828318023e745ff44b9947603b425c8c6f0736198470f41b589f2303a0cdc19b032e06d45fa478f9802173e1188c02854f095c153452589ea301414283770f5a173c29247858776301a3bdc08114a51dce0068c0e8ceb13dc00086748d0308bc60140099da62fd2000c00100121a021fdc1a307f61dbe25d84a88ecf04b45fa475b8442300a3abc1891da506d60868bf6829b05340b6c313031e06d20b2c16d02c91d4e39988fd061a2532399c307060a23aa396c94f060e0c14476472190c6203238ac05f04751c1e6a98b8b027a32f2381c8fb061a252a369c13d0286051462f46cf8d9e096c12b8c1a8d9f305c12c8cce8d9329245e2467585163e3a338cadf0d3519ae182830711d118a60788c368bcf0c1c59042db93160b6a2eac05100f1173615f823a8843048424543098a7e) (ReplayFast.packedGroup 6 0x292c110887085570fc405e84a8854b0a544688459095e1a6c34e860d114e39342bf85fe808b068c0224111820a044421e4295854a0aac22a8294855711a415242a78b4a13245258aab15450a9644288bf0b0a1d6446e429d88be2bf214dc4690b090a5e2d286c0852b16bc46e429186ae296a0b6c0e302d90a3e1478a030aaa2812147c54b0aa22802145cd5919fe04e45e8428789a2094a142c54b0ae21362141c4bd0c4d023604686cf18310a0609482ee84fb04a40a3427b94d61a0a12acd4519ae04e45d4424985ea33e2123c4690b7508c608c8aae842f0c3443f42158b46154c2c385e50c02349c26d416d82da1852108c2bd063d081e09c813b16a107b60ac84d31ca2006c09241d1898615320b3c34f19cd05860b08167034e11e2046c08d0d9e333412e8ce0839f1a2471b41cd820e060a0a9c3e302a506d602c80550309069629e881881cf1e0c10480648153039c02980a8833b2b2417141478232051c2fe86fe83371254386400980121a9c0cd851f0a3227da0cdc6a713fe13543538afe833314f40fe88e0832713a42cc82e4831b0d6421f41758a8609da0acc02f003a04920a5c3ed07a23e4a081c85f0232237a080c49713ad03e624b89da81af2adc06b8c6502862db206bc13d026e2d6a059c24106c636aa058ca1b0e0d02561628c2a80eb0d3422040658a8213aa031cc4d0879013e103812305c900ee07580a6806b27742e3401f809a19e2008c2930af20b0a005c3d10bba21f2004c5610c36158c4e5400185062fd412a804f0076301c037800100222ff413e8009167e0e04030800b07de007c607800d01aa0a5c5ff8081012a3b7c3bd8f2d09de1afc2528c04803f00ec603806500c63024041801f0076301c01a84ef190d007e027800100222ff413e8381003e002c07c862080cb0fbc005819d031e30343b78bf8806b00ec01a8c0680c700ec60383310022002c0048b3f003e0194375806280cb00ec3c2404f80122cfc14187c705062fd41ef803b180e01bc0048b3f0016187c608804f181a0f8c604838f1d7617e409c855f02022fe2027c28317ea00ec603800907f608c201dc01f0016013c059812d0075013e0048b3f00020e040088bfd04fa06d40278c0e807700040088bfd04fa002459f838117ea00ec2778c0f009e0c841f38c09181a08c425d844902b2302c0c280b680772fd4000801117fa09f41c0803b182213fc1f481750252188201dcbf5000200445fe827d00122cfc0058c0f07e613e41bf8175064218746048c0d046212ec01d8bff149e3a6c2ef86bf0f8e30141ca83cd083900ee66386bd004a1eec2068ac4802300ec14a8bff05323044000838100122cfc607856f0eb62fec12380110a5a18d46048f2d155a1afc602403b80da002c75d8c0900ca00ec603406580da002c1f78064807701b4005803b181a0fc4032c77301a900ee0368c0f0002002459f800b001a03541f98c1109ea0a040cd8320802309ec153400180023002007c3cd083d000660782110002003400584f709f2304460382930c6500060008009167e01ac00f800b0f8e1ecc6018bf9062e3c82000c00f1822002459f800b00ea00ec5fe8507051600447ca8bff01ae02045278f3100ca0a0c5fa87c703320bb430f800080cb002459f8385070e301460583c70c3e0194606403b801a002459f800b1e4e040c603821f17f602c401d410385220034005861280eb01d4108403b80122cfc01d801f00161b1c60483f70f52303203ac00f1822002459f800b051600447ca8bff01ae293c74d85df00ea301c1f4804e80eb002459f83fd00122cfc03a803d050630143e3832907160daa008c28b001a002459f800b01a60f7c008804f0c26301a027c37f0b91004600480d6801f0034005804080131e3c3408c0f001e3044006806901e2002c02783ef01aa2fec0088c0f0ade09e40048bf909ee07340e98f310c6a1852007cc0f001a01a4078800b009e0fbc06a8381053a00245fc801f05320a5c5fe8bff06261a045fd829b0206003c07cc2ed0ecd013e0788c0f001a00245fc80690016301c07c804f18220fcc06a8299052e2ff45ff8a4f1e6218d43db87a0809f301c607856f0d02099402740f981e2303c0068069001613e427a8bfd18220a647a140df866610fa06bcb3f01630a0c06f8bf9070230040058c03062e3c843e3409583321d5c5fa4063825a1f1a020c0f70349007e01782a5180e01045fb801f07be0f9c1f0814b1819007e00f8bfd01f230341528c0705062fd400584491816018c1c080d71802034c25b82ab05260a3c2518c1117fe13fc10b8a1d0325018e1528c0705062fd42248c0b01f23034010802700c606345fc86c501a60252031c2a5180e0a0c5fa801f17fa0bb403180b1036a073c00f862117f9018e07c8c0d00822fdc01780d300c6020c0a5cc09090a3cea031c01f17fa0a0c5fa8063039e3b7c798814b18220a5c24e8bfe82970a9460381cf09fe085200fc0f9181a052c14a8bff0532304404081cf052230041c0828317ea018c0cc8249003e064c069800b0955064e0208bf7054a301c2388485076230220acc3f71a51052e07c8c0d05062fd4010802700160fc41c940d78042009c00580d70ce502c60168081032501060a58c0101622ff41418bf505da01020a5c14b18220a0c5fa8021004e002c14981ed0296))) (q (q (ReplayFast.packedGroup 6 0x1c30240d5800e0d6a066c0070689032e00386c48193001c06a4033800e00ca05dc0071bfd02560f5821480df0bc415a81fb061608ec785831e80db02bc3988053087d01ae0038afa80d32d7c0c34025833e05dc0e04021800e02940ba82af05761c940c284050ac9001e064800705ee0082011c50f0ae5008600385bb0b5a001a00ac4550b09001e00a800700de01a42fe839c802b001c0648023056a0afc5128351069a2ba2003c0c90042289405d8025037a170c00a800700d604842ee826d05cd01ae3e0801588be2702003c0c905e21cd4003875d058a270401182b50e3e289401080250b8606f400a8a310db61ee408b853f04d6061a012c023019a032415f84f2804301ac0118015004201b4092879b004a1cbc22f82c8804b001c22f8025012a119c384409588be02542fe873480d70054010806d024a02ec01180c9056a029c035872b0e261d3c08c800101261f3c06589c102ce1de45198326819728944d385c280db005406482f10176008c15a80a700de01ac03480070eb21cac3898779138204a467a8b6d183a00dc24280930bc21f3c2e5834d19e60c8c1a04025819201ac03480d7062e2caa011c0230ef21e6c037806908c601b411a81e9004a0e741a887f70956033406584151016172428a40258bfa118a011c463095617f43cd840b082a01bc034839d067a01b411a81e90042005401183511902142c01285cf024a210c21e829d05da318c5368c7b0f861f541d387ee8b9f1e4406445bf8c7e1c2a28ac8030dae1d3a231c79b138212ac22f80070e6a1d7400380c90252118c18e44ab819201b403482f10471112609084490ee1009606680250a860ee2172c44905c9118e06481ad037a051c384445782520b1434344498b3610f21c1cb89197604f46a542fb8e0a2ce409e808c847f1b0423482fa81930e0c5428bd3047e0e0c22b80c9017601bc036806b0892118c2338765038e06cc4ae877888c72f4c2df8382889316fc40143cb815605fa11fc383089208fc2d689c0847f0e0c2df8449047e118c036806f0a0e033406587f705f20f2c2b3446395be1bcc231876500da01bc283854714dd118e224838308da115c183877888932f4c036806f0a0e151c1c184550a9e1b447018a6f08ce1d921c1c3830b9e112422b83070ed50e0e2248515070610545e943838892001c06480bb00de01b40358765038e180c4e084ab0f76118c2838cc51ac6151c22683828c071d9422480cd00de01b4012840d0c06141c1dc8579019202ec0e387650892001c22b81b308b201bc0348a211726358c6b48d4b07c22002301c4571006118c5344515800e0efc3dd84150f351126224800708ae1e6c20a8bb08893180c22b8449060e1da2224c0cb09de03342b4860700da01ac28a86130892337427f8d168c2701bc036806b00d22f8409e8d0c8c0f115c28783070ee9180e037806917a60d441ce459f82421102176c7ff0fc61faa14ec5970b1a01bc036850882eb02940ba423f8b3e0bb45e9806b0bfa0a74035806901ae045c3978f51047e1d522cfcbd30b3e17f6233879a8b3f167c3bc80bb00d601a4058806f025233d467c8445094633ea2fccc6919f10bb65e980c9017601ac03482ed038e0704233812101ad0bb65e9859f08ae01ac03480b1142e119c0908765036632f4629806b0eca06cc65e8069016211544a9806d04aa0bb42a786d90bee1c042268e108bbb048421f859b05c516fe236879a8b5b11a43cd459f97a6388c563451580de01b43f6448188de02c222bc4570902167c2d687b10a9e1b4470185bf0902167c2d687b10a2a1e9c2cf856d0b9f033406585c98ace271a28ac56d019a032c03584ef0aa214542b485c9089a345a2e4c06f1be1171e2268d128b7f1f242e785c68b5b15b43cf80cd019601bc03680fb08da1e9c2b485511bd6368427c8df8890312042df87b08903167c22a879f00de01a4240851b0b911206037806b0b5a1b447018481088a111c68544818b3e12043e485cf8a8e271c3d345bf8b3e11542b6879f019a032c037806901f61e9c2b485bf0a1e17261ce83510f4916fe2a8806f00d637c42248d168b3f1ebc22b84150f3d115e3b284971426115a2bfc9b70a3a27d204cc53f013115c62c6846b0e51148629089fd13de28122b2c0870e7d158e24c884e8ac3119c220454d9bfe10fa296c449088e36d208ac597022914964c38305135d147e09e8d6e84db09b40c345198ea227c227dc0bd01a2108a026c069009a34120c5c18b000113ce07b842289d7117c22c89b687ef069c1fb8e67005e3d5226dc42f0249009e013812489b3136427941fd83de07f401944d9860a0c3440d44d3860e0c1444c4115822a0bf225ccc8d18a233221b2c365133606bc42944ab800e25fa251c1a30cd9127629c86a287f700b41fd4283871e0a0a24ac5431031004607b8010890b00dc65c40a982fa02a2218c39b0c510ffe2c48591008614242de8e43000501ce03985c287fb14744f143fb803210c21f4c0e10d8d0f7e09b8b2681bf0ca406f428387de0a0a1e3c71504710ec62cf85a3119d0ebe02c8e5a87270164019820d06961b0a007c3ed001d0e0608f811b05f90dc61948ea086cb06c40d9883e854b1d8c2c68e5e852b0a54468849705490c8624983010d1e1a6c22c8e10862715442eb42ff857a06ec18f42d58b4a) (ReplayFast.packedGroup 6 0x1086280826e85e70b8411b82cd043901be23b8be880d712e409f8c6a802b005403782f300d61772037c5cb085a005403782f1084204842904207983e081c61c442d8b3e0052037c0150aea106c216806f0b960bcc035406f992610b400a8b3302421124037843c8b9700542ba846e885b005417885dc8657198c11d401585e20052076cc5116f101be2c9842d00ba19841af4015802a1abc15e80ed063d01ae2da85bb0b1e10e4171401580de01ac17082e705d6165416681230b8611d400a83470cea17342a2406b9a3a01aa059c499139901ae037801500ba0bac059806f05d6005402e85cb03e201ac23a854506562c422e5c43905c60bac2ca82150b9632d42e1401580de005421d82eb0d11005600a84bd06351c1e1a3841a802b1c7400a44eb9c72189a0c6cc87079e0cea00ac015031907e622e84ea816707e41a58474802b11bc2d483110166005230bc7990e8d11d610a8474844f089c30b47019b1604f466b46fb8df613dc27c8dc48df7361c27a8d90807f00fc5d684f517690a2e1458c7104a900fe27b803e8de302fc06781c2899f133c28387f106751bae1f784f28db70fc425f46af907201e409182e68b9710e4290c3470db5063620d8ab900d71a2421d843d068e04740c6806a86cb28d420d40b386ca02cc1b289bf008603cc34f82f30d4e33fc5778e39008a374c1b7814f889a3712079c913061a257a059c2f30b7602cc4df804305e626fc5778e3906de16d42c782e105c6234c21c814e816701bc4df82f315de0c6471c80f305620dbc0e1824f034202ca268c599099e134423ac60705c502ce059812919c633d41b18474816723c449d80b310e511d67678890877304a449b4249921e143c486414f8a961bea07cc129125d013e24c80f8802b092402782f1002a0ee422c89f312821a9c094814e8773005423a82f10de1053e42e89850772279c0a78cb305ca06e418d447585e2005442e89410d4e04a423389f30362125c3754015802a0bcc38b846b0d5e1a9c0218cf91ba2154478e41939b8a364427c8dd4809f09240278a3708aa324a027c24908ea0bc40c9804f1b9d064e0c98520809f013c29089410d4e172a027c85d009e22540c98b130b8614fc4e88093015a3152378c9410d4e2bf2375ccbd008a33ea357c2f30d4e2bf449f46839c72201223ac2f30e2e0bcc3538365063606b40228e3908ea2c3c1b78a7d089a2c22027c8770872013a23ac37512560c344ba436585e6091a124c9ad04920d9422c899a86cb0d94124845501f6236408882f500863c5467f4365920209261b2846911b20444124436586ca31e44d143658b42266c1b2837483e70d440f942e58d5e1a0a104c4290d7d013e23a8209009e20d45a1835d042907d62b0828903ea0b9236dc18d05c51b662158b23091d06be0d780648daf047c08d83268da3045c50546cf8482155456e46c79a223b4c12283f5034232ac5f6813f1ad90f2e769810d048a02f40d083ca8d8b04bc769810f162d039e1ab8ce680cb21040d98854809f1d0c07380650b32013a356c6ad035e28344cb433386da0ccc21d418d8b360632340c4210d01035610280d4894703d425143fb805e0fea102c4cb04091b0e21687d8862b168c18a401380c2004a0e8c5a103a1038e0718796829b038c0a646bf8b461e52039cf5500e5039e23a80e68d7b317476946ad907a06cc42846a7848a04bc16782e2855b377c6f6837917e109d613b8275055a094a351cc8b0a0d1a76144873c8d1f181c0e082e6831b0b34303818d04291a26178859b085e10b4035428986a60d0c30380bb005507360de81cd17a9074e14481d28aeb0bc43eb40cd8b320b3416780cd0ae909a61348744893f0e546924111822204ba1e4ced303420c6a1dcc4670dca1ba4215849f07920d0c1dc466f8a7e19ba2b3c00d0b1a2b0c05d419987e6159a050c0a10331027604e81988d0f006c0f78aba82031264080468185e21a02341c47f05c51a0609085dd05c619e61a98343042919ce56a82ae84e319cc13843c988b6210a0c9c00d03260f24734867586960b3430344cd865e2f52102c3491525064e101819283e7119c39e84cd085a10bc10281f30065133627485970875064e00684e90326132c26686068ce72934139466f86ae1bc467b466d88261014064465d9ca2042231fc34304d918ce24c89d48c4307b46584211883a189c108445b8856116a30fc40708320322303c1230c0d12a625481a7090d18764d9843c8c37017455e4619873e1dfa302c42b0c09073e1f781ce8c270e9c52e4607823a00ca302c5bd1506076a2f3c7590bcd180e05281828bcf2454186896084a3179c47a85e7061a25120f2c1e504a1001e31180068bfb245422f85af122909f60d8845904f9173e046813d0e09172e0948cfc8b9302ec21e45ad817e1ab22b9c0bf0532288a2b2c2c70ca501a603481848a9b11bc2204515865a0d7a285cb6b1a9512ae11b823301de01e2231c581039d0ebe6ab8bcf027233f218bc2bd062d06fe0df80c8800f001c2a643a1800e159208ac00702290e4e00383ae83fb001c0fe4381800e0e021adc0070725039e00380e685fb001c17e4345800e3aea1a0c00718e501060038040864f001c3c14317800e0e82176c0070d850aee0038cc6855f001c617429d800e2cb2136c007161908560038b188383)) (q (ReplayFast.packedGroup 6 0x53c67f459f845616ea2ccc4970c59165619283c302a617a404b4581825216022c7c373190d16061b98c871a1604c412283f51ace329c09f8be08aeb228c28788a883cb1554554406b873a235a000c06b0002079200dc01b196d149e3ac85268ae71d644a1457188e21282296c78708dd148622287e083f31e1c0fc4217842e21d20d7cd95088e3362033c06701060f8476f406580ca06c40d7899c80d3210c21e8441085e01a2280c381087d13ce5e484df979a11dc5bf42f9803e0be226dc13b027a2e5a241c48306ee0e145c744d19452133e2c88d00896307ac25844c383d6199a231c4631c6d12e62d187388963007c45544ab88ce01d20dac62f0369129e2968cf1088a33b21efcb2b0da6129c1ef814116cd129e3698b5516b1120e6ad837f171912063e5862686df1f2c402436d817e1992044c36f06da030404440df81be0db223aca4902720de467a4473856a07fc0ba43e7805a006410643559b0e0f9c6c6420b86a20b8c27241f783ee00cc10580d4848727f4121835488bf384442f444984b6369a216c497095e1a4c3e4418b841a320453d40ab8156106a000c0010316097464b40df82b2037a210c119101d031606288968827056436143db911e06c440743b3823e0d4c21f41fb823e07ea16ec10d05ba03321d6c5a113750e7646f850f11b500ee01d83dc819b10ac06641a7834e1a5a1b3c0cf01a215aa176c63f05d90cee32784db00e90ce61ea83d7165e170a15dc2bb188d0cd62c485c28663130c35f432b80b2191c09241bf875a06fc18e430b887a187464e843a85eb15c472f42f1852615ca0edc01f03b50bae38784de85d303c458342e78b021842172c13519810b8e2cb86d7087d0b860de876085bb06a424741bf837206fa167c4bd1aad0b3612883630e5903260d380c8809f04042a8804e856311644fd42a9817a2b3a144c075157202ea134c45f16b9090e4e789df074e27f20dac1b5157d015602a8268822b166408a42279da6068463a42239a86335409c8ba4814f03dc20e406980d2029c56642158b42398a101c54912dd08062d083da83f70d4c41241f19422014c01d41e58316323a053c057014d07063358702833b27244d883a71369063678486a2824710ac031411d8b1a10fa076c219046901ae04681350e09013603580ed16c5007e00f804d05ea01da077ced3143102ae51683dc814f02ac034404d814e01340ce40ab815602f4732404d82420132063c0bf018215a2061c011047102e611d8243046d013602680c70172007c0f882010b76047417180c3017603ba08ec59b05ba10f2077c607068610ea063c04d05c202e400f858f15c61a4433c80c3801a16ac48240b9809a11ac05340af8252250a026c04d003e16ec03b404d809a11a4053c01f00ef1d64482404d803e013405c86af0746251c06380c3038a129c507897912421e22026c077090616540fd859b0b1e0bac166830b003e0714303804d0b6e089a026c0770616120c16686070872120c2ca81fb0b36163c1758c430b32013411d4077803e071405385bb00ee0b9c17182010b3616541678215160a02bc09781f9044501de053801f038a047403b8f3f1cda03ba03bc123023a01dc053801f038a18a40f2820303e2070405d8b050319080e314832a831b2b54077c12d0161029e05380ef05c5029e0c6820100ee080c0578413014d080e21c818d03e2080423a80bb00ee007c0e2862903ca198c23786610b6a169456a858b078e321c172833b01a603347c941e585520d84174816f09b1063617080ef8b1e16d42374077866203bc0f8820108ea01dc00f81c50cb202c203bc0ef03e2080400f81c503ca2864077820303e2080423a80bb087201dc2c4858b043e170c0c68544843f1694237407781de0b7400f820303e2080412880bb03d201dc3a9872d0562130c144407789a201da0f2c65908e903be00f8759038a0b9c17081230b3616542c782cd03ca0bc419a86af01de02fc10f87e5003e16e40fc8b391616222219ac24501610bc6178833181e21aba178c2e1059a1d0c34782e705c208ec2cd84390b32013620d86eb009a13ca175c6af0fca03bc05f842085631cb428987528513168477e422385c6163c2cd8a190d5e08b411180bf161617e46528b3b10c9089e017812f0901087e10e84aa818b143c4494035818a013a00fc01f006a07c4239801505121a2439e4035803e0054720859b059a0eb434e401f85e200d400f81fb002a0b8c175859b0cf210fa0ccc75913b900d6178871d0069033655a8488806b0bc418c80350d02005201ac01f08e600d417881f1040211d2062c4970202143c3194035803e08b423982dd002a1a241a180350b0a03141ce4035803e005423584730d120b7406282f108aa080c01a40c586ce0cc419a85a70006167201ac343043e0ac411684cf0b4e031422d8ab3035a1d641478034818b0ce403bc1c90b39007e68e801e809b0ecc19d401f85e2007c18c403593ba00d437986f915be17dc25889ec803f0bc4239801505c219e42cd843b002a0bc4170858f0b6a11cc0cc86a705ce19e42ca8599059a01341138077019a166c00f833b073e010c3ac828f085a03144f686b513f1089e1b3822683330bc42e682f1033208ea179c3f311c9066617882b105e60b8416682cf08e600543478367033229ca216c7931281) (ReplayFast.packedGroup 6 0x143c1dc40af822e007c0358119006a1d64057812380120a0c2db801f00d60c3c09182c5026205044ff826b0056158423381bd084e0be406b838d03a233d42ed84f905dd09ae57289f4828316dc00f806b058a143c0a089ed08b2007c035817b096905062db80090262007c187802b0ac2119c0de842705f2035c1c68e0d09e233d2091c9370b6e143c4a14035803e01ac08c8117028204cc09f8759001206b413585b7050609fc01a810d030100d6004812300120e6c01a427f887a11045698b7519f208a413f4035894200d45bb428390b62162135c26b0ac109fe5ba8cdb071a13e4683426b88ce04441328b7484c312ac004425f8a3616da12acb990a3e332a09accbf171a04d4642423d8b42161c10086011a4d08e63ac88748467152c49c40e183620382109c459100d00e601c8440841b29ac2614189890606220fac46703e9082e2de85b8821f043c097408581ea02120fbc75911bd039e144843c81bb168c55440d583c6035407988e30d5207a424e825081ab078c2fe80dd03ee241c06a80e683ef078c06e85fd0b460f04488820d12120fec0fb80e790ce24442a5856d11c6090412889bf05ee010c18c8b371b5d03762fe820b1222152c07389070ada168c106890912221bbc24880dd0efe13042638a4109d2243c3e6835d05e21fc2106c6130daa243c14b890a8417168c40e86e71ca607a454c41f78ebe34040ff81730a82197c193890f1222015c11e81f681cf168c3738e5301321cec07341e3921a0c344ac41d98bd62b5a0ebce5f0b1228fa0cac045061a22820b8c5390415037637086ef0bc6124430c8530808f07ac26282c704823d2c0f1852f0c86011c10985ed04c2097c299853701ba05c41e1828d07ca065477541b5897a0dba0cfc36b1602132c5154045808a1d644bb41498b4a16d41df853914b60b541c58329054d011600f88b1008a0bdc0e04045829207040cf80450635067e0a481c1063606dc34b41498b7623a409482d308aa11ac4ab81b510661c2c08c81470c8a067c0d685d9048a10e40ac81490cb611d20dac1b512d212640728cfa836b0b74247877f19f60eec0e085c5029e0fe418c831b05260cda0cfc8e9025231945ab810d193e123c24c8968811b21fc0468197825223ca0c9c7590b6d06266b38d5f06f22e5a0c2cacb115505f6467884f0e162492085c10b10e905ee477869a82f3168c2ac4169885612244128a831389055e1a8815508ce016401c4153827e0b920a1cc3b186a113460a413786fe0e146eb40b38ac6223404980b2825721fc1828888823b0764393407f81060f8403f410b896224da07ec24515a610fa072c24515a61b12071c01f1151038622c849715c1036654a835706120b8a05bc053020e05ec092409780620074106406b8a2201aa025c10d16ae012a002c00518e2064a042c4bb162901fe30a80e30c6101c625484a080c311c479d404b95a61222009c471076d00160388d4500262ea40ab80711a8a0d2425e8005038602dc0d08d8d19ae012c1c7844d1b0d012e0388d45069212f400281c315b213ec01bc66115a900160b580711a8a12f40028c4100262ea401b80d915b2012c0bb8d2b08723614522806106e60e3c2428d8f0472361c2ef85e1064619a478287ad012e36441e082f280c300146208013175200dc06c83491c3e108c6c683ed04a9012e0388d4500260d3c5d4401380e235141328013073610c425e854d023a16d2009c0711a8a004c25d8d8d1b16012c6c580711a8a0d243148079192a006409b812a80970e442228d86802709940098c950c520e446c380711a8a362c3728e1b088a363201cc125021610ea009c11700e235146c5813719ae389c002810d0309001600283d90805001602580711a8a01840be8c9506922b640728ba9028600e46c582831b0e001420e841b07da0fcc3318d891b22363c6c184f507d10016072800500aa08da002c0711a8a01840be8c9501ca2ea40a18d8b0506361c1ca8d850646363c1b9813519ae2d5c1aa81791a56065c0d0803900fe03f40428d8301c2004c540800504f20abc37d40e580e23514030817d0fca09941cd8440809701c46a2806102fa32540bc8ad9097a05a42e18d8b036a050c5d4804b04d608ca030c0711a8a0d240728ba900c2070c25e8d8b0e02050c64a80a90816075a030c0e5175201843658d8500e2351456c8189033e068c0d08d2b1b1a335c03f8135192a1a2c0548d8307820f44070827f1b120c941f1897d02a503963f2804b01ca0e6c00f833a832f065c5ab8d8c83af014c0be81d7002a38fa201cad90b850d3e64a81350262335a0abcd8b0e02050c1318c94825704ac66b407180e22ea40ab8cd7027604cc6c584311929055e0388ba9048a32540a08d8b069204bc00c815684ab16546c4407180e206b409f8c95048a09521a4c0f101ee08e219bc1bb0741080e0218dd4835306a434b41f7898e080a06ac1f70c06021c392810703fe03520fbc1f7069e0d2435984bd066e10ea1a7c1f70a82100c3f385c283ef133c23987cb069e08140fb434f81ea0d3a0fbc4cf0bde07dc23987cb1e7611cc3e580491159133e2678a3e8b731bd4733434f8d660d3c211420b84162cca2dbc981061a24f223ec4930ab21bf42fa81ad08f9160e2d1896f0b0619022d5c3cd076e003c20d86550c46174c33d414f9ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x5ee0dd815903aa05ec48d41d5860e06ee0a388f91076007c11888b8833f0ec4371415990620c0c4104153860e3e0a0a3c759003e05642c284690942007c0a3849702a6067c44f4153828e125c2508153023220840cfc12905ee0f2467d4153892e0a34057858508aa05ec41081290dfe18f4342845306c6054a0bdc17b0561051e2c28455003e0654423891b0252051c0d68ada82a726fc4254149803e22ea09dc3730a4d03ce287825e81ab154449a40af815e179c14d8250815f179c05789bf015e03544c480f303c616842f38a65077d03ce06a801f116e168c47a80af027621e452540d5860e242c0d9890b003e075424b826b15cd02be057890f061a256a057c251002a02bc2f3858508aa11a40ca80d5002210b407940d58bce09442c28015015e11a40ca81e301d20eb407940af84a2179c2d1813b01d202bc0f180d51cc2162c36640af81e6168c057831282870abc557413b84a2050c07985e705ee26fc09d891100861a7c0a9413b829215b42f3813b137e185a09dc5e705ee15b400a85e70276075438b804302a504ee09d801509aa06ec44e86df033e219c124856483770c3409d419f937e179a09dc5e7027626fc0a1819f0a7e078c057895a833f050c07985e7137e0bdc34f80430dbe00542a284d503aa054e1e48792827704ec0a4c0f3028703a42f3413b8ada179c17b89bf0c2e080a06dc2f90475029e3428649058a082409482ef09fa114204fc5171bd1022e6f98df708ee34fa03fc1bb1c9e027c3bb407b85260c7202ac31d0636024418b40118022295434b82f501a2052402a82050fce099a02aca550a7210740538b30807f00fc09d403b888a171a008c5390076022c0088055072a13b202ac03b09a214e4008840d00aa0dcc06d808b0b5213542b6822b045a16d42c58a2b07162f1c6e1807b189d004600885bd04ce07cc008c1430a72052464380db151a00ec159821d01160b0415f84d114aa309403c801100fe0914769809915a901fe0c781010516343411584ed0872013403f8153143d063e5ef8d09027235920a1c03b057e0b040a1822b0b6a162c52a87cb152a10720a1ca550a7213b43e583570839036e29c80db1c922cf206dc5390076022c11585b50b1628ac1ca803b02920afc166408b8b3e21ea03fc03f02022822033cb9502662dda01dc067007614e41c7857d07e6322452d819e807714e401d87410a1a00ec04583cd0a722a3400f84d1184a02ec03e843e8077019c23585390cee01fc39b84e50afa134452a808f0f7e0b8c01d8b0680ff019c29c83950afa0fcc52a835706da15aa033c5390afa0fcc2688a550ada21ec1df85850b6616ec117858d0b1628ac19784a5023a0d9c3df856b155a3b4c0e3827900fe07e42d484d506e6098429486090c6a019c0a18615094d019e29486090c6a01ec0338b8717121aec3de40678c6a063c30a80db1782019c5df407f8a720efc2d9858b145612942dd887b045e15f41b38ed319de29543df8585038e2ab4268832f0b5213542b68207147a082c1b9807b17862e4c5f2807f17b9082e29c857d077e29543df85b30b1a07e667b8b0683e72a2c3bf41f184e21a1c64541d581aa2272074c2f70e39015602a80e911ee13b20d1c53909ce295411682e8833b2744445824112cd060e0e280b082fb2dac1c140418082141a0b4c01f02b30ec42c3860102f9055e12c825d1ae504ee5d98be109fe2fca064c3f1019104de42f854b10b9011e2d18a5e804f009c02340cb822e12e2059c8c7102e024c430406d84aa04ec0a28b7a80b31bc40654017802e10e4270822f0cae02cc0fc83a4802f055c16f801b002e016405d843b026e01b20abca55045e02cc32b413785be056452a81571536088432d850707e61ac420f40b3844205a2036c2df03fe006c00b80590176060c03681f314aa04940838159045e07a408b84550872037c36c83bd033a16bc2db80b30a2e225c50289e913a6217c1d38093026e2d3a059c11703d20b7c0c1845508720164092810702b21b640ff85af002e07cc06f822f14aa067425b801b017601b41568043051e02cc62d419d81e616bc2db89c9033a23142a484c70d6e14c20c1c2df002e006c02c80bb19ee12f4115831d05f105a62c4859107fe1d64282828f075501f61ab853f09da0364102816903e1009e03e82a7004d020e23382ec8103060c24781a3019901f61658027010601f404085bd03aa0b4c523820b14a10b4e0ea8b250b7a029416982530006034c7c942d383aa39dc041808114f22bc47c583f715e90b2e041807d0102009c0ea82cb0aae291a013c01f004d0abe08b823e8417252410542a78bf60752146c46b0b09009e19f85c2802f005c01340ab814a02aa13bcf6d04ed0a2649b830d12f5098651e84db04c106de0db831c85071084430427f8eb2225a098c13116ae12fa087cad3021e1672135c45d08b2242a130cb79028a3322113c12f044e00641e5424385d629820e8c12906c611742c78d07048a328a0a0c3d50835048e785843e815f143c28980f280d70be411b403584de3c2411a40098012045c00f806b02321d641418035015e048c00f830f04d60604086856108ce09941ef41238b6e143c00f830f02462b944f64123803e16dc287830f00120984015842b0aa617b412140af822e007c03581190eb216dc01a8123015e) (ReplayFast.packedGroup 6 0x82e008852c840f00e4057851d152a07fa0d7c16702bb0c340ae4157840e055c62282571895055e0ab8448807700ec10581af1a19082e27a8520807700ec68684471bd506be0d7844709ee37a20c4c189015d082661b843e82630b1c162813082d305740b3830302d1081e6b98c3d04b235da102cf73143107c634686368333065c0f58198834b187c599407f80fe06940f88015147e000c53a83ed08261f9a0f8c07f0a7a106462382b9081a07c20afc15f0045080e1838305026107fe3ac828881031d6404040ab8eb202aa0cec759033902ce3ac80b283f71d6458f41f98eb20a0a046c7590119042e3ac810a82571d6409541f38eb2085a062c759018907b63ac839c83cf1d6457941e38eb215fa0edc7590a49040e3ac810283ab1d6414741d18eb21c420ddc759133d06863ac89ae833f1d6448c41998eb2222a0cbc759118d06163ac89d283071d64422417b8eb2217a0bac759101d05a63ac88c282cf1d6445a415d8eb222aa0acc759111d054e3ac89f482a31d64497414d8eb2259a0a5c75910fd04de3ac898682631d6447941018eb220da07dc75910c103e63ac881681cb1d6441440758eb201d2070c513015d03662158022819b209401140b78a02167203fc07f147d029e23c80228147123c011407f80fe0ad40ba85bd168901fe2de80030146052c15a81b7063a000c2de85c1013209dc13981511292034c1a08f93057601fa051c5bd007229d204cc2b50f21001e016800680eb2504186898480a736e46db84771a69012e0be82fb029a358c660813d171d00f60f5820c80730a943ac801f081a014c025853f007a0d3421d80750072165c3c5404b881a014c45985b70096008c01e840b016e115404c8857125e1c2c21480a70c79026622a840d00a6012c011803d081602dc2498167095e02640f485350d3501f617c818280a7012c011803d081602dc1878413069a014c2a18a1113ba01f40518455067502de0ca8817064222d2029c053016e0a0c08c8639105102de09884b88103065440b8301116900f620580d9069a00f421f842708821154025802303321d640408213126e168423e4081808a0c34497403d81b21d641a6803d0242012c0cc830f0942045c07e802301022a242e1403d869a04840258199061e128408b80fd00460dcc3ac8289010233ec681803d045e334c26b8d14807b05ac1e08b771a0600f44dc83d9184102060cb80f90dce1fcc306818480fb1b9c2ff860d0d361bcc080807d1c222be4414407d8eda27ca029c8d7126e27b413e885880971034029804b11660d3441286e908ce1154215849508b60e7c3ac807d0b42020400f8aeb01f502ae379869b14de0ac409b408187b60dd4447407d93fe27f44f680e110b1014e3ac890500a605741a68825080205dc02a40538dd2119c040404b809603642d3801f092a181403b834d104a046c0fd86e908ce10ac1d185bd08020e6c040815d0d2e0c5c3bf8235076a0784019404b8b4e007c3748467069a20941d185bd0826006c029804b0cbe150c32e80ab03fa1d2c17c80b880970d342d3801f104a006c21585bd009619740f682d10b39012e1a686e908ce169c029840d003e209408b845500960e8c0b3853f00fa07a405580590d2e12442d780cf03ce0392029c01f104a16f402980b70c42033432f8e6c82632abc0854081885602041e884868203117c4fa40fb852a235c58d86dc81cb010c14780e505b62c6a072cbbd1a9204e467540ab87ba0e6c51c409f834205fa027ca7f03b5008e0a98fab009e008c1e080fb013e03a420d404f8536027a011c09f0b0a11a40114047866a3982011c09f008e04c406c89bf05ee0bfc0bd804f1c0e05a40118923061a25c2011c0fb015e027c1fe8043002a05640118425123e0c344b64023808e03944ec81010a92008c67f81eb0155013e07d80470b261e34250804300f20ea402783aa82f739842c4866082b3056444f416992d60c3448e4131922e0c344b140fb813e0bd404f817b08da16140a980fb02d223e40988129082a054c4c889950aa2143c0218d1682f7027c14684a102a6027c023898d11f2125c22c812908d60394687416982a6027c146898e82b30c3445741478a2e02ba06fc461015d02ae094886881070ecc041407f815613ec03f409f8eb225cc1868924808f1d640b48047033e05640a3801f008e22e408c80df1102027c057817b02d203ec4c881eb04f610544ca4047803e0c1c0dd8047113d06ee183809f02d202bc17a891c808f056408c80df008e21a20acc14702b220ea06fc16901be05ec04f80af082a213407d884b0aa206ec424850f0b42175a06fc01f028e037c0ea88b8837711b42a081ff10f5067e04f80af028e0bd44c740df82321fcc55788e6813f027c3ac80df033e04643f98972833f007c04f88cf08ca067c2a740df813e213c00f84650592205204fc0df0376212c0f1837308ba321c1b181d11092004404f884c83a3037c0dd884b06c6144c2c088208377078c1df40df837605ec0f18373003e0a5c06f8307123e11741b18de90a2e144c4918a55123906ee0bd81bb0232078c0a382971322074447c41e388d205ea0ddc01f08ba05ec44f812908d204440dd8a55077e232446585131a2106ee00f88cd003e227c094845d06e616cc36385a50a2e232a0bdc01f037605ec0eac307113d)) (q (ReplayFast.packedGroup 6 0x20403486cb00fa007c004833d1912159c00b8a5503fe0c3c3118655053a01d40b0818d01aa08c200bc0091912159c04080690d9601f400f833d15aa0db434b801703fe0c3c3118655053a029c129807501ab131400f80d501fe080200bc07d00d200242648ac100ee2b540068c8303460fcc115820b1da6084400b83de810301a400f800906ae0f34202840f03fe0c3c03a84c51912159c03880a70ab21b842fa808102622bda06dc1c505f202c421c8a188143141c2bc861a80d301f40a38051001201a46448075001a028402e801f025616342cb85030af2036a034c0a100ae047c1ac8bd508de01a20a3c00d02e201f400f8009028e086c10c80bb02d616240a4834700ea28fc197818b049a04ac15f822704ca1e4410f82fb03e504ae0b881ff098a05a409882d9025505ae0048147043201f400f800d0292053e5568003065905260b8835f04da103c23741479912002428383f30abe15dc7a385c280fb0d4401c807d00120d4c1c48567003e0c3c0ff8407082a0cf407080f3955a050a070c07501ab1314100855303b2066203ec397056e01fc06d841500fe00241a983890ace0d0c1ca8397001a07f40f782ed00c6041403e406d8b42154c11e85eb032e03ec01480f8807b059413d4009807a064c004833d01aa01b41a881ff01e6054c070807f040606ea070c01f032a0564531815081bb04c432840d5807a01b41a880dd03fd01b601e828306ae002454b8ad5001a0db40d2404b81be166201ec009067a01b40258aa501aa0e54070858501ba397c2c483071332007c0ca8a3f00c600f4441414380e2029a070c04b01aa0e542c280e081c7048403140e180221d4a06ac04b002203a43a980e10e59012e00480d5152e16ac27d806d00961294071858505ee10cc76986970086029c2148499042614640a740e38096002454b80d501c60c1c03640e3935203844d240d5801201b40258039072a161415486971da60c1c4ce8459092e289a036c04b0012035454b89350096035407185a3001224b403680e1072a1614259890281ab03a4004806d01aa00440a188fd092e116437686991c0629dc4994143801201b406a80dd8b42116453340d5954a004419e892701c20e5472f8589003e065451f843d10d600f608b803c80db012c00489291276125c008893101d2116447f86710dd9012e004804b00da1684287892904662aa2036c04b0ada002403683511262249c06a801f01ba15d2036c04b0ada00240a3841b06ae24c2025c56d0012012c0a3825109f6106c1ab806d0872099476989eb092e1a5c4f2830705ee2682036c251028e161418389a0809700241ca835100da012a088c117018b036421e406d8ada1614036854b060e3c52036c50f0b420c1c2c28aa91331012e2c281490b460c1c4cb89bb134100fe03682551a2604e45f74009894a0cf401f8397082a0e541a8804b00120a6c062811102860526183814882870a6c2878307003e22f2088c29b082a0c1c00f88c0818b10540a18009832607fc00f81ed058a0314088800905f204a416b8cf919ea18f42218330818b007c0ff81ed058a03cc0c98009007a031404c82b500ea05ec385863d150e19240f48d1f0501012e01f8351082a012c0ff80f30ae5012e20a829b009605ac39988fc82d7143c14d816b1205012e14d872c807f129412d823f0c521b0412281170b1211a414d801f007e28fc1978a55017e0964025872d01c2095c45188fd10da315c5ee8139062900fe12d829b003e08fc122862908d23914252803f02da129412c804b025224ec45282510b4624c4680886f053e24e20b6c8ff017f0964094804b9a0e09c45ba403f84b60a6c123801f047e045c2348e45028e038405f803f009605b446089030852096424c845682db0c1c0b5c30511e102fe1ab80be807f1b6c07081470c52107c06380bf007e09bc27a827117dd02fe4d28307126900fe680803e809712ec07a8025014500fe19782450c52007c25684a50db6107c05f80f7018e00fc2718235043a077c00d816b009500fe0a3800d10f62a34110835b007e041c12e8d3b1ac6315c285816f02d9096e0c982830512096c17c81648513051c52a8357030a007c0fb85a3067a01d4556862500ab317406c80a707e212ec02a425b894a064c141814714aa19bc0c2801f03ee0d2c1ae800d04b62a3405d80330b92041c12c825700ea2ab46f083a70461096e52a8193094a138c2a08075155a0cbc13f825904ae37846bd8c57074e096c06c8aed03aa160a141c19301c207fa0b2c439097a099450c86a5048e003425e843904ca286413e81ff04a205942078007025d05961328a19021a05940038c5d025909f652a83570d7905961eb816502fe05ea13dc26504f609f45e58271191236fa13ec26504f609741378c89178d09ee1328bcf04f6373c1398c891b8509ee1328bcf059e10e409f8ca084f332cc23b8cfa828b371c5e48145027a1a546a8427781b2029a057c379015d09ce1be80ae84e30dfc057426f86f602ba135c377015d097e1c280ae84bb0e1c057425988ba02ba12bc363015d094628e80ae849311c41de424188e23a3a11dc4711cc9008e24480228463121c011422d8b7a008a115c36d0ce5016625d8058841729541054217837a0ce2106c09905c1032604c84cc810f021c0644171802205c2046c26f0119) (ReplayFast.packedGroup 6 0x33a4075841f07e6013428184e9050500c614d811704ca003c026402b831e019c08b80af027e04d2014cbf100de2e12013c117096e008622084bf04ca156c1ef4017822e1584233815500560324217801718623dcc1cb802904c1005e00681170056165c2c9858d0ac2119c00b81b90f6a099406b4017805610bc2b08c31072e0812006c117001a0054048803902aa00ac0fa859315d1003600b829b037a040c006807480330a6c03a877d045a0364514843f03fe0cf41288284801b04642d1854b022e05e437785f10922126411680d9087e029c19e839f07a60f140c14009801a005c08c8008802f0a6c0d74009801a0a6c00480f8801b105400a4009853601fc0ba81d114aa07fc03a80270201001e08c824301c90006004800f0b4a1b040008011152d00060078029002e00f400485a504ca1b040068c890002034c06080d107e61f142c882fd0702018c00389bf07ae10140e382870e4a0b0c0184001801e00a400b803d00121694360800d00020bf41c08063000e0f5c0108019100a061a018c063009e0104390402185fa056c04f81148003003c0148017007a00242d282650d8200342818509053200c400f89bf007e16d40a78e5f0b6615e41108aad04a60d7c21c802100060f5c087800080831c14138815680030004390403f8082015401f859c80830d0c383403f806609b4089810908d606d400383d702fd00c601887e703c100f6004800f0b4a003405d8c89158500a60148009001e0e541df4029801e00242d286c100520fc401e8433155a01c201ec00f077e0022014cc89001e00242d282650d8200f40518037005228d42754037955a183a014c03f001e00242d28e61001e00242d286c1005200da01fc03d04ca028c009803f008209c46b084771a4101065be8477172100fe5ca82711ac900f62fd800f00121694360802906c900de356825100c900a600780090b4a1b045528aad005208c40d380a680530024644800d005200dc0b180190c4500de004800f0b4a17ec36080368053003c00485a50d8215c41328aad0c1e00dc00780090b4a1b042b88265155a183c644801f002e003428a801987aa2a443364017801e0d4c00485a50d820d6420d8aa515aa016c34b8aad014e16cc22a8c89003e015c0288019137e0284240820f002e08ec59a401782c600f400b8813102211ec14a4017802e00a201eca2f04e21c62014c823103e1eac4134017858a0a0432685f315f1003e0048017007e003c1a9835906ba016c02b8c5d03fe322400f825103ee00a41078573007a0b145ea828102f616fc3254029801a010430d400f803e00a4007803f06a200f407b8357002e16b402c403d807e0be401e4059818206fa007c01700520d5c1a88c5d001205cc197834b007e0034007841f07e20fbc1f985670a0e15ec0538219054200cc13e826500ee07341208c27022e10e413d82250442023417d87f301f50156556800280532ab402a81ff005209441c48009067a01640ff82510ace018c08b801f007201b40ff85a10332042c55780fb0e9203e202cc38906860e5401f841700720e5c004800d04da08642838059037a083424f807b010d016617c80c280ab07fc0148251001200fc1a18395072e003402a806904d901560ff833d003e01540f4823d035d0156004803f03fe00a4128838900aa159c015405583fe00a41288389003e1b2c1ca8397086e049408381050462003402a81450162016413c84df027a2c0a02ac2f9056a00d2014c055002e002401f8039030a0e240ff833d003e159c0fb8063022e017413f81e700d605ec014860b0cf901ae277813b0d563a6c0ff800d0106072c52c85730c7a0b14094864903a60bba02ec0090712159c1cb803f001a01740418069813208640f7806a80bb005c00f80090712159c03181f7072e07fc19e86cb03b6045c15a8075150e07a401a405580ba0dc403480170ae6188c62e803f067a015404c812d04ca0be40b280be80ab01d42b98185003e07dc0bd8055060e068202ac05515ae19fc3854069803e07fc00b81e703ee0cf4034405d802e007c0fb81ff067a01740f380698ae60b14297807480bb0f5c1ea800904ca017410c81ef046e1d2c17c405d87ae0f5400b801f03fe07dc19e8137058e01d429781e904e900fe01f801700ba106c1ac83cd152e07fc0f180091912159c06f8143092608540ff405d802e01740a98069092610a4109857280d3005c1ca805d01b210f408b806901c604dc3f981f680d303641ca843d002e00e4154847f01b22ab4118405d87120d4c0048567002e2a5c01f80f303fe01d42d08a9c807f0fbc0688017152e07fc132805d0872092c01f8251017e15ca01fc34301a20174125843900b6099400483ef07e6141c06084ef001a086413686cb0386036c01f80b1062208940be856f0d7602d409d85d10c750176132800907de0fcc28380d1001a017403483531da60f7c71c821905d901a600b8009083608641ac80e680bb0e54237401780fa01a400b801900a2016c02e80c101a21024096846f03860f7a02ec01700a2017403486cb01020adc01a40818012005c64480a10102016c028805d003201a4365807d025e0274112803c813b0a8400081f28103007c00b835d061e07fc1ac806900fa2b5420e8697013a007c19e80e101b2029c1cf855300da17ac1e28198802f))) (q (q (ReplayFast.packedGroup 6 0x1fc09080070ad601a402f824f0b9d005e01c806500ea001400180430152098c2e18545006a088401d400f8b12015a005c05b003e005c00583571e1600640428013001d006603280a2802f05dc4e2400b802e3c2c21b80f5079a00040328025001608c200bcf0b003e10dc547830b02ee08c4042800f8002002e045802904e600b2001c03d010200f425e805901060164031807f00a6003c29d8049002e03d41d080a3003202942e1800b0005006600f83dd073e018436182e703560a8c225826b06d1005e031800f187e1982007c05900fa00f2004c0c50032028a002c00f00a2001400b80110012007c1fa8ed3025e009c06782b7078d00b66f18ded08ee34f2002c009025e00bc0168ed301a2033c0228053043a15a404d800500d5008e4f0841a80130024007808700a2020c03d853b066a0112004c00f00a2005c01180890862099404680091a9a09ac6ab4009802e003c0288023011210c40468265001233cc1358cfc8013003c0118431002e01440998008811b33d46a781331935008e0078051143210e436480170a46008c1d740878082003a02fc09700be026c01dc06b007626f2003c1d7000d003600682cc802300440034083801a1202040c00d1f6901fe006871a80fb00340da407b801a0dba03bc00d03810096006802480eb0bd4003406f801a1362036c00d0ea501ae006872c80d300343904067801a25e2032c00d0945018e00687ca80bb003456840598936001a02bc5b3000d01562d8800680a71694003405188d6001a027c00d1035012e0068780808f00340e240458b6a001a020c469000d00fe006882a807b0efc0034019801a006201bc00d09a6226a015c10d16ae00aa00ac0d10182034c1f8801480672c04199401b847e001a006c00705ee003200bc717000d0036003800d0b0a0994000801708d60a6c00d868309f63b4c1d74027805a0f9c05c401b81d2001a00ac34504ed003600382f700660c7c0038e610b1a161423582bd0412001c730858d087e001c73080270b120bdc4df80170b0a11ac00a829b003602e41958267001900ce00380170b0a11ac14d80331ef20afc27d4033800e161400b829b0de239842c689bf05ee11ac09183c6804f34640034021844600dc12f826b1741005e00382f70042005c3318318802f001c38b85850a46009c2da858d087e10c419a846b0536106c27d83cf0d2e0c6c13b8177002e014a010c007004e16142358593087e0bfc0104027800e011c00382f7000e0a6c2c2846b0e3a0502011c26b04be2f1a00cc1770389005e27980af007d003e2dd8006801b001c17a80110835001e03b8007002e007c0ae8017001e003402785a3093200f200bc00f001a126400f8167008a037c4c1400f8072003400f8075093206bc2d186e103e20142006c01f01b200640078075035e04c40068117087e0cf41a881ff0a5e042c0f5830d0295003e00c80d9002e045c21f8343067a003c00f81af02220e642458039004e1d340ff8131076601d4011815f006614bc0f482b501d9003e007801f035e168c0204019803e012c06c801f0b0e06bc30086d10031012e2d181ae807b037c731400f801e009c29d87fb052207fc2a3803d003e0c3c01c81dd009607ac06e404b80960652028c19f061a0532007c01f001e07fc03a84c5061e00f40d781eb01ba04c4321863d0bca14ac06584dc801f009c4e184c914b6068c641855d15aa189c007846f1da6098201ec07f003e03ec2d1815904d2299a013c01f032601d4003805100fe009c187803d03ca056201ec057004f0154028807f000e01d40c9801f0a7212746418a57023a33a404783670d2e05c413b8499004e00f202bc01f000e064c03a830f0dc2178c0ff85550dde1b3c0fd405580a21034611828303fe01fc03a801f035e04c432981f280a307540038075032601442638499092209dc1cf85310bda1bdc0fd830d0ae62a7c0a84051803e06bc2d181d50ddd00f603a8c49007a3162013c0b3004e10a4391404180820114027c30d02a101062ff80aa807f370469b84771b79008e1188ac50045009e01380e4807b0e9c0ce40379a822e7c09c8cd0806332a4656847718f900ae5698022804f08e4049819e804330dc0e4401982620b5a003c29b000e005e00f81af001b04c432040099942002464c8b01193609c45ad80f10ba900261358c871935001e08b800700fe00245ea81bd03020cbc21f85931756198c0db40098012001e01580170536008408b8007003e09640d7800d1432049c08680a302f210a424c85f3089d003600c8117002e001c006829b003e040c0d7802b0822099441c843f0c5606442cb81f903fe081c04a4019804200ac08b8017000e003414d801f020616b462e8027003202b4018826501e210fc1a280d909322a9a018c11701dd00ae08b802b097a1102015c021002e045c0038259005612f421e4027804e065a015c0d9086612646e64021822e005c01040278232060a010c4b7091a0082006cbd5037a1f946098180800f003400b801f0536045c013802b021a0fd45698ed3014610fc05e80d118ba0cf400780370d4220bc10b81f903fe001c0d7402b804e0a6c08b8017003e00c421f858d0b26165c2cd80d9039e00f40818499005608bc11484e90a1207fc6728192807b10fc2cd858d0b26073c2cb829b17aa02642e187e507b2) (ReplayFast.packedGroup 4 0x7432d82650c5203343f2800f000e124c00581b30362061c00c400b9aca35c41358d5c8003003c0058007002210e4000804d005604340098031005204fc2498d708023002c00a80070362004200cc03f061a013a008c01100dd0056002801f03120d8401240118016003c0028007095a004424983a90036062400c81b30029006e00f80248033003c00384ad001600140088493075203f400f818f001a2b0c00c8435009a09c41358bd6803310fc05b811b05a10056033804a8023007c116801504ee0b9c0398022801f002c002801f000e12b40d48b9b0ae20aac58a8e1f07e208b406c801108c601c400c82e7087e08240c4803700da06c4037811b1c0e0e4c03481eb0041002e02b80530066163421d80070002003406f8de8800f01dc003800b003618a4122804100ae163421d800104c1002e03b80070082015c00d858d048a1cf4000839704c1001e03b8041000e000c03b80410066015c00d858d001610ea003c007001d00961f7846280330fc434b83eb00e1003e007843a802f155402e4007800e10f4007c58d00ad001e00184a5072e001a002c0550009001e00380f500ca0094051400780160d0c01c8249000a001c11282630006019435c803a800f002c01c80a9001e01d4131800301ea000403280250116005c2038415008e)) (q (ReplayFast.packedGroup 1 0x18c03f804908b2066c1168009014609dc002805107420eec1738073001a031c6f74001800e000403a806d00b201ac2d080171551000600080f100f2) (ReplayFast.packedGroup 0 0x2000c0358017000e125c256801f035a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28594 : (runProg 6 (evenMask 217) (s28594,get4 s28594 0) p28594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h43 h46 h54 h61 h63 h64 h76 h84 h91 h93 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u95 := (R u31 Z1553 31)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s28594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4699,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5864 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z2057 104),Z6890,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3443⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5239,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z6204,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7070,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R u1 Z404 1),(R (R Z5439 u91 91) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6512,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2658,Z7265,Z2658,Z2658⟩,(R Z4062 u91 91)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5579 u93 93),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1832,Z6772,Z1832,Z1832⟩,⟨(R u57 Z2945 57),Z7577,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4958 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z998 84),Z5972,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2080 104),Z6914,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3517⟩,⟨⟨Z290,(R Z5320 u91 91),Z290,Z290⟩,⟨Z1198,Z6280,Z1198,Z1198⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7135 u28 28) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3763⟩,⟨⟨(R u106 Z485 106),(R (R Z5484 u91 91) u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1659,Z6628,Z1659,Z1659⟩,⟨Z2683,Z7300,Z2683,Z2683⟩,Z4224⟩,⟨⟨(R u71 Z736 71),Z5638,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1873,Z6799,Z1873,Z1873⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7629,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4988,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z6044,Z1032,Z1032⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6961 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3566⟩,⟨⟨(R u71 Z322 71),Z5349,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1227 84),Z6348,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2507,Z7195,Z2507,Z2507⟩,Z3826⟩,⟨⟨(R u12 Z559 12),(R (R Z5504 u91 91) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1734 u42 42),Z6714,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2816 126),Z7403,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4291⟩,⟨⟨(R Z805 u76 76),(R Z5698 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1924,Z6833,Z1924,Z1924⟩,⟨(R u126 Z3197 126),(R Z7751 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5206,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6120,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u12 Z2260 12),Z7039,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3619⟩,⟨⟨(R u7 Z340 7),(R (R Z5418 u91 91) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6436,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2596,Z7227,Z2596,Z2596⟩,Z3873⟩,⟨⟨(R Z646 u93 93),(R Z5530 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1765,Z6745,Z1765,Z1765⟩,⟨(R (R Z2872 u117 117) u127 127),Z7468,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4328 u91 91)⟩,⟨⟨(R u65 Z851 65),(R Z5828 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R Z6867 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,Z7819,Z3352,Z3352⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4716 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,Z5886,Z908,Z908⟩,⟨(R u104 Z2064 104),Z6895,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3456⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5245,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z6224,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2344 u110 110),Z7076,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3719⟩,⟨⟨(R u65 Z421 65),(R Z5446 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1564 31),(R Z6541 u28 28),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2663 u116 116),Z7275,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4074⟩,⟨⟨Z705,Z5591,Z705,Z705⟩,⟨(R u104 Z1845 104),Z6782,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2954 121),(R Z7591 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4964 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),Z5988,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6920,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3524⟩,⟨⟨Z295,(R Z5324 u91 91),Z295,Z295⟩,⟨Z1206,Z6292,Z1206,Z1206⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7161 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3783⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z5489 u91 91),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u65 Z1689 65),(R Z6648 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u20 20),Z7320,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z749 71),Z5644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,(R Z6808 u28 28),Z1885,Z1885⟩,⟨Z3071,Z7639,Z3071,Z3071⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5030,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,Z6060,Z1047,Z1047⟩,⟨(R u43 Z2198 43),Z6979,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3572⟩,⟨⟨(R u71 Z327 71),Z5391,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z6364 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2535 121),(R Z7200 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3832⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5513 u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1744,Z6719,Z1744,Z1744⟩,⟨Z2826,Z7433,Z2826,Z2826⟩,(R Z4300 u117 117)⟩,⟨⟨(R Z810 u76 76),(R Z5703 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6842 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3318,(R Z7756 u28 28),Z3318,Z3318⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5214 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z6144,Z1114,Z1114⟩,⟨(R u106 Z2280 106),Z7049,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3642⟩,⟨⟨(R u71 Z363 71),(R (R Z5424 u91 91) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 Z1352 31),Z6452,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7235,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3877⟩,⟨⟨(R Z651 u93 93),(R Z5559 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1813 u107 107),Z6752,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2876 u127 127),Z7475,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4346 u91 91)⟩,⟨⟨Z864,Z5835,Z864,Z864⟩,⟨(R u7 Z1996 7),(R Z6872 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3372,(R Z7828 u116 116),Z3372,Z3372⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4937 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5910,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2071 104),Z6900,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3488⟩,⟨⟨Z262,Z5304,Z262,Z262⟩,⟨(R u71 Z1161 71),Z6240,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,Z7084,Z2401,Z2401⟩,Z3737⟩,⟨⟨(R u65 Z428 65),(R (R Z5450 u91 91) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z6560 u28 28),Z1606,Z1606⟩,⟨Z2668,(R Z7288 u116 116),Z2668,Z2668⟩,Z4113⟩,⟨⟨(R u7 Z714 7),Z5627,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1851 104),Z6787,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2958 121),(R Z7596 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4971 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),Z6008,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2128 121),Z6934,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3545⟩,⟨⟨(R u7 Z305 7),(R Z5333 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1213 84),Z6308,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7176,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3800⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5494 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1698 65),(R Z6668 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7332,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4256 u91 91)⟩,⟨⟨(R u12 Z771 12),Z5661,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1897,Z6814,Z1897,Z1897⟩,⟨Z3107,Z7672,Z3107,Z3107⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6080,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R u43 Z2213 43) u59 59),(R Z6997 u28 28),(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,Z3589⟩,⟨⟨(R u71 Z331 71),(R Z5399 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z6396 u116 116),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u121 Z2548 121),Z7207,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3858⟩,⟨⟨Z615,(R (R Z5517 u93 93) u117 117),Z615,Z615⟩,⟨(R u106 Z1752 106),Z6727,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2830 63),(R Z7447 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4307⟩,⟨⟨(R u1 Z823 1),(R Z5748 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1954 104),(R Z6847 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3325,(R Z7765 u28 28),Z3325,Z3325⟩,Z4548⟩⟩,⟨⟨⟨Z141,(R (R Z5218 u91 91) u117 117),Z141,Z141⟩,⟨(R Z1124 u94 94),Z6172,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2295,Z7056,Z2295,Z2295⟩,Z3661⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5428 u91 91) u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1431 84),Z6472,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2616,Z7245,Z2616,Z2616⟩,Z3881⟩,⟨⟨Z657,(R Z5563 u93 93),Z657,Z657⟩,⟨(R Z1817 u107 107),Z6757,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z7486 u116 116),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R (R Z4354 u91 91) u117 117)⟩,⟨⟨(R u84 Z892 84),(R Z5847 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6881 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3382,(R Z7832 u116 116),Z3382,Z3382⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4952 u91 91) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),Z5956,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2075 104),Z6905,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3500⟩,⟨⟨Z270,(R (R Z5313 u91 91) u93 93),Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z6256 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7129 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3758⟩,⟨⟨(R u12 Z452 12),(R Z5462 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z6608,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2674,Z7293,Z2674,Z2674⟩,(R Z4196 u91 91)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5633,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1859,Z6792,Z1859,Z1859⟩,⟨(R u121 Z2962 121),Z7617,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4979,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6028,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u106 Z2177 106),Z6942,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3550⟩,⟨⟨(R u71 Z318 71),Z5344,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,Z6328,Z1223,Z1223⟩,⟨Z2487,Z7190,Z2487,Z2487⟩,Z3806⟩,⟨⟨(R u12 Z551 12),(R (R Z5499 u91 91) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1704 65),(R Z6704 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),(R Z7361 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4271⟩,⟨⟨Z794,Z5693,Z794,Z794⟩,⟨(R Z1920 u117 117),Z6822,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7745 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5045,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z6104,Z1079,Z1079⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7024,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3610⟩,⟨⟨(R u7 Z335 7),Z5409,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R Z6412 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2581 u54 54),Z7220,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3863⟩,⟨⟨Z625,(R Z5526 u93 93),Z625,Z625⟩,⟨(R u106 Z1756 106),Z6733,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2839 63),(R Z7452 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4319 u91 91)⟩,⟨⟨(R u65 Z843 65),(R Z5819 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1966 104),(R Z6861 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3337,Z7799,Z3337,Z3337⟩,Z4631⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5223 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,Z6188,Z1129,Z1129⟩,⟨Z2313,Z7062,Z2313,Z2313⟩,Z3670⟩,⟨⟨Z387,(R Z5435 u91 91),Z387,Z387⟩,⟨(R (R Z1443 u76 76) u91 91),Z6492,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2623,(R Z7253 u28 28),Z2623,Z2623⟩,Z3885⟩,⟨⟨Z680,(R (R Z5573 u93 93) u117 117),Z680,Z680⟩,⟨Z1822,(R Z6762 u116 116),Z1822,Z1822⟩,⟨(R u104 Z2914 104),Z7518,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4362 u91 91)⟩,⟨⟨Z899,Z5855,Z899,Z899⟩,⟨(R u71 Z2019 71),Z6886,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3388,(R Z7851 u116 116),Z3388,Z3388⟩,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4702,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z5866,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z2058 104),(R Z6891 u28 28),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3445⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z6208,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2321 u61 61),(R Z7072 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3679⟩,⟨⟨(R u1 Z405 1),(R Z5440 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u31 Z1554 31),Z6524,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2660 u116 116),Z7269,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4064 u91 91)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5581 u93 93) u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1833,Z6776,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z7578 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4959 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),Z5976,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2081 104),Z6917,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3519⟩,⟨⟨Z292,(R Z5321 u91 91),Z292,Z292⟩,⟨Z1202,Z6281,Z1202,Z1202⟩,⟨(R Z2449 u107 107),Z7154,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3776⟩,⟨⟨(R u106 Z486 106),(R Z5485 u91 91),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u1 Z1663 1),Z6632,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2688 u20 20),Z7301,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4228⟩,⟨⟨(R u71 Z740 71),(R Z5639 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1874,Z6803,Z1874,Z1874⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7630 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4994,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,Z6048,Z1038,Z1038⟩,⟨(R u43 Z2191 43),Z6971,(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3568⟩,⟨⟨(R u71 Z324 71),Z5350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1232,Z6352,Z1232,Z1232⟩,⟨(R u57 Z2509 57),Z7196,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3827⟩,⟨⟨(R u12 Z561 12),(R Z5506 u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u106 Z1740 106),Z6715,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2818 126),(R Z7409 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4292⟩,⟨⟨(R Z806 u76 76),Z5699,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1931,Z6835,Z1931,Z1931⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R Z7752 u28 28) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩,Z4530⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5208 u91 91) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z6124,Z1103,Z1103⟩,⟨(R u12 Z2261 12),Z7041,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3620⟩,⟨⟨(R u7 Z342 7),(R (R Z5419 u91 91) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6440,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2605,(R Z7228 u28 28),Z2605,Z2605⟩,Z3874⟩,⟨⟨Z647,(R Z5534 u93 93),Z647,Z647⟩,⟨(R u43 Z1773 43),(R Z6746 u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7470,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4340 u91 91)⟩,⟨⟨(R u65 Z853 65),Z5829,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z6868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3353,(R Z7821 u116 116),Z3353,Z3353⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,Z5894,Z909,Z909⟩,⟨(R u104 Z2067 104),Z6897,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3458⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5266,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6228 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2345 u110 110),Z7078,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3722⟩,⟨⟨(R u65 Z422 65),(R Z5447 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1565 31),(R Z6544 u28 28),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R Z2664 u116 116),(R Z7276 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4092⟩,⟨⟨(R u7 Z707 7),(R Z5594 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1846,(R Z6783 u28 28),Z1846,Z1846⟩,⟨(R u121 Z2955 121),(R Z7593 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4966 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1007 84),(R Z5992 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6921,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3530⟩,⟨⟨Z296,(R Z5325 u91 91),Z296,Z296⟩,⟨(R Z1207 u20 20),Z6296,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7168 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3793⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5490 u91 91) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1692 65),Z6652,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,(R Z7322 u28 28),Z2731,Z2731⟩,Z4246⟩,⟨⟨(R Z754 u95 95),(R Z5647 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1888,Z6810,Z1888,Z1888⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7645 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5031,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R Z6064 u28 28),Z1049,Z1049⟩,⟨(R u43 Z2202 43),Z6985,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3574⟩,⟨⟨(R u71 Z328 71),Z5392,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),Z6376,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2541 121),Z7201,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨Z599,(R Z5514 u93 93),Z599,Z599⟩,⟨(R u106 Z1746 106),Z6720,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 Z2827 63),Z7440,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4303⟩,⟨⟨Z811,Z5705,Z811,Z811⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6844 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3319,(R Z7758 u28 28),Z3319,Z3319⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5215 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z6148,Z1118,Z1118⟩,⟨(R u106 Z2282 106),(R Z7051 u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3644⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5425 u91 91) u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u31 Z1353 31),(R Z6456 u28 28),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2611 u122 122),Z7237,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3878⟩,⟨⟨Z652,(R Z5560 u93 93),Z652,Z652⟩,⟨Z1814,Z6753,Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),Z7483,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4350 u91 91)⟩,⟨⟨Z882,Z5838,Z882,Z882⟩,⟨(R u7 Z1997 7),Z6878,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3373,Z7829,Z3373,Z3373⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4941,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z5930,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2072 104),Z6901,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3489⟩,⟨⟨Z267,Z5305,Z267,Z267⟩,⟨(R u71 Z1165 71),Z6244,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2402 43),Z7095,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3738⟩,⟨⟨(R u65 Z430 65),(R Z5451 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1614 31),(R (R Z6564 u28 28) u116 116),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2669,Z7289,Z2669,Z2669⟩,Z4114⟩,⟨⟨(R u7 Z716 7),(R Z5628 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1853,Z6789,Z1853,Z1853⟩,⟨(R u121 Z2959 121),Z7612,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4972 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6016,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u106 Z2164 106),(R Z6936 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3546⟩,⟨⟨(R u7 Z315 7),(R (R Z5336 u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1215 84),(R Z6312 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7178 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R u12 Z547 12),(R (R Z5495 u91 91) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1700 65),Z6672,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7333 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4260 u93 93)⟩,⟨⟨(R u12 Z777 12),Z5682,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1898,(R Z6816 u116 116),Z1898,Z1898⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7693 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5038 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6092,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R u43 Z2214 43) u59 59),(R Z6998 u28 28),(R (R u43 Z2214 43) u59 59),(R (R u43 Z2214 43) u59 59)⟩,Z3593⟩,⟨⟨(R u71 Z332 71),Z5403,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z6400,Z1288,Z1288⟩,⟨(R Z2556 u117 117),Z7212,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3859⟩,⟨⟨Z620,(R Z5518 u93 93),Z620,Z620⟩,⟨(R u106 Z1753 106),Z6728,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2833 63),(R Z7449 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4308⟩,⟨⟨(R u1 Z828 1),Z5750,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1956,Z6856,Z1956,Z1956⟩,⟨Z3326,(R Z7767 u28 28),Z3326,Z3326⟩,Z4624⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5219 u91 91),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1126 u94 94),Z6176,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2306,Z7057,Z2306,Z2306⟩,Z3663⟩,⟨⟨(R u71 Z368 71),(R (R Z5429 u91 91) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1433,Z6480,Z1433,Z1433⟩,⟨Z2617,(R Z7249 u28 28),Z2617,Z2617⟩,Z3882⟩,⟨⟨Z663,(R Z5564 u93 93),Z663,Z663⟩,⟨Z1818,Z6758,Z1818,Z1818⟩,⟨(R (R Z2900 u54 54) u64 64),Z7505,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u84 Z894 84),(R Z5848 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6883 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3384,(R Z7838 u116 116),Z3384,Z3384⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4953 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),Z5960,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2077 104),Z6906,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3501⟩,⟨⟨Z272,(R Z5314 u91 91),Z272,Z272⟩,⟨(R Z1177 u95 95),Z6264,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u63 Z2415 63),(R Z7130 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3759⟩,⟨⟨(R u106 Z473 106),(R Z5481 u91 91),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z6616,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2677,Z7295,Z2677,Z2677⟩,(R Z4197 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5634 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1862 104),Z6794,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2963 121),(R Z7621 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4983,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6032,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6943,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3551⟩,⟨⟨(R u71 Z319 71),Z5346,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z6336,Z1224,Z1224⟩,⟨(R u104 Z2489 104),Z7191,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3808⟩,⟨⟨(R u12 Z553 12),(R Z5500 u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1706,Z6708,Z1706,Z1706⟩,⟨(R u126 Z2812 126),Z7379,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4283⟩,⟨⟨Z798,(R Z5694 u117 117),Z798,Z798⟩,⟨(R Z1921 u117 117),Z6826,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7747 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5049,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z6108,Z1082,Z1082⟩,⟨(R u43 Z2250 43),(R Z7036 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3611⟩,⟨⟨(R u7 Z336 7),Z5410,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6420,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2582 u54 54),Z7223,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3864⟩,⟨⟨Z626,(R Z5527 u93 93),Z626,Z626⟩,⟨Z1757,(R Z6738 u28 28),Z1757,Z1757⟩,⟨Z2848,Z7461,Z2848,Z2848⟩,(R Z4320 u91 91)⟩,⟨⟨(R u65 Z845 65),Z5820,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1969,Z6863,Z1969,Z1969⟩,⟨Z3339,(R Z7801 u116 116),Z3339,Z3339⟩,Z4632⟩⟩,⟨⟨⟨Z194,(R Z5227 u93 93),Z194,Z194⟩,⟨(R u7 Z1132 7),Z6192,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7064,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3671⟩,⟨⟨(R u1 Z389 1),(R Z5436 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 Z1458 31),(R Z6496 u28 28),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2626,(R Z7254 u28 28),Z2626,Z2626⟩,Z3966⟩,⟨⟨Z683,(R Z5575 u93 93),Z683,Z683⟩,⟨Z1826,Z6763,Z1826,Z1826⟩,⟨(R u104 Z2920 104),Z7548,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4364 u91 91)⟩,⟨⟨(R u84 Z901 84),(R Z5857 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2021 71),Z6887,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3390,(R Z7852 u116 116),Z3390,Z3390⟩,(R Z4695 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4703,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5869 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z2059 104),Z6893,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5241,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z6212,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2336,Z7074,Z2336,Z2336⟩,Z3716⟩,⟨⟨(R u65 Z415 65),(R Z5441 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z6528 u116 116),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2661 u116 116),(R Z7270 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4068 u93 93)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5582 u93 93) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1834,(R Z6777 u116 116),Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7589 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4961 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),Z5980,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2082 104),Z6918,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3521⟩,⟨⟨Z293,(R Z5322 u91 91),Z293,Z293⟩,⟨(R Z1203 u20 20),Z6284,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7155,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3778⟩,⟨⟨(R Z487 u76 76),(R Z5486 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1666 1),Z6640,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2689 u20 20),Z7308,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4235⟩,⟨⟨(R u71 Z742 71),Z5640,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1876,(R Z6804 u116 116),Z1876,Z1876⟩,⟨(R u121 Z3046 121),Z7631,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5010,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,Z6052,Z1044,Z1044⟩,⟨(R u43 Z2194 43),Z6975,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3569⟩,⟨⟨(R u71 Z325 71),Z5361,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z6356,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2512 57),Z7198,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3829⟩,⟨⟨(R u12 Z564 12),(R Z5509 u93 93),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1741,Z6716,Z1741,Z1741⟩,⟨(R Z2821 u117 117),(R Z7413 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4295⟩,⟨⟨(R Z807 u76 76),Z5700,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6840 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7753 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩,Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5209 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z6128,Z1105,Z1105⟩,⟨(R u12 Z2262 12),(R Z7043 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3632⟩,⟨⟨(R u71 Z361 71),(R (R Z5420 u91 91) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6444 u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7232,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3875⟩,⟨⟨(R Z649 u93 93),(R (R Z5538 u93 93) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1788,Z6748,Z1788,Z1788⟩,⟨(R Z2874 u117 117),Z7471,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4342 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5832 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z6870,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3357,Z7822,Z3357,Z3357⟩,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4925,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,Z5902,Z915,Z915⟩,⟨(R u104 Z2068 104),Z6898,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3469⟩,⟨⟨Z247,Z5290,Z247,Z247⟩,⟨(R u31 (R u7 Z1149 7) 31),Z6232,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2346 u110 110),(R Z7080 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3733⟩,⟨⟨(R u65 Z424 65),(R Z5448 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z6548 u28 28),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2665,Z7277,Z2665,Z2665⟩,Z4103⟩,⟨⟨(R u7 Z710 7),Z5625,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1848,Z6785,Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4967 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),Z6000,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6922 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3531⟩,⟨⟨Z297,(R Z5327 u93 93),Z297,Z297⟩,⟨(R u84 Z1209 84),Z6300,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2454,(R Z7170 u116 116),Z2454,Z2454⟩,Z3795⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5491 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z6660,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z7325,Z2735,Z2735⟩,Z4248⟩,⟨⟨Z758,(R Z5648 u117 117),Z758,Z758⟩,⟨Z1893,Z6811,Z1893,Z1893⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7648 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,Z4457⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5033,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z6072,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2207 43),Z6988,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3578⟩,⟨⟨(R u71 Z329 71),Z5394,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),Z6380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2542 121),Z7203,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3841⟩,⟨⟨Z606,(R Z5515 u93 93),Z606,Z606⟩,⟨(R u106 Z1749 106),Z6724,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2828,(R Z7445 u28 28),Z2828,Z2828⟩,Z4304⟩,⟨⟨(R u1 Z814 1),Z5730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1951 104),(R Z6845 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3321,(R Z7763 u28 28),Z3321,Z3321⟩,Z4543⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5216 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z6160,Z1121,Z1121⟩,⟨Z2285,Z7053,Z2285,Z2285⟩,Z3645⟩,⟨⟨(R u71 Z365 71),(R (R Z5426 u91 91) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u31 Z1358 31),Z6464,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7241,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3879⟩,⟨⟨Z653,(R Z5561 u93 93),Z653,Z653⟩,⟨(R Z1815 u107 107),(R Z6754 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2878,(R Z7484 u116 116),Z2878,Z2878⟩,(R Z4351 u91 91)⟩,⟨⟨(R Z887 u20 20),Z5841,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6879 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3375,(R Z7830 u116 116),Z3375,Z3375⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4944,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),Z5942,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z2073 104),Z6902,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3491⟩,⟨⟨Z268,(R Z5308 u117 117),Z268,Z268⟩,⟨(R u71 Z1167 71),Z6248,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 Z2404 63),(R Z7097 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3739⟩,⟨⟨Z436,(R Z5452 u91 91),Z436,Z436⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6568 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2671,(R Z7290 u116 116),Z2671,Z2671⟩,Z4116⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5629,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u104 Z1855 104),Z6790,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2960 121),Z7614,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4975 u93 93) u117 117),Z35,Z35⟩,⟨(R (R u84 Z1019 84) u116 116),Z6020,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u106 Z2166 106),Z6939,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3547⟩,⟨⟨(R u7 Z316 7),(R Z5338 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),Z6320,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7185,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3803⟩,⟨⟨(R u12 Z548 12),(R Z5496 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1701 65),Z6692,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7354 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4266⟩,⟨⟨Z782,Z5685,Z782,Z782⟩,⟨Z1902,Z6817,Z1902,Z1902⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7715,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5039,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z6096 u116 116),Z1076,Z1076⟩,⟨Z2242,(R (R Z6999 u28 28) u116 116),Z2242,Z2242⟩,Z3608⟩,⟨⟨(R u71 Z333 71),Z5405,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6404,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2560,(R Z7213 u116 116),Z2560,Z2560⟩,Z3860⟩,⟨⟨Z621,(R Z5519 u93 93),Z621,Z621⟩,⟨Z1754,Z6731,Z1754,Z1754⟩,⟨(R u63 Z2836 63),(R Z7450 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R u1 Z830 1),Z5817,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1962 104),Z6859,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3331,(R (R Z7768 u28 28) u116 116),Z3331,Z3331⟩,Z4626⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5220 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1127 u94 94),Z6180,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2308,(R Z7058 u28 28),Z2308,Z2308⟩,Z3666⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5431 u91 91),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1435 84),Z6484,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2619,(R Z7250 u28 28),Z2619,Z2619⟩,Z3883⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5568 u93 93) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1820,Z6760,Z1820,Z1820⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7508,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,(R Z4358 u91 91)⟩,⟨⟨Z895,Z5850,Z895,Z895⟩,⟨(R u71 Z2016 71),Z6884,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3385,(R Z7842 u116 116),Z3385,Z3385⟩,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4954 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),Z5964,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z2078 104),(R Z6907 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3505⟩,⟨⟨Z285,(R Z5315 u91 91),Z285,Z285⟩,⟨Z1182,Z6268,Z1182,Z1182⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z7133 u28 28),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3760⟩,⟨⟨(R u106 Z476 106),(R Z5482 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6620,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2678,Z7296,Z2678,Z2678⟩,(R Z4200 u93 93)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5635,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1868 u116 116),Z6795,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7622,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4985,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z6036,Z1023,Z1023⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6952,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3563⟩,⟨⟨(R u71 Z320 71),Z5347,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),Z6340,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2498 104),(R Z7192 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3823⟩,⟨⟨(R u12 Z555 12),(R Z5501 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1712,(R Z6712 u116 116),Z1712,Z1712⟩,⟨(R u126 Z2813 126),(R Z7381 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4284⟩,⟨⟨Z800,Z5695,Z800,Z800⟩,⟨(R Z1922 u117 117),Z6828,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7748 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4495⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5052 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z6112,Z1088,Z1088⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7037,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3613⟩,⟨⟨(R u7 Z337 7),(R Z5413 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1322,Z6424,Z1322,Z1322⟩,⟨(R Z2585 u54 54),(R Z7225 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3866⟩,⟨⟨Z629,(R (R Z5528 u93 93) u117 117),Z629,Z629⟩,⟨(R u106 Z1758 106),Z6741,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2857,Z7465,Z2857,Z2857⟩,(R Z4322 u91 91)⟩,⟨⟨(R u65 Z847 65),Z5821,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u110 110),Z6865,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3341,(R Z7813 u116 116),Z3341,Z3341⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5231 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z6193 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7066 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3674⟩,⟨⟨(R u1 Z392 1),(R Z5437 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1459 31),Z6504,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2629,(R (R Z7255 u28 28) u116 116),Z2629,Z2629⟩,Z4056⟩,⟨⟨Z689,(R (R Z5577 u93 93) u117 117),Z689,Z689⟩,⟨Z1827,Z6764,Z1827,Z1827⟩,⟨(R (R Z2926 u116 116) u128 128),Z7571,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4369 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z5858 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2022 71),Z6888,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3433,(R Z4696 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4712 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z5874,Z907,Z907⟩,⟨(R u104 Z2062 104),Z6894,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3447⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5243 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z6220,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2342 u110 110),Z7075,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3718⟩,⟨⟨(R u65 Z418 65),(R Z5443 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6532,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2662 u116 116),Z7274,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4072⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5584 u93 93),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1838,Z6781,Z1838,Z1838⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7590 u28 28),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4962 u91 91) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),Z5984,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2083,Z6919,Z2083,Z2083⟩,Z3522⟩,⟨⟨Z294,(R (R Z5323 u91 91) u117 117),Z294,Z294⟩,⟨(R Z1205 u20 20),(R Z6288 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2451 u127 127),(R Z7156 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3780⟩,⟨⟨Z493,(R Z5488 u91 91),Z493,Z493⟩,⟨(R u1 Z1672 1),Z6644,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2691 u20 20),Z7309,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5643 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,Z6806,Z1879,Z1879⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7636,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5029,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z6056,Z1046,Z1046⟩,⟨(R u43 Z2196 43),Z6978,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3570⟩,⟨⟨(R u71 Z326 71),Z5371,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z6360,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2518 57),Z7199,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5510 u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u106 Z1743 106),Z6717,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2825,Z7419,Z2825,Z2825⟩,(R Z4299 u117 117)⟩,⟨⟨(R Z809 u76 76),(R Z5702 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6841 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7755 u28 28),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5210 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z6132 u28 28),Z1108,Z1108⟩,⟨(R u106 Z2279 106),Z7047,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3633⟩,⟨⟨(R u71 Z362 71),(R (R Z5423 u91 91) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6448,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7234,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3876⟩,⟨⟨(R Z650 u93 93),(R Z5540 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1794,Z6749,Z1794,Z1794⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7472 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4344 u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5833 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6871,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3359,Z7827,Z3359,Z3359⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4935,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5906,Z917,Z917⟩,⟨(R u104 Z2070 104),(R Z6899 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3472⟩,⟨⟨Z261,Z5296,Z261,Z261⟩,⟨(R u71 Z1158 71),Z6236,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2347,Z7083,Z2347,Z2347⟩,Z3735⟩,⟨⟨(R u65 Z427 65),(R Z5449 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1574 31),(R Z6557 u28 28),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2667,Z7287,Z2667,Z2667⟩,(R Z4108 u117 117)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5626,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u104 Z1849 104),Z6786,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2957 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4968 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1010 84),Z6004,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6925,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3534⟩,⟨⟨Z298,(R Z5332 u93 93),Z298,Z298⟩,⟨Z1212,Z6304,Z1212,Z1212⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7173,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3799⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5492 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1695 65),Z6664,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,Z7329,Z2738,Z2738⟩,(R Z4254 u91 91)⟩,⟨⟨(R u12 Z770 12),Z5650,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1894,Z6812,Z1894,Z1894⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7651 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5034,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6076,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z6994 u28 28),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,Z3579⟩,⟨⟨(R u71 Z330 71),Z5395,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),Z6392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2547 121),Z7204,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨Z609,(R Z5516 u93 93),Z609,Z609⟩,⟨Z1750,Z6725,Z1750,Z1750⟩,⟨Z2829,(R Z7446 u28 28),Z2829,Z2829⟩,Z4306⟩,⟨⟨(R u1 Z817 1),Z5741,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1953 104),(R (R Z6846 u28 28) u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3322,(R (R Z7764 u28 28) u116 116),Z3322,Z3322⟩,Z4546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5217 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z6168,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7054,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3649⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1365 u28 28) u59 59),Z6468,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z2613,Z7244,Z2613,Z2613⟩,Z3880⟩,⟨⟨Z654,(R (R Z5562 u93 93) u117 117),Z654,Z654⟩,⟨(R Z1816 u107 107),Z6756,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2885,Z7485,Z2885,Z2885⟩,(R Z4352 u91 91)⟩,⟨⟨(R u84 Z891 84),Z5844,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6880,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3378,Z7831,Z3378,Z3378⟩,(R Z4678 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4950,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z5950,Z943,Z943⟩,⟨(R u104 Z2074 104),Z6903,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3498⟩,⟨⟨Z269,Z5310,Z269,Z269⟩,⟨(R u71 Z1171 71),Z6252,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7107,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3756⟩,⟨⟨Z440,(R Z5456 u91 91),Z440,Z440⟩,⟨Z1649,Z6604,Z1649,Z1649⟩,⟨Z2672,(R Z7292 u116 116),Z2672,Z2672⟩,Z4192⟩,⟨⟨(R u7 Z720 7),Z5632,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1857 104),(R Z6791 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2961 121),Z7615,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4977 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6024 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u106 Z2171 106),Z6940,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3548⟩,⟨⟨(R u7 Z317 7),Z5340,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1221 84),Z6324,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2485 104),Z7189,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3805⟩,⟨⟨(R u12 Z550 12),(R Z5497 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1703 65),Z6700,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7355 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4267⟩,⟨⟨Z787,Z5691,Z787,Z787⟩,⟨Z1919,Z6818,Z1919,Z1919⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7742 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z6100,Z1077,Z1077⟩,⟨(R u43 Z2248 43),Z7018,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3609⟩,⟨⟨Z334,Z5406,Z334,Z334⟩,⟨(R (R Z1311 u28 28) u30 30),Z6408,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2576,(R Z7217 u28 28),Z2576,Z2576⟩,Z3861⟩,⟨⟨Z623,(R Z5525 u93 93),Z623,Z623⟩,⟨(R u106 Z1755 106),Z6732,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2837,(R (R Z7451 u28 28) u116 116),Z2837,Z2837⟩,(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R u65 Z840 65),Z5818,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1963 104),Z6860,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3335,Z7797,Z3335,Z3335⟩,Z4630⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5222 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1128 u94 94),Z6184,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2310,Z7061,Z2310,Z2310⟩,Z3668⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5432 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1438 84),(R Z6488 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2620,(R Z7251 u28 28),Z2620,Z2620⟩,Z3884⟩,⟨⟨Z679,(R Z5570 u93 93),Z679,Z679⟩,⟨Z1821,Z6761,Z1821,Z1821⟩,⟨(R u104 Z2907 104),Z7515,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4360 u91 91)⟩,⟨⟨Z897,Z5854,Z897,Z897⟩,⟨(R u71 Z2018 71),Z6885,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3386,(R Z7849 u116 116),Z3386,Z3386⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4955 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z997 84),Z5968,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2079 104),Z6913,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3506⟩,⟨⟨Z288,(R Z5319 u91 91),Z288,Z288⟩,⟨Z1197,Z6272,Z1197,Z1197⟩,⟨Z2429,(R Z7134 u28 28),Z2429,Z2429⟩,Z3762⟩,⟨⟨(R u106 Z484 106),(R Z5483 u91 91),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6624 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2680,(R Z7297 u28 28),Z2680,Z2680⟩,Z4206⟩,⟨⟨(R u71 Z733 71),Z5636,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z6798,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7628 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4987 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z6040,Z1025,Z1025⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6955,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3564⟩,⟨⟨(R u71 Z321 71),(R Z5348 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),(R Z6344 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7194,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3825⟩,⟨⟨(R u12 Z557 12),(R (R Z5503 u91 91) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1724,Z6713,Z1724,Z1724⟩,⟨(R u126 Z2815 126),(R Z7393 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4287⟩,⟨⟨Z804,Z5696,Z804,Z804⟩,⟨(R Z1923 u117 117),Z6832,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7750 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4504⟩⟩,⟨⟨⟨Z88,Z5054,Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),Z6116,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7038,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3615⟩,⟨⟨(R u7 Z339 7),Z5415,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1328,Z6428,Z1328,Z1328⟩,⟨(R Z2586 u54 54),Z7226,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3868⟩,⟨⟨Z632,(R Z5529 u93 93),Z632,Z632⟩,⟨Z1761,Z6744,Z1761,Z1761⟩,⟨Z2858,(R Z7466 u116 116),Z2858,Z2858⟩,(R Z4324 u91 91)⟩,⟨⟨(R u65 Z849 65),Z5826,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z6866,Z1977,Z1977⟩,⟨Z3351,(R Z7815 u116 116),Z3351,Z3351⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z6196 u28 28),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7069,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R u1 Z398 1),(R Z5438 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1461 31),Z6508,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2632,(R Z7256 u28 28),Z2632,Z2632⟩,Z4060⟩,⟨⟨(R Z700 u110 110),(R Z5578 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1828,(R Z6769 u28 28),Z1828,Z1828⟩,⟨(R u57 Z2936 57),Z7575,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u84 Z903 84),Z5860,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2023 71),Z6889,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3437,Z4698⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28594 ok28594)
