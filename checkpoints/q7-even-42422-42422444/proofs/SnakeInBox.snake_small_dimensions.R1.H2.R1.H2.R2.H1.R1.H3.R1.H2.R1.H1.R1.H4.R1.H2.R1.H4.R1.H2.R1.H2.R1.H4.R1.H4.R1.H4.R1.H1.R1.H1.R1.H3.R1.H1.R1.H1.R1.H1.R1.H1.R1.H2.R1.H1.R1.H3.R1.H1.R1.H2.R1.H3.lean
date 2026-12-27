import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s16785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 137998105427980) (lf 286739) (lf 286739)) (lf 4362592315) (lf 2056439) (lf 981883680853508148)) (node (node (lf 1220629) (lf 720650712136286216) (lf 1220629) (lf 1220629)) (lf 13490495625) (lf 3228009) (lf 1035940071326974006)) (node (node (lf 29140078338053) (lf 6979895322) (lf 29140078338053) (lf 29140078338053)) (lf 6510288981) (lf 12885426230) (lf 954868681233039424)) (node (node (lf 1062946280693858444) (lf 972885278631592004) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1099004218327990436) (lf 136354475212896) (lf 9150566961834990714964))) (node (node (node (lf 11074084997) (lf 137999716040740) (lf 11074084997) (lf 11074084997)) (lf 106115624272048) (lf 16645021926) (lf 8043699249423435006004)) (node (node (lf 954862087049461892) (lf 972852292208869384) (lf 954862087049461892) (lf 954862087049461892)) (lf 129756131000460) (lf 1008922871206674443) (lf 123152416636982)) (node (node (lf 1368103) (lf 972878685722574886) (lf 1368103) (lf 1368103)) (lf 136354476007636) (lf 123157785346106) (lf 9150620994035402981440)) (node (lf 16174686381) (lf 62129454243941) (lf 864776894657511452) (lf 1008926170412744794))) (node (node (node (lf 106507) (lf 138000521216048) (lf 106507) (lf 106507)) (lf 117111747289283) (lf 770110) (lf 8855419039062914973748)) (node (node (lf 10738704524) (lf 855760901323079692) (lf 10738704524) (lf 10738704524)) (lf 5704933395) (lf 125354795368476) (lf 8412580091001303466042)) (node (node (lf 828759099600830600) (lf 107764488126532) (lf 828759099600830600) (lf 828759099600830600)) (lf 778331) (lf 112163608428616) (lf 1008916274808094792)) (node (lf 3557179428) (lf 60480320978986) (lf 1080958476085542956) (lf 8855473106447699329120))) (node (node (node (lf 112161729912964) (lf 16845094986) (lf 112161729912964) (lf 112161729912964)) (lf 8412670172895966150788) (lf 3195163) (lf 1080966172666970166)) (node (node (lf 123158188531868) (lf 12348604438) (lf 123158188531868) (lf 123158188531868)) (lf 119311307530437) (lf 11543593004) (lf 8855464078357723643962)) (node (node (lf 26941055131685) (lf 882809986878046270) (lf 26941055131685) (lf 26941055131685)) (lf 15504023779) (lf 123159530176596) (lf 9150539935839179931724)) (node (lf 136902151184565) (lf 62129856913457) (lf 8265123224305089069100) (lf 137997836304392)))) (node (node (node (node (lf 1335429) (lf 16844931094) (lf 1335429) (lf 1335429)) (lf 4228309039) (lf 2056419) (lf 7527136372163099492404)) (node (node (lf 46732801187861) (lf 882806691161735176) (lf 46732801187861) (lf 46732801187861)) (lf 50032947060803) (lf 3187075) (lf 1008922871206674486)) (node (node (lf 125905692565667) (lf 7969849211738563002400) (lf 125905692565667) (lf 125905692565667)) (lf 8120967257) (lf 14630469686) (lf 981890278997311552)) (node (node (lf 4228243499) (lf 118754638495814) (lf 4228243499) (lf 4228243499)) (lf 61029942616135) (lf 136354743648356) (lf 9150593983432754987092))) (node (node (node (lf 13221601413) (lf 137999849963558) (lf 13221601413) (lf 13221601413)) (lf 14161584323) (lf 991320) (lf 918833287144243252)) (node (node (lf 50031738724379) (lf 74773770780680) (lf 50031738724379) (lf 50031738724379)) (lf 1843401) (lf 1117015860944044039) (lf 125351439925302)) (node (node (lf 15503515811) (lf 855775195645329446) (lf 15503515811) (lf 15503515811)) (lf 1794139) (lf 131953878499386) (lf 8043699260418551283784)) (node (lf 1466419) (lf 62129454243913) (lf 8855392004271011168284) (lf 9150612001129799385178))) (node (node (node (lf 1155085) (lf 16845832266) (lf 1155085) (lf 1155085)) (lf 125907840344261) (lf 3260675) (lf 1008905279691817012)) (node (node (lf 2214846487) (lf 720657308937617428) (lf 2214846487) (lf 2214846487)) (lf 14698586323) (lf 136349911810076) (lf 8043681238323460374586)) (node (node (lf 101166882275464) (lf 107764488405060) (lf 101166882275464) (lf 101166882275464)) (lf 53332622901280) (lf 125357748158536) (lf 1026930673317609544)) (node (lf 101716973740197) (lf 16175177933) (lf 8043645201829859950636) (lf 9150666047623862812768))) (node (node (node (lf 1140957193) (lf 16845226088) (lf 1140957193) (lf 1140957193)) (lf 1646665) (lf 3211553) (lf 981890277923356726)) (node (node (lf 2886000675) (lf 972881979022753814) (lf 2886000675) (lf 2886000675)) (lf 1098997070630109380) (lf 105565196386356) (lf 9150620990736868098106)) (node (node (lf 26391299309580) (lf 104459913445438) (lf 26391299309580) (lf 26391299309580)) (lf 15504007331) (lf 131955623329876) (lf 9150593979034708475980)) (node (lf 1531963) (lf 7584153648) (lf 9150566939844758159404) (lf 1130500272620437512)))) (node (node (node (node (lf 1597603) (lf 16845832218) (lf 1597603) (lf 1597603)) (lf 1573055) (lf 1859763) (lf 7822320306140008218676)) (node (node (lf 117110136283283) (lf 101164197330952) (lf 117110136283283) (lf 117110136283283)) (lf 5167988804) (lf 13690830855) (lf 1008926169741606966)) (node (node (lf 15369347237) (lf 882793494874718240) (lf 15369347237) (lf 15369347237)) (lf 66526426865737) (lf 868406) (lf 8486511185782886891584)) (node (node (lf 7449600047) (lf 118754235842634) (lf 7449600047) (lf 7449600047)) (lf 61029808136231) (lf 16107044970) (lf 1035944469642133588))) (node (node (node (lf 73735) (lf 138001058709546) (lf 73735) (lf 73735)) (lf 46734412161093) (lf 136905573990584) (lf 8265096207105371308084)) (node (node (lf 1286173) (lf 666609716973174796) (lf 1286173) (lf 1286173)) (lf 16174915785) (lf 98966515908636) (lf 1080990361923141686)) (node (node (lf 11208532105) (lf 91266847850534) (lf 11208532105) (lf 11208532105)) (lf 51683154083866) (lf 116561118134336) (lf 954873079279550536)) (node (lf 3959873587) (lf 66527500738633) (lf 8043591158634331406380) (lf 1080983764853407834))) (node (node (node (lf 81000833945388945089052676) (lf 138001460740158) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 125908377247941) (lf 3227913) (lf 8855464075059188760628)) (node (node (lf 1318945) (lf 882806691967041556) (lf 1318945) (lf 1318945)) (lf 14698569875) (lf 105564659515436) (lf 8486457139288823463994)) (node (node (lf 90067113590792198824411146) (lf 12348883014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101272225) (lf 136352864600136) (lf 8855473093253559795784)) (node (lf 1098977826827436180) (lf 15906480301) (lf 900814490588217388) (lf 1080989262411546724))) (node (node (node (lf 3288604689) (lf 666607513386516488) (lf 3288604689) (lf 3288604689)) (lf 57730333745223) (lf 3195179) (lf 1116998268757737526)) (node (node (lf 11476967587) (lf 7382548502) (lf 11476967587) (lf 11476967587)) (lf 6376071251) (lf 119858847760436) (lf 8043681241621995257920)) (node (node (lf 130303739125925) (lf 972881979425620030) (lf 130303739125925) (lf 130303739125925)) (lf 57731139018789) (lf 126458467762266) (lf 8855473095452583051340)) (node (lf 34088820293658) (lf 811059) (lf 8855464070661142249516) (lf 137997836697608)))) (node (node (node (node (lf 4630585349) (lf 16845226010) (lf 4630585349) (lf 4630585349)) (lf 4362584096) (lf 2007269) (lf 900818888634728500)) (node (node (lf 117110136283269) (lf 855758703373565960) (lf 117110136283269) (lf 117110136283269)) (lf 15906480325) (lf 1026932871938015243) (lf 1080983764853276726)) (node (node (lf 99517413499013) (lf 87967910150176) (lf 99517413499013) (lf 99517413499013)) (lf 136903762026697) (lf 109963645616186) (lf 1026926275271098432)) (node (lf 62126769446929) (lf 15503999142) (lf 7379508363183486566428) (lf 1117009263874359380))) (node (node (node (lf 1188959098322862084) (lf 138000118562858) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 97926681115941660810297348) (lf 16779215084) (lf 9150539922645040398388)) (node (node (lf 18143888187405) (lf 720652910891106316) (lf 18143888187405) (lf 18143888187405)) (lf 1728595) (lf 112160655638556) (lf 1117024657037197366)) (node (node (lf 12416589989) (lf 7969849220534656024624) (lf 12416589989) (lf 12416589989)) (lf 6510338139) (lf 126456722931776) (lf 981894677043822664)) (node (lf 12550824099) (lf 61030076801099) (lf 954857684640120876) (lf 1026943867457142880))) (node (node (node (lf 112711552835717) (lf 16844931142) (lf 112711552835717) (lf 112711552835717)) (lf 8412670172896167502018) (lf 3162383) (lf 954865381221548086)) (node (node (lf 123708011454621) (lf 972858889278668820) (lf 123708011454621) (lf 123708011454621)) (lf 48384216547396) (lf 119858310889516) (lf 8486484160886587736122)) (node (node (lf 12483657899) (lf 118759604731992) (lf 12483657899) (lf 12483657899)) (lf 7181475939) (lf 125358016593996) (lf 9150666034429723279432)) (node (lf 34088551858214) (lf 7584211047) (lf 8412670155297269645356) (lf 1117019159479009382))) (node (node (node (lf 5570256915) (lf 101164196773896) (lf 5570256915) (lf 5570256915)) (lf 48933166948361) (lf 3178821) (lf 109958276907062)) (node (node (lf 12013887651) (lf 87965628104730) (lf 12013887651) (lf 12013887651)) (lf 6376022039) (lf 12080463924) (lf 8486421113790339317824)) (node (node (lf 792728653582860428) (lf 104460987383870) (lf 792728653582860428) (lf 792728653582860428)) (lf 125909316706469) (lf 125359358771296) (lf 8265123246295321624660)) (node (lf 137451705688234) (lf 2056437) (lf 1080958476085968940) (lf 1130494775330652172))))) (node (node (node (node (node (lf 548883) (lf 137998642298900) (lf 548883) (lf 548883)) (lf 35738356211743) (lf 2023651) (lf 1008905279020384308)) (node (node (lf 29139004465171) (lf 720650713478463496) (lf 29139004465171) (lf 29139004465171)) (lf 119310502109321) (lf 3342697) (lf 1080976068271767606)) (node (node (lf 55528894341157) (lf 118754235842586) (lf 55528894341157) (lf 55528894341157)) (lf 5973385289) (lf 13422362678) (lf 8855392024062220468288)) (node (node (lf 3288719403) (lf 107759119614020) (lf 3288719403) (lf 3288719403)) (lf 9003074083391570215076) (lf 126459138850916) (lf 8486511196778003169364))) (node (node (node (lf 13221568645) (lf 1130496976098770982) (lf 13221568645) (lf 13221568645)) (lf 106115624272032) (lf 2039929) (lf 8265060178308352278580)) (node (node (lf 954862087519248516) (lf 74773770584072) (lf 954862087519248516) (lf 954862087519248516)) (lf 1679561) (lf 1080983764853276683) (lf 1080987063388209206)) (node (node (lf 10846928735012479320070) (lf 101166210678822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 136354006204616) (lf 125356808634426) (lf 1080969471202246720)) (node (lf 132504104607917) (lf 66527500755045) (lf 1026906483658768412) (lf 8855446081551400173658))) (node (node (node (lf 221195) (lf 138000521347120) (lf 221195) (lf 221195)) (lf 125907840311491) (lf 3162371) (lf 9150566944242804670516)) (node (node (lf 10537304204) (lf 855765297221812244) (lf 10537304204) (lf 10537304204)) (lf 745555) (lf 126454307012636) (lf 8486367067296275890234)) (node (node (lf 101166882275492) (lf 107764488159300) (lf 101166882275492) (lf 101166882275492)) (lf 1843297) (lf 116561655005256) (lf 8855446071655795523656)) (node (lf 3557179412) (lf 60480320782378) (lf 1116987273641377836) (lf 9150621011627589025888))) (node (node (node (lf 112161730035853) (lf 16845226058) (lf 112161730035853) (lf 112161730035853)) (lf 8412670172896167501956) (lf 3277083) (lf 1116994970222805046)) (node (node (lf 1335331) (lf 118759604551702) (lf 1335331) (lf 1335331)) (lf 119311307530389) (lf 136350985551916) (lf 9150611983537613340730)) (node (node (lf 26941055131661) (lf 882809987549134910) (lf 26941055131661) (lf 26941055131661)) (lf 15369789635) (lf 125358553464916) (lf 8265123241897275113548)) (node (lf 16711622837) (lf 7584202856) (lf 8486484153190006341676) (lf 1130491476527284232)))) (node (node (node (node (lf 1597573) (lf 16845094934) (lf 1597573) (lf 1597573)) (lf 96111964126363120197550110) (lf 2056403) (lf 8265006135112823734324)) (node (node (lf 46732801122309) (lf 101164197134344) (lf 46732801122309) (lf 46732801122309)) (lf 58829979623499) (lf 3219847) (lf 1026937269984591926)) (node (node (lf 125906229436579) (lf 855771896439357472) (lf 125906229436579) (lf 125906229436579)) (lf 8120901705) (lf 15033172022) (lf 8855419045659984740416)) (node (node (lf 7449468971) (lf 6980091974) (lf 7449468971) (lf 7449468971)) (lf 61029942616103) (lf 15435907174) (lf 1026937270387376212))) (node (node (node (lf 11074183301) (lf 137999850127398) (lf 11074183301) (lf 11074183301)) (lf 15235326147) (lf 136905708437720) (lf 8855355988668131672116)) (node (node (lf 85231410240267290920763402) (lf 666609712141336588) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1974473) (lf 1117015860944044043) (lf 1080989262411497526)) (node (node (lf 15436406946) (lf 972868784883286054) (lf 15436406946) (lf 15436406946)) (lf 52232909840411) (lf 136351925076026) (lf 8265060189303468556360)) (node (lf 3691421747) (lf 66527500755017) (lf 8855464061865049227292) (lf 1035947768177016922))) (node (node (node (lf 42334217707533) (lf 16845832286) (lf 42334217707533) (lf 42334217707533)) (lf 125908377215173) (lf 3293443) (lf 8855446060660679245876)) (node (node (lf 6375612447) (lf 7969714097152671875092) (lf 6375612447) (lf 6375612447)) (lf 14295916739) (lf 98967589650476) (lf 8265042167208377647162)) (node (node (lf 101166882259080) (lf 12348637254) (lf 101166882259080) (lf 101166882259080)) (lf 6510329888) (lf 126457259802696) (lf 8855464086054305038408)) (node (lf 99517816152213) (lf 16175177901) (lf 9150449846254446313516) (lf 1035953265735155812))) (node (node (node (lf 2214731789) (lf 5460866824533992112136) (lf 2214731789) (lf 2214731789)) (lf 48933166964805) (lf 3244321) (lf 1008911876090232886)) (node (node (lf 3422904355) (lf 104459913379862) (lf 3422904355) (lf 3422904355)) (lf 1098997070630109332) (lf 109963242962996) (lf 1116994970223198266)) (node (node (lf 24741830492172) (lf 104460584534078) (lf 24741830492172) (lf 24741830492172)) (lf 1876069) (lf 136353669906516) (lf 8486529206778466173004)) (node (lf 34638576115739) (lf 16175177905) (lf 1008900881645305900) (lf 138001058430984)))) (node (node (node (node (lf 106663500726404) (lf 138001460477978) (lf 106663500726404) (lf 106663500726404)) (lf 1564858) (lf 1728691) (lf 8043681235024925491252)) (node (node (lf 99516339626117) (lf 101164197412872) (lf 99516339626117) (lf 99516339626117)) (lf 5167988748) (lf 16643981323) (lf 1026940568519524406)) (node (node (lf 12148056197) (lf 87965896851488) (lf 12148056197) (lf 12148056197)) (lf 66526963769417) (lf 16107044918) (lf 1008911876761583680)) (node (node (lf 1450033) (lf 118754235891800) (lf 1450033) (lf 1450033)) (lf 495453140528414790) (lf 16643981418) (lf 8855473099850629562452))) (node (node (node (lf 188423) (lf 1130507971483648042) (lf 188423) (lf 188423)) (lf 55530505183301) (lf 2056411) (lf 8486457135990288580660)) (node (node (lf 18143888236565) (lf 855760899175301132) (lf 18143888236565) (lf 18143888236565)) (lf 16175079629) (lf 10469425180) (lf 1117019159478976566)) (node (node (lf 12416589991) (lf 7969849217236121141290) (lf 12416589991) (lf 12416589991)) (lf 50033282596890) (lf 119859653066816) (lf 8855392028460266979400)) (node (lf 12550840499) (lf 66528037642313) (lf 8412526040109193527340) (lf 1117012562409242714))) (node (node (node (lf 81000834017446539126980612) (lf 138001460822078) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 117111747289221) (lf 3326217) (lf 1116991671688314932)) (node (node (lf 53330676293661) (lf 101165002440724) (lf 53330676293661) (lf 53330676293661)) (lf 48933972369477) (lf 109962706092076) (lf 8855392020763685584954)) (node (node (lf 90068884532267569981440010) (lf 12348932166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101264032) (lf 116561923440716) (lf 9150620998433449492552)) (node (lf 1098979476296204436) (lf 1080994217999302828) (lf 8855355984270085161004) (lf 1117018059967381604))) (node (node (node (lf 1812111379) (lf 5903624711100845686792) (lf 1812111379) (lf 1812111379)) (lf 48933166964745) (lf 3178801) (lf 954873077803057206)) (node (node (lf 12013838499) (lf 118754235842582) (lf 12013838499) (lf 12013838499)) (lf 6376071239) (lf 123157382692916) (lf 8265042170506912530496)) (node (node (lf 130303739125901) (lf 972881980096708670) (lf 130303739125901) (lf 130303739125901)) (lf 57181383442500) (lf 14630600794) (lf 9150621000632472748108)) (node (lf 32438948806682) (lf 679987) (lf 9150611975841031946284) (lf 1130522262853320712)))) (node (node (node (node (lf 1409392645) (lf 1130507970812559392) (lf 1409392645) (lf 1409392645)) (lf 35738289045536) (lf 2007253) (lf 8855337974269622157364)) (node (node (lf 810733704834072708) (lf 882780298453483528) (lf 810733704834072708) (lf 810733704834072708)) (lf 13758931085) (lf 112157300195339) (lf 1117012562409111606)) (node (node (lf 125906229502117) (lf 87967910314016) (lf 125906229502117) (lf 125906229502117)) (lf 136904298930377) (lf 112162668904506) (lf 8855464081656258527296)) (node (lf 11215908654132681342992) (lf 135255434215590) (lf 8412526031313100505116) (lf 9150666041026793046100))) (node (node (node (lf 9740205138888510980100) (lf 138000118693930) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 112713432342723) (lf 7449862207) (lf 8265123228703135580212)) (node (node (lf 88521223348365) (lf 855785093665898508) (lf 88521223348365) (lf 88521223348365)) (lf 696403) (lf 116558702215196) (lf 7379562422871689527354)) (node (node (lf 11879620745) (lf 972881985465417790) (lf 11879620745) (lf 11879620745)) (lf 6510338139) (lf 12885770304) (lf 8855419050058031251528)) (node (lf 12550824083) (lf 61030076604459) (lf 981879282806997036) (lf 8855464099248444571744))) (node (node (node (lf 112711552966797) (lf 16845094982) (lf 112711552966797) (lf 112711552966797)) (lf 7822338331541218279556) (lf 3211535) (lf 981886979388424246)) (node (node (lf 12886220956) (lf 91264163037206) (lf 12886220956) (lf 12886220956)) (lf 48384216547348) (lf 123156845821996) (lf 981886980462428218)) (node (node (lf 102266125508770) (lf 12348883038) (lf 102266125508770) (lf 102266125508770)) (lf 7181492323) (lf 126457528238156) (lf 8265096220299510841420)) (node (lf 34088551858198) (lf 7449960551) (lf 954857686116761644) (lf 9150666050922397696102))) (node (node (node (lf 12013707411) (lf 74773770223624) (lf 12013707411) (lf 12013707411)) (lf 57729259970569) (lf 3227975) (lf 1117002666804314166)) (node (node (lf 15235113123) (lf 87967909806106) (lf 15235113123) (lf 15235113123)) (lf 6375923735) (lf 131953475846196) (lf 8043735284817523802176)) (node (node (lf 1062946280693907620) (lf 104460987465790) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 130307497435301) (lf 126458870415456) (lf 8486484175180238897236)) (node (lf 137451504287914) (lf 2007267) (lf 1116987273641803820) (lf 1130507969470382092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138000118136854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362592311) (lf 2023635) (lf 1080962874132054068)) (node (node (lf 46732801122323) (lf 720650714149552136) (lf 46732801122323) (lf 46732801122323)) (lf 14564270217) (lf 3285391) (lf 1117004865827602486)) (node (node (lf 12148056227) (lf 855785095008075808) (lf 12148056227) (lf 12148056227)) (lf 8120901717) (lf 13690830902) (lf 8265123235300205346880)) (node (node (lf 3288719399) (lf 6979928134) (lf 3288719399) (lf 3288719399)) (lf 1099008066820014244) (lf 15301689444) (lf 1008922871877861460))) (node (node (node (lf 10000375941) (lf 1130507971215212582) (lf 10000375941) (lf 10000375941)) (lf 106115221553312) (lf 8121024600) (lf 8412634130898297126964)) (node (node (lf 3691241495) (lf 74773770616840) (lf 3691241495) (lf 3691241495)) (lf 1843405) (lf 1117012562409111559) (lf 1117015860944044086)) (node (node (lf 10847144907794593103878) (lf 101166210727974) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 136354476007624) (lf 126456320278586) (lf 1116998268758081600)) (node (lf 16174817457) (lf 57731273498697) (lf 1080949679992520732) (lf 9150593986731289870426))) (node (node (node (lf 352267) (lf 138001461477438) (lf 352267) (lf 352267)) (lf 125908377182403) (lf 3195139) (lf 8412724202890844700724)) (node (node (lf 87971467526284) (lf 81368558288916) (lf 87971467526284) (lf 87971467526284)) (lf 6107586627) (lf 10469851164) (lf 9150449853951027707962)) (node (node (lf 96768164659336) (lf 972885284000301124) (lf 96768164659336) (lf 96768164659336)) (lf 53332690018337) (lf 119860189937736) (lf 9150593976835685220424)) (node (lf 29140413874196) (lf 58830449360938) (lf 8043618180232095678508) (lf 1080987063388291168))) (node (node (node (lf 918828892453707908) (lf 16845176926) (lf 918828892453707908) (lf 918828892453707908)) (lf 6912811079) (lf 3293467) (lf 900825483422728246)) (node (node (lf 2617548835) (lf 12348882966) (lf 2617548835) (lf 2617548835)) (lf 117112149942421) (lf 12080037940) (lf 1035930175990972474)) (node (node (lf 24741897609229) (lf 882809987951788094) (lf 24741897609229) (lf 24741897609229)) (lf 15369789603) (lf 126458065109076) (lf 9150566957436944203852)) (node (lf 16711688377) (lf 62129789796400) (lf 981879283881033772) (lf 1130493675550572552)))) (node (node (node (node (lf 1335443) (lf 16845226006) (lf 1335443) (lf 1335443)) (lf 12886466746) (lf 2056371) (lf 8412580087702768582708)) (node (node (lf 99516339626131) (lf 101164197167112) (lf 99516339626131) (lf 99516339626131)) (lf 12175328519691862294538) (lf 12080021515) (lf 116555346772022)) (node (node (lf 12148121765) (lf 855771897110446112) (lf 12148121765) (lf 12148121765)) (lf 53332287332425) (lf 15301640246) (lf 9150566950839874437184)) (node (node (lf 4228243495) (lf 7382745158) (lf 4228243495) (lf 4228243495)) (lf 57731273252903) (lf 131956831289446) (lf 8855464092651374805076))) (node (node (node (lf 13221666949) (lf 137999850209318) (lf 13221666949) (lf 13221666949)) (lf 124258908405955) (lf 136905708437688) (lf 9150503893848021368884)) (node (node (lf 85232590957989897477251082) (lf 7010429357724455305228) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1974497) (lf 125351439925259) (lf 1117018059967332406)) (node (node (lf 11879637157) (lf 91265773912102) (lf 11879637157) (lf 11879637157)) (lf 50033349713947) (lf 109964048269376) (lf 8043735289215570313288)) (node (lf 3959857203) (lf 66528037642341) (lf 1116978477548781596) (lf 8855473103149164445786))) (node (node (node (lf 42334217805837) (lf 138001460543550) (lf 42334217805837) (lf 42334217805837)) (lf 117111478853765) (lf 3318163) (lf 9150593965840568942644)) (node (node (lf 4228112411) (lf 720657311219318804) (lf 4228112411) (lf 4228112411)) (lf 14295916691) (lf 11543167020) (lf 8265096210403906191418)) (node (node (lf 1400875) (lf 118759604551750) (lf 1400875) (lf 1400875)) (lf 53332622901280) (lf 13422641224) (lf 9150611991234194735176)) (node (lf 1098979476296319140) (lf 15906676941) (lf 8043681230626878980140) (lf 8855473108646722584676))) (node (node (node (lf 2214731785) (lf 630578716367486984) (lf 2214731785) (lf 2214731785)) (lf 57729259987013) (lf 3227943) (lf 1026926274868150326)) (node (node (lf 6644129827) (lf 104460584468502) (lf 6644129827) (lf 6644129827)) (lf 1098995421161226388) (lf 112162266251316) (lf 9150666026733141884986)) (node (node (lf 97318390292645) (lf 104460987187262) (lf 97318390292645) (lf 97318390292645)) (lf 57731139264581) (lf 123159932829786) (lf 8855464088253328293964)) (node (lf 34638576050203) (lf 16175169712) (lf 8855446056262632734764) (lf 1130507969201946632)))) (node (node (node (node (lf 872488965) (lf 16844931098) (lf 872488965) (lf 872488965)) (lf 1581121) (lf 9224480056518695862450) (lf 8265042163909842763828)) (node (node (lf 117108525670533) (lf 855758702299824136) (lf 117108525670533) (lf 117108525670533)) (lf 42336164282380) (lf 94565113888779) (lf 1035947767908483126)) (node (node (lf 15369412773) (lf 87967239028768) (lf 15369412773) (lf 15369412773)) (lf 123709622493385) (lf 16643981366) (lf 8855446067257749012544)) (node (node (lf 62126769446957) (lf 7382827102) (lf 62126769446957) (lf 62126769446957)) (lf 16510673122) (lf 136355548954736) (lf 9150621005030519259220))) (node (node (node (lf 319495) (lf 138000118366250) (lf 319495) (lf 319495)) (lf 55531042054213) (lf 2056379) (lf 954862084163272756)) (node (node (lf 18143888236557) (lf 76970511777804) (lf 18143888236557) (lf 18143888236557)) (lf 16175079625) (lf 105563585773596) (lf 131948912394294)) (node (node (lf 11879637129) (lf 855777393997496362) (lf 11879637129) (lf 11879637129)) (lf 2048219) (lf 123158187999296) (lf 8265123239698251857992)) (node (lf 12148170915) (lf 13282196222757368004680) (lf 8855247897879028072492) (lf 9150666044325327929434))) (node (node (node (lf 95118293049477) (lf 138001460871230) (lf 95118293049477) (lf 95118293049477)) (lf 125907840311429) (lf 3178765) (lf 9150666023434607001652)) (node (node (lf 53330676293649) (lf 101165002637332) (lf 53330676293649) (lf 53330676293649)) (lf 46734814781461) (lf 112161729380396) (lf 9150539925943575281722)) (node (node (lf 102266125508770) (lf 118759604600920) (lf 102266125508770) (lf 102266125508770)) (lf 1859683) (lf 119860458373196) (lf 1080973869248757832)) (node (lf 34638307680295) (lf 62129856929895) (lf 8043735273822407524396) (lf 9150666049822886068324))) (node (node (node (lf 1812127763) (lf 828743704423596040) (lf 1812127763) (lf 1812127763)) (lf 57729259986953) (lf 3309887) (lf 1008916274136809526)) (node (node (lf 15235063971) (lf 118754638495766) (lf 15235063971) (lf 15235063971)) (lf 6376071191) (lf 125356405981236) (lf 8043699256020504772672)) (node (node (lf 97318390243469) (lf 972881980499361854) (lf 97318390243469) (lf 97318390243469)) (lf 57181383442468) (lf 131956025983066) (lf 1117004865827848268)) (node (lf 1126004372998078634) (lf 6577340466) (lf 8855473077860397006892) (lf 137997836861448)))) (node (node (node (node (lf 9463472261) (lf 137999447474208) (lf 9463472261) (lf 9463472261)) (lf 4362469408) (lf 2007221) (lf 9150485879449511854132)) (node (node (lf 954848892909928580) (lf 7969876220142187741192) (lf 954848892909928580) (lf 954848892909928580)) (lf 15906480269) (lf 1080976068271767563) (lf 1026943867054456886)) (node (node (lf 125906229436549) (lf 7969849213937586257956) (lf 125906229436549) (lf 125906229436549)) (lf 1117015867454554312) (lf 116560715481146) (lf 1035933474525855808)) (node (lf 11216124826914795126800) (lf 16510673062) (lf 8855247889082935050268) (lf 8412724223781565628506))) (node (node (node (lf 13490004101) (lf 138001058758704) (lf 13490004101) (lf 13490004101)) (lf 117111478853827) (lf 901214) (lf 8412697181293080428596)) (node (node (lf 87971467526284) (lf 101164465569804) (lf 87971467526284) (lf 87971467526284)) (lf 6107603027) (lf 119857237147676) (lf 7822284280641524072506)) (node (node (lf 12416491657) (lf 104465953521726) (lf 12416491657) (lf 12416491657)) (lf 794719) (lf 131954281152576) (lf 9150566955237920948296)) (node (lf 837768498751226002) (lf 58830516477995) (lf 1008900880973873196) (lf 9150612004428334268512))) (node (node (node (lf 94568470126724) (lf 16845176902) (lf 94568470126724) (lf 94568470126724)) (lf 8412634141899923931268) (lf 3244303) (lf 1026922976333217846)) (node (node (lf 15033704604) (lf 104465953177622) (lf 15033704604) (lf 15033704604)) (lf 46734747664404) (lf 125355869110316) (lf 8855419042361449857082)) (node (node (lf 12483649698) (lf 12348932200) (lf 12483649698) (lf 12483649698)) (lf 7181459523) (lf 136353133035596) (lf 954875278302806092)) (node (lf 30239925518358) (lf 7449960495) (lf 8855392013067104190508) (lf 1117024657037197418))) (node (node (node (lf 14161191059) (lf 7231844327605877866504) (lf 14161191059) (lf 14161191059)) (lf 57730333745161) (lf 3195211) (lf 1008918473160097846)) (node (node (lf 1351717) (lf 107764488110106) (lf 1351717) (lf 1351717)) (lf 51682952757318) (lf 136351522422836) (lf 8412670166292385923136)) (node (node (lf 1062946280693907596) (lf 972885277557702724) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1099008066820260036) (lf 15033253984) (lf 981901274113589332)) (node (lf 1564735) (lf 2007251) (lf 9150666019036560490540) (lf 137998105133068))))) (node (node (node (node (node (lf 1204357) (lf 138001460477974) (lf 1204357) (lf 1204357)) (lf 4228341815) (lf 2023603) (lf 8043618184630142189620)) (node (node (lf 29139004465157) (lf 855785093397463048) (lf 29139004465157) (lf 29139004465157)) (lf 118760746287240) (lf 3252619) (lf 981901273039798326)) (node (node (lf 15369281699) (lf 101165807747104) (lf 15369281699) (lf 15369281699)) (lf 6510288969) (lf 14227767350) (lf 8486484164185122619456)) (node (node (lf 4228259887) (lf 118754235842630) (lf 4228259887) (lf 4228259887)) (lf 1892455) (lf 131956697071716) (lf 8855446078252865290324))) (node (node (node (lf 11074117765) (lf 137999849930790) (lf 11074117765) (lf 11074117765)) (lf 5033746499) (lf 991336) (lf 8486421107193269551156)) (node (node (lf 50029725442067) (lf 972852293282758664) (lf 50029725442067) (lf 50029725442067)) (lf 1974477) (lf 1117012562409111563) (lf 1035953265466703926)) (node (node (lf 88859811120685952352403462) (lf 855775193363628070) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1117015867454554312) (lf 12483117114) (lf 7822338331533634011208)) (node (lf 131954281685164) (lf 66528037642343) (lf 7084387479601361141788) (lf 8486529214475047567450))) (node (node (node (lf 614411) (lf 138001864130628) (lf 614411) (lf 614411)) (lf 117111747322053) (lf 3227907) (lf 8486511179185817124916)) (node (node (lf 2214846491) (lf 7010483405318030360596) (lf 2214846491) (lf 2214846491)) (lf 6107586579) (lf 131951865233436) (lf 7822320309438543102010)) (node (node (lf 101166211170440) (lf 107764488323140) (lf 101166211170440) (lf 101166211170440)) (lf 6510329944) (lf 123158724870216) (lf 8486529204579442917448)) (node (lf 3557064724) (lf 16175177957) (lf 9150422824656682041388) (lf 1117015860944126048))) (node (node (node (lf 9961448981879765155846) (lf 16845226078) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 12027736542807803314182) (lf 3178785) (lf 954868679756480566)) (node (node (lf 6644080675) (lf 104458302767126) (lf 6644080675) (lf 6644080675)) (lf 119311307415701) (lf 102266661453876) (lf 8855473085556978401338)) (node (node (lf 26391299309604) (lf 972881979022819390) (lf 26391299309604) (lf 26391299309604)) (lf 15504007363) (lf 14227947604) (lf 8855446073854818779212)) (node (lf 136352328261812) (lf 7584202800) (lf 8855419034664868462636) (lf 1130496974085505032)))) (node (node (node (node (lf 1597587) (lf 138000118136858) (lf 1597587) (lf 1597587)) (lf 12886466746) (lf 1859795) (lf 7527172400960118521908)) (node (node (lf 117108525670547) (lf 972878683709308936) (lf 117108525670547) (lf 117108525670547)) (lf 1679437) (lf 12482723851) (lf 1080980466318344246)) (node (node (lf 11611185285) (lf 882793492593016864) (lf 11611185285) (lf 11611185285)) (lf 66526963769429) (lf 15435874358) (lf 8412724209487914467392)) (node (node (lf 7449468967) (lf 7382827078) (lf 7449468967) (lf 7449468967)) (lf 61029808365607) (lf 136354877866086) (lf 9150611997831264501844))) (node (node (node (lf 13221798021) (lf 137999850258470) (lf 13221798021) (lf 13221798021)) (lf 1613893) (lf 1121531563521802424) (lf 8043735278220454035508)) (node (node (lf 85232590957989897410068490) (lf 666609715362562060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 15101173961) (lf 1080989262411497483) (lf 126450951569462)) (node (node (lf 12416508069) (lf 91266445197350) (lf 12416508069) (lf 12416508069)) (lf 51683154083914) (lf 112163071557696) (lf 8265096218100487585864)) (node (lf 3557187603) (lf 62129454227529) (lf 7379508371979579588652) (lf 9150621008329054142554))) (node (node (node (lf 80999653353768227677749252) (lf 138001460576318) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 125907571875973) (lf 3178761) (lf 8486529193584326639668)) (node (node (lf 6375596059) (lf 738671707715567636) (lf 6375596059) (lf 6375596059)) (lf 14698569923) (lf 102266124582956) (lf 8412670162993851039802)) (node (node (lf 58827831877675) (lf 12348801094) (lf 58827831877675) (lf 58827831877675)) (lf 6510280736) (lf 131954818023496) (lf 1035937872572366920)) (node (lf 1098979476296319124) (lf 15906676909) (lf 8265042159511796252716) (lf 9150621013826612281444))) (node (node (node (lf 3288473609) (lf 5903588682303826657288) (lf 3288473609) (lf 3288473609)) (lf 40136939708425) (lf 3309863) (lf 1035933474257109046)) (node (node (lf 11208532131) (lf 6979895318) (lf 11208532131) (lf 11208532131)) (lf 1098997070629994644) (lf 116560312827956) (lf 7822320312737077985344)) (node (node (lf 97318390292621) (lf 972881979022852158) (lf 97318390292621) (lf 97318390292621)) (lf 57731139264549) (lf 125358956118106) (lf 9150611993433217990732)) (node (lf 34088820293674) (lf 811091) (lf 9150593961442522431532) (lf 1130511267736879112)))) (node (node (node (node (lf 1409359877) (lf 16845094938) (lf 1409359877) (lf 1409359877)) (lf 4362584112) (lf 2040053) (lf 8486403092794760036404)) (node (node (lf 117110136348821) (lf 855758702970912776) (lf 117110136348821) (lf 117110136348821)) (lf 5167939596) (lf 981890277923356679) (lf 119853881704502)) (node (node (lf 15369281669) (lf 87967910117408) (lf 15369281669) (lf 15369281669)) (lf 136904298930389) (lf 105565599039546) (lf 8486529200181396406336)) (node (lf 62125695672337) (lf 135255434215590) (lf 8855211860285916020764) (lf 1080980466318524500))) (node (node (node (lf 1122313) (lf 138000118399018) (lf 1122313) (lf 1122313)) (lf 55531042086981) (lf 2056429) (lf 8855392017465150701620)) (node (node (lf 15944730714125) (lf 7010483400919983849484) (lf 15944730714125) (lf 15944730714125)) (lf 131956429390024) (lf 109961632350236) (lf 136347495776310)) (node (node (lf 12416508041) (lf 855777395071238186) (lf 12416508041) (lf 12416508041)) (lf 16779010258) (lf 125357211287616) (lf 8486484168583169130568)) (node (lf 12148170899) (lf 13282196226605860028488) (lf 9150395803058917769260) (lf 8486529217773582450784))) (node (node (node (lf 112710479093893) (lf 138001863524420) (lf 112710479093893) (lf 112710479093893)) (lf 125908377182341) (lf 3195149) (lf 900822184887795766)) (node (node (lf 10625756950164884652048) (lf 101165002719252) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 48933972254741) (lf 116559775957036) (lf 8412697184591615311930)) (node (node (lf 11544125602) (lf 118759604682840) (lf 11544125602) (lf 11544125602)) (lf 6913040483) (lf 123158993305676) (lf 1117002666804592712)) (node (lf 34638307581975) (lf 7584211051) (lf 8265096202707324796972) (lf 1080990361923174502))) (node (node (node (lf 3422773267) (lf 720650709317664776) (lf 3422773267) (lf 3422773267)) (lf 57730333745221) (lf 3350935) (lf 1026930672914726966)) (node (node (lf 11476983971) (lf 855771894291628058) (lf 11476983971) (lf 11476983971)) (lf 5973270551) (lf 126455917625396) (lf 8265060184905422045248)) (node (node (lf 130304007577741) (lf 104460584730686) (lf 130304007577741) (lf 130304007577741)) (lf 55531914428452) (lf 136354072559706) (lf 9150666036628746534988)) (node (lf 137451705688242) (lf 2023669) (lf 9150620983040286703660) (lf 137997836992520)))) (node (node (node (node (lf 10000343173) (lf 138001058660388) (lf 10000343173) (lf 10000343173)) (lf 106115691323553) (lf 16712130791) (lf 7822338320538517733428)) (node (node (lf 954862087519248530) (lf 882780300735184904) (lf 954862087519248530) (lf 954862087519248530)) (lf 130305886822541) (lf 1008922871206674439) (lf 1035951066443415606)) (node (node (lf 8412526040113556504708) (lf 101166210400294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 123159866671304) (lf 119859250413626) (lf 8855473088855513284672)) (node (lf 12953460909) (lf 135255434215590) (lf 837755296490635292) (lf 8486511200076538052698))) (node (node (node (lf 13422895236) (lf 1130507971886301232) (lf 13422895236) (lf 13422895236)) (lf 125907571876035) (lf 901182) (lf 8486484157588052852788)) (node (node (lf 10738704532) (lf 855760899712466956) (lf 10738704532) (lf 10738704532)) (lf 5704933443) (lf 123155772080156) (lf 8043645209526441345082)) (node (node (lf 12416589961) (lf 104465953570878) (lf 12416589961) (lf 12416589961)) (lf 6510338079) (lf 136352327729216) (lf 8486511190180933402696)) (node (lf 1482805) (lf 60480320979018) (lf 1026915279751790636) (lf 1035951066711900256))) (node (node (node (lf 112160656171140) (lf 16845226054) (lf 112160656171140) (lf 112160656171140)) (lf 8412670170696942895236) (lf 3293455) (lf 1035930175722176566)) (node (node (lf 15033958561) (lf 107764488110102) (lf 15033958561) (lf 15033958561)) (lf 48384216432660) (lf 126455380754476) (lf 9150566947541339553850)) (node (node (lf 1417261) (lf 7969876249829001691198) (lf 1417261) (lf 1417261)) (lf 7181459491) (lf 119860995244116) (lf 8855392030659290234956)) (node (lf 12953526453) (lf 1974385) (lf 9150539918246993887276) (lf 1130480481410842632))) (node (node (node (lf 115460667506835) (lf 720650711867850760) (lf 115460667506835) (lf 115460667506835)) (lf 14564270277) (lf 3318163) (lf 1026932871938015286)) (node (node (lf 29140078338083) (lf 12348604442) (lf 29140078338083) (lf 29140078338083)) (lf 1777753) (lf 12482723894) (lf 8486457142587358347328)) (node (node (lf 1062944631225090188) (lf 107759119417412) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1099008066820260004) (lf 131956428636256) (lf 8855419056655101018196)) (node (lf 35738356244535) (lf 2007219) (lf 918833285130797108) (lf 137998105296908))))))
set_option maxRecDepth 524288 in
private def p16785 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c03a8819109e0eec412881908661024200839f109a0e443d54075886a10cc027806703da1b6c2048401073e1b641ed882f10aa217a033c00100de0624000806903221214000806902de048c027840908020e7c144839100ce10ec13a886480cf10cc3d5873707ae0aac063400388ea1afa000c45f00f201d409380430062083c03b80e313a6060c033845b091611f402780eb00ea049c0218031041e01dc07189d30306019c22d848b08fa11c4230804f03da02bc0568003000201cc058815102be058c0b0804304ce1ff421d805d100600ac410407580f2038c4e98833024e010c018820f00ee060c033845b09161184027807481c701e4093804300620634033845d090e11b422d848b08e2118422c8489089e083c07180ed03da20944ea881881db1004204839f009e010c21984350db602bc05686d9000201cc05883db02a2200c076815f02c600b402e880081c71004204839f031a049c107804f008600c4219843503362094419881907221eac22680e307ae056c0af819c844f10ec415419b824e010c018818d00ce116c245847d041e10d40cd883b13da099a107c45f00ee06220cdc15902be010c018804f08ea066a0c4c83f019b210c21d8840818f10cc3d883db0f5901de03b80cd018e083c0934077886a084c03b807990be213421d885a80ef10d4109807913a6010c01880770312019c22d848b08fa01e44e9826680ef01e44e9804f008600c40c4806708b6122c23e8077106603ae40c8227109d01de021803100ce116c2458461009e10cc21a8077087603aa133c04f0086219c41c8861044f089c1464127819a033c428407988be01e442880cf00f220940218031109e21340c68819044e0e44033845d090e11ec133827510a501e60c68289081210041cf8079105610ec4174079819a010c018806708ba121c236804f086610d403c83910db207b4103843b1072275c0934079819a010c018806708b6122c230804f086610d443380eb00ef27bc0f686db015e0ef403c807707e90a2642d843b10bd05be411816f0ff1075642a882e83231fec0b78832818f10d406382131035054e21a89db0dcd048e41d816f100103ae22e848708da20ec4e9882f03fa0634018846501ca048c074c1d71019013e1a088670812100421a8861009e01b40378069103a21043ff820f10a205bc41c83bb03da216c1ca886507121b92029c82b10ce1024200843510b60e7c1c886e4809f0d04430804f08be2142027c34110ce010c01880cd0322019c22d848b08e2013c4e980eb1071013e1a0886700860334018819100ce116c24584711056013c41c83bb03da03a40a9404f868220ac4338043019a00c40c88067065a013c420805307c22192053c3b907e9014e0c8806708ba121c2368435033a057c0ad80e3089a048c1c781d4809f116c245844508b2122422a8341008600c421a816f02b205743ff815f01c60054029804f0512029c0024855871a21a240cc45f10a903b6018885f01da215a029c01500a512164e98484901727c4433447f88fe218a32dc43b0cb5121641989eb107111fe21d886081d707b41dd80ea8317202c195880883130624419818b10a901d6242847f015e01d440c447f83da11fa4f8c2fb10191ff63fe880106560a361dd828c93df10ec431485983d60fd223fc859100906260c4847e81db0064137803a81d7054c19680ed01d60fd20c3c45900cd060e0c18187106506360c6818f032220920c6c82f031a21524f6c43b106527561c889d483ab07541fa444d889a04924f5c43b107511d610284748d7f10cc21a8669040e1afa232c83b08ca20820c1c189030620fa32dc3bb10c111fe0c8883a88eb10cc21a82010cb5119607889ea84170334021820a82df10d40b781588417082c055847508fe11924f5c43502da056a4f4c2070d61279e16187a786720cc23b5c7a705161daa225c47f08952066405843b1019205e0d681c29027117c40988190876205a4f2c33d088107c60d8820703e1278e15e83f493c31fc43f0446b835a0702228c46b090e11424efc35101bd216617d88388e3b1c741ec880e803f007c01f447390520e4442c44578916115a0cec473033921761c8838b10b9277606c822493b710d41eb86e493b3117403349d781c605724eac0e90249203e39183db0e3d12160218045101d118e242846293a710d44e8c0f702b9083e21a821f041d119e23380d688bf10d4109444d88de019c226845e8337066c239c06708e6122422c49cf8616134a4e6c115137123c620d824705d123be47888db071623ba4e5c41703ca10b2215c417063210aa17ec26505f9272620b842c81eb03d400949c7882e10aa4e2c43503ee07e40dc815687f710241fd8438938708140ec49c1860626fe15d82d8937b001c007825a81e703cc07881fa937707ec0788156937310740ef81cc8ee326e43b883a1075a1dca3b8c77707461dc24dcc76f0eda0e9c3b541fb886a07ea4dbc1b3039903d607980f5082926d6142803e88630c6c21849b3882e10c23f8c7f106561fd24d8c41d022a0e124d7c281007d26b608e810b00250ff620583fd087126ae145832e93530a2c1e149a788160ff44d2c3d108710cce145833293470c24182878693430b2c1668012933f06541f4499d836207fc0f7499b81ee04aa4ccc33905860cba4cbc19502cd) (q (ReplayFast.packedGroup 6 0x19c21c427184e209dc44d427d85f623ca13cc27912fa09f44bf427984f20e62416c26f04ea09cc4c0426b914609ac44f482b879610e21cec8a1113a09b445340c78832031a1ccc27b130d099e1b081ec81ab03541334185873a100c1cc40b3816623e405b88b8816702e405988b481cb03940c24829905221cc43580b510e120a6414886f016e21da414c0b9016621b2413c1ab0ff120961e381ce90470f3c21c482187b210f240fc81f125e24b41c48930903f207c4c5838b1319207e1c683911329207610284409037064c0a24475879e046c23a816e830b0614133401d803a00fa40cc0a90661204e21a843890230c64478480f846a20361ac837290170cbc1f783be85ab0fbc16a83769013030405f802500c1201e1b081ce900b06dc04881d0865f0cec197480387aa0d6c1df417d87a2016c0be424f847e093c0094801840a08623ffc10d02f11ff608681828ff70c4c21447f986b60fd23fbc1b10feb081c0f747f3883e27223f8c08105b91fbe11b82d88fdb0f1c21c47eb851626623f4c31503191f9e0d581c28fcb0d641ba47e38102030a3a8c359029e0a2c1e2474b8ea21d2c46380b7116d1d463a888f68fc3107421c47df857a0b6a3a8c8c3017222ca3a5c0b3016a22b2372c02900c11b7e1ed843e83df053c0f740f981f203ec20a415581e20552010c021007d1b6e1d883ad0ea11b5e1d383ab07461d2a35fc35906ed196e0ca82168b8b013414b45a783fa05340a8417782ee01822cfc14f07ae24da245c05b01890fae0fe83ea89130aec18082da890f0d5c1ba4485833e0892241c1e51365028e086816e813f028c003809e89030f5c21f447f881e073a131c2c90319096612c800b04c511f6204843888f7271c20181ec88ef06ac0e044758822066a239c2c903a911c6164818a88df046c0e8446d80b6030a234c1a507d9119e187842888cb092c0c84461822a060a22fc1ab040a076a22ec2510335116e18282da88b30f5c1e1445781b2088a22ac1fd03d5114619e8346889f0d94009444d834a0892225c095031511261b283630025111e1648136888b011c02283c28887025c0e8443b860a10a221bc11502dd10c6125818c885f06b40f9442d808e010414943fb808e01141de43f9861210a21fbc19f04410fae0688222877b0d641e2439f8052017a037c01d00bd014e0378052870b0fdc21c4383883610e21c0c22904b50bb60bb82ec86ff100c4e4437d87d610e219bc3c90871035e04e80a300f605ba028c0d700a2115c234433588a2035a196c4170871061e0c3846685df0234082801285db0a7403042eb84920f34174c3fb039d0a3614d8060845308ac114841485130af411882d884cf00d422640018002278201dc417086100c6018803a8157010c0554051808201420fcc48703f1089e2438480830f12240c341f7891207da107c47709050016224800483f3111c00241f7888600120fac41f085507b620c837e83a310740e841eb886a07da0eac41b05d5074e2198334839f10641be41cd88320e120cec4190701066e20c83828323106c177418d88360ba20c5c41b05d9062620e81ce830710740e9416f883a07320acc417085d054e21a81f882a310d40fa413788660cda09ac41f138d04c620e89b6824f00043fb412580021fd2091c0010fe503b600087ee81d700043f140e980021f7a071c0010fc1033600087ec818f0f3421c40af87a205ea01cc031007101e622f800280df0014225846e80cf00043f540038002000c03387e1026e2042033c0030002019c00189d3086e01e4057806f026e04c40bd884903da10cc21a883d10960cac2e28161103d01be05781ed00f2000c4e98001018e01bc09787ea80df00043f48433086e10d43f2817b00dd031e00087f0815f000c4e980010fce04dc4184079800604d400081330fd5019e3f681371089000e409800300ce01e442740ad804626ba03cc8510656206441f8409080210dc1f6839710a60f840634075865a0fd2033c47f00ea000c03380cd087620ac2048401086e0fb41cb886507c20e2c407820102a5019e033886680eb11fc001822100ea089c03a80cd0812100421b83ed072e10ec43283e1071627a40a9407580020fe42198409080210dc3fb882f10ce04f419583ed072e0dfc43480e90d2a1a641d0869280df05842e24053806a0492001c003000201ba001c003109a201c17d8850809f0b0c4d5400388fe10d4027815900ea014c0014075880210241cf843300ea20bc413882b105a0cac1c4869480eb10cc03a869510ba202c42f4075886a0cac196886710ba1abc32f83b910b1000e0cf800280a70cac0c581d71055013e000804f00ea1fb2027c40108120e7c0278813086a07b402988291012218c23981d70cbd014e0278053102501de2cf82050b4d013e4098833106e208c40281d7107610cc2048401086a20d41cf804f0cbe1a5435781eb065a029a03ac13f1089014e0f68075077610ec0294075880210241cf885f10ce0cac219843503da10ec0ea86d880df1f8409f881080cf0cac00140018002204a027c83b0722208a000c45f000201bc0c48067009e10cc204840100ea2064427884d0776214c1ca83890f5501d60278067086610d40f686db0cb6013c03a843508660fe42048401086e04b4099837f10d20e5421686d70db20e8c36f407580ce) (ReplayFast.packedGroup 6 0x3ea53fc0090022096a53cc6f104621bd2393c42906261c9c39689f70e6121ae145886a8f4f0af43d34a6b822e0732513c9d5079a03ce0e781ed048603cc53c4057879a015c12a82a093ab10441b28a2e8c231e9415e878885bb0b743c4449989321874326830d0c7112664ea8499062618424eac615062218c233ac689062219d2463c5810aa20c342b5486390c60c04184856a90c7231c1828862918f1e24185872e90c70c0c3a2433593aa0cd207dca2f01f607ea428c35b07aa0f0219ac44706690d5618384ea866b0d544288355086a298c15b83cd066a025446381ce86ab0d545358a2714fe025c431842915030c242794a7f8316103c0ce8a41822e2902431c6530c8618b4145886294fb06cc4dd4a7b94ea07aa53cca75145d29de185854694eb06e40dd801294e71a6c34286b714df0ce44d54a6d8f8a17ac32d87128fdb10643f64355888e0d524fbc28b065d0d561aa89d58496094424e82b686ab27dc5368355093a27545378a7187ae2812537c7b3067a20841a389e90f5527563d8833d141e1eb41b0819d13aa1a624fbc35506760d1c17f818d082627da536c3f906a9298615c83f314c129ae1e389fe94d30c2c2144a6783520702531c3c706590d561aa856c94b7101417089c6918f103c1b283630b9f231c0c5435594c60d542e7849d14be09443b38a5b0f920a2c1df88530f81298e1aa849d144e298c52fc3d7116926a61eb8a5f13511bde37b882f0cf9298e4258766944f0f344ffc1cf13fe07322e7c49d144e08bc128824b14ce298c14586a108b2109c0d483b303820a540b285ce94c7298c3954a678ece299614582908d430a2c22c814d02a207f42404355893a1f143d08a650f8e0d0416186a1035611041fa81fd06aa20843df841f072e21040a94a658f8a289c125874114c70ecc1858424944f10a451382ff081e06440ce808110b112761e3849c94bb20bc3484687905e1a1a451c3cd11450cbe19d832f07de0f1452e844094c322840c54a5f890229760a68a2894b71e8c38a86a314b30d0440e4807879a201a52bc3cd04a2201a52ac1ab0fc707140b580490fc508760e1821d14a7020406880be94a310641e68812949f11dc07e819c949b0c042284a4b832a0f9a524c3610339291e128824b056d291619d882094870f6450247558eaa0eb41d987488eab1f441d887549483041c4d04a3f84a228f61e681ce947717ac3dc8a3993c21a8251bc3cb102528d60818a1c94670cec40e4a3193c21a92517c15703f528b61e4881294570f244614a2983fa054a513c18d144b0bfc2144a1d838a28741bb4a2381021f9a510c365020e07b250fc365021207b250ec22f0102062a2d9c625009a16ca3e1c3bf0f85286e2ed810308ee1a3250cc205042d18ce1df8632942f0c243c14a1587920cb2509c3f5035619f2508c359107e16f2323c3bf0c8d283e1ed843c941b08c4186806c938b08444e24a0b846e0b72504c1030fc9281e2038411072922c617d88b0940b0cf421e444f839a07b412a844e940706941104227844e2762500c30d08a127fe20889ba93fb08bc4e049fb8d4a27842f749f9867a27de0f589f583fa11024f9c20513c927c6081881493df0c6c4e349ed804e01924f5c1ab138527a617f813493c3040c23b49db880e272a4ebc0fd04cd0efe1ad83db077d27560d5898c93a7064c0bd49b7811226be0e183f305b920b6416819a931b03f40e0498185a204da4bfc2bb05b925f615d82da926f0aec3f74931867a0d22497c9e50f8d24b6088817a91ef06ac479c2c307e9232e0698578918f023c00948c38836204a45cc341088122de06984c4916b0d0421e48b3875a0ebc3ab444b84a6112a456c0d10431228604081c290c71954450864c81f703ec431489b8c5e226c31a48a7861e0c443a048a38492201a24ec435093922862468642913f0924405489d86ae0e841b944af833e12ba44dc637091a18c2436c86d0f2d0d2e069834a90e7105c4094871863e26ca437c41f072904f609e813f030121b61ec87908f270f5c1ed879290d70af41974869811212d222dc2bb08b5219e1eb843c90cb0c0c2a6445b8112116a431c0f103d92186219843890bf02243f3485d81120b6a42dc3d9087d216607e81c690af0eb421348558112070a3dbc3ab0f6d20b61aa83c4902b02240e3480b8222073236dc2350d7d12be0888180895b0ebc407449d883210e224dc08901a6232a24cc30d061e1872177c11305dd09e64168278891b0f5c405446187461b6a216c3a1090d011e0ef84608087010c023881487f706cc0a8404586b60f12020c48d085a011c0228041078e0f3424d8459093901060208499079212bc2568047008a1162020c04107f60f4442a4041808a010424ac10302d50fee1fd849490ab0fec24d4853883e272a428c319031a10144e3484f846e1afa426c2370b89212e1a0804e8f2b0ebc1d483b30f9d1dce1ec83d70e9d1d4e2a883a70a9505b60fd816d13751d363ca82370ee51d1e1d083af075a1d4a36bc74d0dae1d1a424c3690025210e0fd8212908303dc0ab40ef81de04aa41fc1ab07e901b615e82d8807303240368017007120f609c81ec907703240368038907310140ea4837881e062a23fc251066b11fc0c54039866a00e241ac3c7100d20ce0a7899c87270f641c9483187b220be102843e8733))) (q (q (ReplayFast.packedGroup 6 0x2972036c057066a012c036843b0f0901b602b83350096108c00282bf03661a842ab405794a2012c19a805708ce159a02bc04b084600140d98a83066a012c211800500ae01b40d983d708ce175452589cd0df501b6233877e80af0cd402584670676219c061875e8097012c2be804b00ae0cd43cc87b3060202aa02bc057032e13e2025c10100da06e400285e90582012c3da42c183660f5c52589cd0e1906e602b819709e1040652881b900da04040028769009606cc35087c8820301b402b819702010a260d981e101ed06fe19d8440837329440368335037206fc3b0828b091a012c3cd41bf83720cec0368289009606fa144c1b9091a089e145855c837f0af44d587768373015c19a8197044e0c0419d834901a220220cbc1b303c610da0b4c115033901b6528806c81ef26ec0b7406d866a01b40b4800480db0b1c0368057066a03dc0b4862281ef0cd4036855300da03dc500872881ef01b407b8057032e182419d881d0bfd065e19a816880db0a3c19a805700da05a60d98a8681f7024c08e81d080db03ec30a86490c6218ec118828b00da27a432340fb81f60a3c0b482270c6905a650689f70c3103ee3178a010c2503de02b833514a203dc07d86150c4618c431d8231060601b207dc1690c4218a419d80fb10ce18aa0b4c169032e283431a828b1136054c31941978c320a2c24683bf0c36054c30b41698c5e022c30940f783c221c2039c009001a028202bc1bf0512015c03989d5139607942418407137628bc0fd819d01ee0a0c0a34073866a2944039416383ca11320a9c3c701e7107c13380d585822722061c9f70efd01ce4ea8a870352070c0e0808101fa067454280290185015e0e9815305120cd40b482dd03720e1c20f805708460dac07983b501aa0f5c222816304d2118c2e48669092e219c21f833f07c60f9c104819700e5058e1eb84630b921bc437a8a79061a0a5c16c83e707de058c1e04463905e292c2dd40d58d32179c251870b0356035423b43b58efe1bec1eb868681e70cbc19d828b01e6219c3af41b985ba05a40a982c7076a118c1ed835b037210fa231c7ad0d2a1c1c22cc3d7105d0ed6197833b0516283c37c881d0d010b76144843514c50b061b0812f073503fe19e8a0e81ab20bc40e89c3100203fc1ee833f01a9087620389c882d3054c144833505ba05a420f83b501e61ec438485e5043a1a5a079c2bd0676271c17f82db14a60d2202bc361079a015c079416985ba05a416087b10e1208742f242c186760b021dac77d0e0228cc346435f842207aa162c19507c90b06160881d0e3a10f2160c6b510421aba0fbc22f05b105a634b86b5148a1aba0a9c28902d203ec16282c102a626a40e9856c82a70cd4144816914a203ec16282c107ae1d6c433843f03fa074c0a98763029a07dc195845885830a240b48a5101f60b1442982c0858b1f144e58407083e07ac3df81fd10b50b060e9835e81f70f1c4ed80fa82d30b040b481d3058906e60fe81b8858b0b7419a83b508c60f5c37b89a90589118e16e87a30ece0af41a089aa876b1d6c3c389a90ef10d7e3d187670f820cce14583be85bb27541e380fb03da06a44c6416985ba074c2f587130f8a065419a878513aa1e8415e8333029a059c0b480fd0092067411787f101850cce0a981fd14d90b7619a8785078e012c4ff89fd0e810b1e1e689ff04aa289a0fbc2bd03ed0b1652e870485830a2421a83cd06590afe4d184288513074c0024239810202fa10ec1ab032a08720dcc153029a0f02002c0050372190c19a843b0c5d06e619a8005037218e4528862d0c9a0af453786528373294400281b9066a08e423387eb0c3d08e619a84670c69089e4fb861e83730cd421d86308203192431189a90c96012e1e380fb13fe06e40dd824e800b0cd4528804b000a1e043d28301066a00143d987810d360aec0d582d90ff208bc04287ae80e7089c1da400580e608e4180807304720a2415e80b103d21da425584a90bde1a9423b81ab020203fc00281c285130c043e3423980e601b411780ab04721e9c3f582dc84731da414589a90f8620d43e440ab81561f1a039c3350f121e643f587608097012c0398467066a157a039c33508761de2025ca51009610ec03941f9878e099a0fbc3410661033e1e381cc80e70fe419a826901620dac0f484a1093e175c3c2875b05161a240d581c30382040407f800507de0b1416383c503ee059423c8239052900164d583f50666033c1ae80730009012e528804b066a12640fc862d0c3a18e4144864283f3012c19a84990851012e528804a811708c44e0408586c2293a025c3350e4e0214233835f0e7a1a6c3d984a5094e17a43b2830d046206ac16c82df052e0d1c1f782bf0582022c025833f038203fc0b281f907820f744ec435f8f4e0b74506886b0ead0b763ba8685065e0cec0d58075077210f2055c33b068d021619a8727016207a433a86a50ed21d1425584a90c221e943e38a89035608c44d583f505160a5416e80cf06be0d7400d8085000b02ac23180048ceb10a418888a70cea1cac39a828b135206ac1df874303821cfc1e389d68e4f1cbc393872d0ff61e02393c7270f3227dc3b0472f8eb61e2439787790f0a0a2c214842704ee0a42544c7690c221e9419987c6950f27544dd8a2f0012004412d819c950b01840614a83878e) (ReplayFast.packedGroup 6 0x81c333430b840a0804331407b80f601f420a42bd860a14c202bc0c305fe015c002828981b20d4a0d4c8650acd015e00282b30186001402b82af139e030c02b82890352001415782bc8513015c0618005055e0a24182830b07250af6185854f0a9a13ac1d68a0885130c14185873082c30c14185854280af015c15e828902c2172c2fe84590b8505861448005055e0c344f086b902c219ea15ec0c305fe0af41af43b58826063214ec29d0ad50e4e377873308b219ca14ec3030aa1030e4e2800501860a7419dc0d910110a7621a8005083610e406c829d01810ca6471895505f62532186c6550b6e058430e4289851217ea16bc1490042050a0ddc3a50fb506a60d982d6832f077c22640c38852030a0b1c32f02dd030e06181630352104c09b859306b223cc2bb4163832e001421a832d07a6058c0d981bb0142101c4ef89c6857b101c4e34197857a00140d9840713de128415d8196857b0ffc0028a2d036606a418684a3057a0cec1578328857b0af41ac83f4867707a428443298c8212b4309430d87fe001451681b3080e135c4e3831b09de0cec186832886772784339432993c21a3a0b0c3af07ae05820cbc2d9046a065a061c0c306520cec49b855c8677030c2b58329800a10d419683d306be058e06c81628187030c22a81d30aed0afe0f08222835f107c4f740c388aa10d40028a1506be074c4e5841f055e030c39c87b10f560ebc13283570725030e06181af0f5a029c39d41af835e178c2e683a1101d06be1eb807502c20ebc0f2803b0e6d030e2ea877f00ea214c3bd40a7846a0e94406407587420f540b04005818606bc0618075000a029c3e98309000a01d406180a708521f4a105c1ab07f610a2053c3f9000a030c03a80a70416104c09b87a9067627dc3b78a2b10ce1f52105c0c307b9059e2d3821681870afc0b381b30186192451c85ea81870afc0b384130186082c17f818d045e0ca424684da841710a4105432982ce06cc15f84f281870ca41da82bf093e030c2eb85e1057a2842061c0c307710ca61ac82bf02ce06cc0d48631093e278c31d42bf80ea0ca415f83090b250afe21484a7065201d42fd84a502ce104c15f44a78652059c0d980750852194a252c32902ce06cc05383b5061e128650d8634893f128c0b3448d82061afa1fdc2ff11420752194c3f9041701d4105835902ce0ca42e184a311ee17a2194c20b014e0d640b381a9082628d2105c167036612820b3c32902ce082c0028a3a8417059c26d848d06520fec1058428892f0d9c424448d82ce01d44fd832888ab115445c40c38206030a1fdc3b5014e059c1f943b58852029a194c3fb06522a041da43fb85ae0ca40b383b507e70c142b043bf8482062a1dac4290653059c03a864d00ea029c04b81d1092e0fea105c2ff0206071c35f80810415059e1fc8166857f040c0e381c101020fc41df818a841708bc0c8416780ea0afc24684a103f60534105835902ce040c47b85c2841717ec24f86b682cf128419480a7083601d41ac87e50782059c23b85c282cf0ed40b383f303560f845398a2d0415128603a84fc891b029c03a82bf088e17a43d9864302061a6c1ac848c857f0afc16bc09705ad0fee0898105065e26840c581d5047a0c92197c1050226004a15fc3f9014f01d400282bf0f7a1e3c3e984a1082606a409b87a9057a0cbc05383fa89430afc1eec075000a27e43de42bf80ea0afc2f784a11462193215fc2bf00ea138a15fc3dd094227e40d48413057e01d43298359026e278c32144a3882604da250c05708c706cc4dd89b887bb01d42b5433183b2085c090881a85af26ec0e842898ca6278435b420b8caa278435c41618fca0f940b082c683d30aec1ac883e81871afc16b81c680eb030c03a81af800a15e2061c0c300ea15f2061c1d300ea030c14484a106b20b0c1a089ab1426188a061c07503a6118c1448435142a12840f480b1042a0d64161834111720fd4061843d066206bc0d583dd041512861ac863b0bc21a4408181ab07ea123415d877885130a24231c07500ae074c1ac84a308c6178452c85bc88c701d40e9805708c60d6425184a50206128423b884b0cf9129631d8a590c05118e03a805703a6118a24bc00d145d118e21a8a15094a125c2318a5f094112963828a5f0e29128e382860b11ee19aa250c63b13c21a4224bc5bd08b217b2231c6a313c2192a1dcc9e10d11030e433864a80eb00140618585000a030c0e9833d0ade0cbc21e83b900e9030e4e280c303a6118a246c1ab107e0ae450e4463891a12844cc846300ea05341f883b509c112361ac8497067a219c24685e713c21a62250c69713c2179224fc10314a9030e4e280c303a60cf427c849f141e214c31f449f86b2125e03a832e891b07940d289f5044111e6180893680eb27944f3807503fa06a40f54467812e0622231ca2913c90fee19d843c87cf078c0ac43bf845e0dda1dac1030fc50cfe00e8144866b11dc281430d875e282216ec3af10190b1e1ac83c0818706cc06142c1860226fa15fc103038106e61d28486832f19e42e889e10c31040608184d8818726ec0f18130814302fc0608025014102ae183854280db0c0c2a3400583a6001202bc1b306bd012e0fe814d07f50016528804b084600140d98a8300ae012c2118005036601b43d087a30156273438240ab87ae)) (q (ReplayFast.packedGroup 6 0x26fa236c08108d91c361e487e08e17105c4d24709833e1bc2382c1df033e04343824707883a26920bfc3d100b605fa382c7fd003e052a380c23711391b1e18286c68947024c25146f78dee062237dc3c90705110e04b84430def104c0ea46f58bd60c5c41c46f3812e0642168c2d111d51bc602d83d10301075e0eb88e28ddf025c36bc18b08260622368c2fb11e91b3616888e888ff0f3423f4431880a0c6421846cb92b6254417d88e48d931d543e988b30fb918ce026863284cf0f3413346c3862a0642360c9a103150a5e11b829685a30b4417d82f512cd0b464b482f712e10b3e16882cf002501fe207807e8d7f0c142b4447d92ba11f449146bd898e022427d46a58a0e0c1428a46a1894e15421fdc1df07f51a6e20982cb059a0cbc221433985e60bd4473409b862a1fa40c882cd01350bf618382c306720bf20f8c0a903e11a5e08881a1019e0e7c0c045a18102205a03bc0770402081c2d046918abe022427844978ad6132404484fc80ff01fc24b468d8da60e9c368405980b2026a33ec67d0af91a262bf853d01a6131a1cbc411080e27441cb405786d6015a061c36b018502ee1e8889e804b02ec0124687850a007a14ec1610539052619e873481df03bc0a440f5805603d2342c095011e125a340c305137d19f645b853a8cf70e8c3a7467987960e0a33ac66b000919ce40884050855188e19e86228cdf08e43ef466d87b20f8a335c3d1102519a620c88228ccf0c5c24145ed874a0d5c2f6466384a220d232fc22f106919761e7819f125907160e287db07b61f720e2c3d707b21f62055c3d9038901b6055806d0ac1188601686208caf05bc20381588bdf09242f74655801a004453f844f04bd194e2618565011213da326c3cb0bfd017e224811b0c750096012805e88c308740c441c9883a27240e48414837711843ca81bb07620eac3e641bb8f2a1f541b58795037507460ce841103a11926129818a8c2b185450b4647867a1e7a2abc33d0f450fce1f98581060215aa1f9c30907e507161d083e2816f06b40818557029e125405b81c487ab0f541d483e28c87091c0c8463b879e066a31cc1db05ea110231ac1d504fe062a08cc1190132074221ec4e1087910862108205040e145a230c6d708c21d1c3ac4633915e22c4455461d8796068430e46318c6219b410386c08c630814100865c80d301a410282010cbd03be077814a8c5f1d343e7442188421402316c275002918a611985c4893f081424f45e9804600fa257c0090022097a232c1a502950dbe1b783f488a70c5423243b7879e12ba107c3cb03420fb2018c1e30fe5005600a83b70062083c22940b3816617a2311c20708811886173825e889f0f34227432984a220dc194461f859e04da084c36502120ca230ec10d02f50fc61eb861283830fc40e0439f85360e7a30dc35706e518662a783ad0a91185e27e81030b111856187857a866306ac102847701fa0cc2309c207087d18460ef8a0283ff07fc4ce8217029a274a305c10308d5182608883cf03d9180e0f381428bff106c43045fb804e018212ac3cf04a917be1e681cc80d31b0c103866e806301a401845ed84660dca2f5c317138d17a645788c9016a23122f2c24507a5178606883528baf07844d942dd8b12165416e85928453013427141bd8022003c0de8228806b0cf42794033806600d40ee45d583c604542e7c21d02dd1736219832c88bb12040fe845c8933214c0f2899b028511f61c8838b12a1075e49081d7127511a61e581a307d911760c9822087bb0f3c4054329879a1172189c3cf143d0ba60d0810d0295095608882668437065410d40bd805200b405e411d88320f1c08e811508f9047608e82b3023a09541e38a2105d209442e481cf081e173a174c11d04aa0f1c51082e9039e0d8c19483c7023a0ba42e6832708d20a8400e886306250e7613c839c8627079c106894512ae24ec447895504f60f72174c11d08d209541e38a2106260d841bc82e8865326040094313878e07b407e85cd062611a419381e706510c4e24c88c708d60c4a2e8c405080e01fa12ac3c704aa29aa234c3c708d1173608e8419145904761e38419023a044423ec47d03d917261b18245039d0fee06c844c84b707340f6836304b504761e3811d07d90e661e3825714d5047608e83c7073220d41338361048a095c083812d0b920e6c20283fa8b930e6441a86e5023a0b9c192835101790e661e384190b9204ec09c83988b93069408e83c7039a07b412b836505d304ac0f3803f028d04761e3811d05d116f606c80c48843080427f411d823a0e061e383ec823b26f424e8419023a045c083813b025a04e412d81bd00ce08a40c28420823b06941e3841904ce07b4204841108060d941c0812b0046079c0a3408d823a02322ddc2450596062a2dbc3c703d9169e01781ce8aaf053c217431386261b2c18886cc86270c3c18944e186820cf43d244ab84020862046c9ad09420232246c30b091902360468188893f080432b43dd893e08041ee44a9840206b40f744a7861229da189c3130d8d12960f6841106c60d940e884a3811a004a250c1b5036e004a146c0290519127e19e86f2891b1b14103867088ab1bac1ed86e887ff025c0c142bd857a14fa1fdc013011e07521eec3410d910ee61a084f087270cf41a0856c81570c04055430d8d7a) (ReplayFast.packedGroup 6 0x774073835d00a5026e21186a50851016607a8059013610ec31b409b8852026c18285a88137217c2b440598c0a1a3c22d85a4809b012c02683ad0c820164157809b061e10a417f83aa81371a7453886a880b3190401e804d075a016427c86250b360a4c14584470c790166320805900960c54026803d075a026c10582c907f1026e2d186a9045e0f5c13188b50d250166320804d075a111c21483090f72297c3ce404d809a016407a804b055e091c08b864b013606ac23b8a6106dd045e351831308a1026e04d8428809b016407a803d074616d4315859d009a0a4c2238116874703d401e805900960e8c21487e708ee0bfc0408473076e08bc1b886c301350ede1db89e10bf2174c53285e6876f1db42cc85aa874717042d286830d6a0134149828b088e1a6202cc0f5007a012c1d182af00b10e8e30183b70b6a18ac32883a30c6d0ede0d58477076e040c1b88597136e1772301c6ab0b8218642d2884d0d0516662e285f08757288c32143a3909a167201ec3ab074600f21dbc78d10aa16aa1d5c3ab009619041578447076e0eb41fcc5850ab2212c2b743b78c8203d428980fb89f606ac2c8858706b203ea1d5c03d0cee0e8e1ee839f076d0cc621480f50d8d0c4e18486a2861f13e4538864481370c243dd405981ea0c3c214403d8cf600f402582af0136091c02c8a25050d016614280588137012c05d83aa807b0c4c025803d04960f7201ec67b0626012c1fc803d066208bc22380f508461dc404d829086630c54143409b81ea026c3138739075a1c7c19886b081370e8c1d3809b0ca10c4e33d84230c8204441ee822f073e0c4c301819301ea166434d460382f2266c30145998d021a34100830c8627012c32083dd0cf60c4c12783cf0222108c2cc861503fa064c34dc0f5042e1a6c1d3843b0e051a6e21d86fe80b3091c1e888f10c860b3402c82a08cef03d433b84288cf7012c15480f50852095433bc6c70c8f0eb4184857881371c6c19886aa807b00f4140809a8c8303d4214869b075a1afa30cc68f075a1a2a187c9a3075a0c3a30ac603133605ea2ccc00f000e29ea1fcc3f90af20e8c2bd44a58d9e1a2c3c585d910661bf2251c3410c8d11fe0ef8310875710a430a83a3061d0cfe0d280ee8623025c37781890557093411e84a083cf09dc089810503cd09de0b78183012612820f3c4a3094206220b0c42307e610a2094c1b301ed03ee3a983f481eb0aac025c12901ea012c32040f58766012c1d581290b19012e33b804b078e288408a85b7081e0d8c0b086bb0b31012e07a81290cee108c0f3867b0a960d6c1ed86df00960f0207ac1290cee060407a8619078e045425285b7082203ea0c0c3cb0c3a04340d0899b067e060207ac0f5025209dc21440f5862219dc07a82b30e7503d61e4825108fe033c04880f48e7704a43fd873a8cef29a433b81290c83108c32046778cee29a4275467b825219ec3a446778cee05843aa820b081e1a5e23b80fd0b6d19de34b83a314d205843a4867703561fe43a9c2b904151a5e53481290a9518661d583b10252160a2adc3cb04a2202a13bc3ab04ee130c2ad85c509bd01561e7805484b70f2c34b40558de2060402a825a862304a41d5842906221592094c12904aa05845348129084618641e588c303cd04a653481290ea6140c21482ff0eb504a60b08a690eb218643a687530eaa04a40b08a690eb2186421482ff09d60d9410582e5051904a60b08a690eb218643a6812883e707f40a841cf815207ca094ca690eb205843aa861908520bfc1b28a690eb2058430c8a57045e073c0b08a690eb2186412b83610252082a3adc5bf0a591d6615687528eab29a42814753894e10a23a7c3d1070504a620281288e9b172402389cd0cff09140da86ba8bc300740a545bf840a17822d1c5bf0b46171433f4267822a099a3a3c22f14910a3614685bc82c3058421446e18fee1b823a2c0d9000919063a9854e8c7f01840604243848628f2015c02700560312313c4f9022e0e9c313828b0c7d183e125831506c9172608a81d086cb0d94520818c8b5f067c4ee41178c5613e414586408027045c083801286cb0674207818c83a306740e8836306ca1aea2ccca2503a9073e2d7860f0b8a166207ac5c90832073c2078409080603d23a1c39312a916ce26180d30af5030e21a80c28b3716cc2cd47418982156402684dc8e7f156c427858a8e7b0c142b2473b87621eda39cc76b0f950c3e2bc830f0ac50cce2c2856f0666156239bc3410f391aee04c86ba81eb03d40c54733860a13ba363c3090afd192e1fc864a8d770244009469b860a158a33cc2c30682206231cc1b303be028a103c207037d15160f38550832f03740cb41e78a0618e40f38519088e07c42a241e783ce12da31cc50308521b1c0d882070c7117862f0821883cf079c21483090a8d079e0f3842905fe0a220a4c3410291079e2818733093e1a6c106854908520bfc33281e7108a19e427589e109a5199604b86648d370a74214405b80b6030230cc619084d199634d81d4893f127c332849f040e1aea07cc0f902b51cd633c80048e67153c2a488570aa11cc601481768e5f036405f439b81b2025c05f41bd837a0972094c9a102520e6a396c5e9028d1cae39584b6818720ac061472b811213aa394c2370a811c9e33580568e2b053c1e0471385fe)))) (q (q (q (ReplayFast.packedGroup 6 0xac0f080f5063e024c07b81cb08ae27740b6821281ef07844ee80d902de103419682ed018103d618286ee805700f404681e101ea03dc4ee80d9030600ac2de40f7807a024c04680f503c2277406c80f701ce030207bc1e113ba03640b7840d065a05dc06040f5807a02340f08053063e03d4377408d82c6014e2eb8053007a03dc1448245024602320b0c09703a1023614c87e080a706ec01e805303be0a24046800f02c106ee01e8289007a03dc20e86750de60a741b440f7807a0a2415b805381ee00f402981630376078407a40538bae03dc01e811d044a025c221805303a9089601e811d01ee0a7412c81230e1903de07b803d02c6078437781bb87f60c7a0b1c03d06460e6c19240f7807a077c14485d70dde0a742348005023a0da201ec1df0079014e20582cb005e1bec12e403d807a0c3c02940f5939226cc20382e70311014e01e80f500a605bc0c1840d036a02643f0804701ee090433f846507a503de02980f7028d042e2d686eb03e21eca07bc03d01ee014c0b78413031a103407a81b5083a0d44112837d02562924198405381ee0ab401e8053005e042c07a803d00a600bc0dd816307a601e43f041bb85ce062420684a1060a17943f04053807a06ec029818c837700f407b831706a208940968115030a06ec36542bd857a1652166c3410aed065e12082b681ef065c07b407580ea153207bc03d01ee0b32122c3830d41042e0858245008d03d607a803c81ef0c9407b803c808f12840234383894e0bc21b7c40504590da61ce854486cb0d941c5838d12a50d9648f838912490d8e2a7854b07b21464309850284870784112403d848600f40ef825f803e060a01ec243007a077c232424f805a097a121c10d007a1844231821283531e641188774807b00f40ef81a9049e0c8c121424f807a077c4e487f30baa101c0b780fd049d090e1218956840706a42b382030b09093e2c8824f0b15090e0198242807b00f4211829d064600cc0ef895686bb003c005809c82c3058415b433188720ca615283d280eb01d42a7431381ba0892135c27904d50c3e010803f0132060a184c3d707c50c1617381d184820742178c3070b010b3615b816380a606340ea82410122021e0438162857f0f341c1428d8ee6153a07bc0f7062e175a145c213051503de07b828b81ba0afa07bc0f503c22724109840701ed091e208822c814f10441b38369008f1aec0c4403d807a0bfc2eb829c807b029c2a881df0516029c1918247007a011c231828c857b0ebc2c4428d851a15aa145c595014f029c14581e10fe6175438280758a96134c03a854885170a2c053428d851a12b4286428d895a0fc4291428b83c2214c2ea828b05190a861d48582851b158c1d783d712b90a2e25681da84ef1b3c0a785d8814f153c2b488530baa1634053858684c7053c2ef42578682155a127c42d0b09091e0e2895884871d5c3ee86c907521d3402387d8844700b4310800f0139082e109822280bf11d4173805e823711d408d806f80de060a104c23506e60fbc16c420385760b6411a854c83bb10cc3344109865209441e682a1004e1b04084805c83b7161c1ea8582814b080c05281da80bf046c02f846f0b76095c2504161822e26b40b041d1810e062204ac8690a61023e04a808f089106de3e888310f9505fe35e856882330f1c4d840038796106c1c18a37041a000a02fc80500be18ec208811882f713044658536810f104c0434175886a1cd20b0c44f022f0d8c12140d785960efa004c0090ca902360468276808f077c1b0811502d2011c037c02d01ad00f631c819f03be028c086803d00dd03d60ef87fd013218e40cf811713a203d20aec96b112e09bc4b1414182ba05fa08bc10d007e050207dc2350466154a07ac10d0bc21ffa037c14b072e01bc3ff405980b21a3a04dc6bb065e060a043c1b50d761924250408387ae11741f2405383be104c166804d8596058a025c033084d00f61e880828067012c019803d009a183c04d404d80660134214403d80a60eb428680338852014c01e86470096021c01e831500a60eb407a80330b0a120410282890a6d03d6029803d075a03ec02983ad007a012c04380f502f6045c2238523098207c42b740fb8b0a116429b40878c8200f601e81610096021c01980fb0c1e10a417f825508461ccc3f38477010203f4524828d0b7e0af207dc04b0c1e014c1d3873d0851021e025808702ea27342118429057a0bfc2df40878496114c3f481d101220b2c4d640598f2e17743fb86d280a703d404380f50a26012c07a8059036e014c0bd80fa836f012c307805882f70c543324175882206d40db824f02d100ae01580e782ea0182029c0f501ce012c019805304961722073c0f50a26016407a80e70a7a20741a084470ae9039e07a84c70066016407a804b0662045c22380e70cc219e434c40e781ea012c01980590662045c0738528822f0c540ef841d102618e409883d3020a044c4d088f081cf111c0f88574810f1b1c214408383be04340cf863901460e5c0bd405981ea014e35f8428809b0c24285403380960a8c0268033007b012c1258a2506c900ce019843b09dd00ce02c83a7007a013404d803308520c1425d4033835610a43f38855010e020c23b80fd00661e443ae85db0e8e1712019c86707ae12042228209035600cc17882f5107e) (ReplayFast.packedGroup 6 0x4400582b9059e0b6c01984a5085a016207bc36706de0e5207ac40503c103ae007804b038a1234106807712ca028c317885b02c5017e37186ad00be17ca074c2df05aa0b6206bc081013b25f404e40b580960714246843e813b0c3410082050cb10246095814680fb012c0e28721105e1aca032c95f126606a40328277046208d43b74065846608d43b0405f8fee1f4a001c03d0006017c01d80650146104c025852b0a2a13240f881370aed0196007806480df164c29585950b3e138a02fc06f021a29f40488461001e01bc210810d0226041402f809d016a01f40ad813708420834070839301ee242c49a814f0cf9029e1ba81230881024604881b300de04344dd4091814e003c02f8421041a024204dc9e50f9101be02f816f00de026a05ac9e50a41029e02f8320813710440b4800f0262083420380e101360f9c21083f3123a257c484897306e205ea04dc40713920c82048c3f31275017e001805f0136041408980a70312268404840a78826072c0ea409b8136017c08681288137000c02f8319001e043403240918d7608f40c6405f800605bc02f82ab0769017e00183150632042a026c1a10c3a27440a1400381ea000a023c04d0579000e001803d8366028c0944003808e00f40c4840702b2011c001800f041a017a01ec0470006003c106803d0baa045403780cf1492012c24681c5053a25d201ec00306ba011c12789b30a8a011c01e407592de24cc1dd897480bf108414e893a808f000c02380a3081a104c08d82e9064600c43838363026e080c04d83330b05011e02381830312104c20684070822072402f40478006017c2ea8223008e0244159805f0062175403a805f00621754001820303b6026e04d80fd0b9d026e0dc86db0ac9026600784208123017c01885d5001e0bfc00189c9080e05bc07e89ed0122150c2a489370a810246106842102ba02442c1874104ca22fa048c3a50e7e1592046c48d010f071449f405f80060c8a026c3b30762161a001c04d021a017c32b800f009a000c02f87fd0146104c0c6821b045e151402582dc80bf0134023831700be15140078003062e017c02580a70b25013604686f7011a0244026818d010e026c22389b30131026e33f8436809b104c02640878482021a046c047062e02340c181890dae04542098305026e026602581ba811b011c18b800f041a0234025848d013203343f64099808e012c26484e30a8a0acc2c486290ab9023617382e3013202440468115089205bc11684a0811b011c04883170a8a026c197861f00960234053c595057a0c2204dc047062e15140258595057a052c0c983e8808f003c02580470146101c0d980a7016a056404d40b5863e029e02380a301ea0ba40da87fd0d7602d420980a6816b011c3fe80a3036a1aec17380a300ef104c12340478252011c03b800f009626cc04dc863041a123449d4077863e011e094800f008e26cc032c04b00bb14ac28a81b100b9011e023806503110176025842109c614ac0f78592808f026c089805d008e003c070841d003e01dc1be83251392107c0774077841a033407180eb01d202d403b409b82de019620389c90649011e09480f501360414089804700ca041408989a1014f065c0c640658136041408980471342045400780a701ae019409b81de814f026c0828113008e268417380a703c3100c116416d883e0c92053c2e70136072c0078115020a044c10989a101fa0834053816d088e0e4c44a896104de25a20b6c63100d2078424340a7883a029c0b6409b801e05bc203809b040d086e209867f0319081e0ac84210096138c26485950b0214fc069821a813705bc0da8805040e026a109c52d0a0627cc2a34207830605bc20982e7048d078603483a50c61077e210820d01c203dc3a584b5096e131c2608195075e0fa20e8c5b30a7106ee2c985770a5616242ae875109c505de240892e824706ec12b400f80560aa40ef800f0312101c4e484130246075409b81d08247077c007802b0312101c4e4841306420aac0c5400f824604340ef800f140605dc002821282ef077c00780dd0899003e09181050226003c1678136801f077c0bb8097001e120c0e8c3f30e85003e0ef8177012e074400782ff0642090c11080d103fa078412b83490afd078622081d790b6128a0e8c12302ee0bbc30f802b02ee11fc0ef87f307e60c843a14177801e077c18940338f0606fc3bd400f8246043400780050246003c015847f025a04540ef803309060fcc4ab821303ae145428983ad0a1900ce0ef81230056003c23f8321139210040868115083a05da007c123001e077c08a81050226011c09d802b083a00cc1438261053201e421c403382460434231803283770cf425183a10e6d00ce0ef8123020a044c007804705160c82007c1230276044c015800f013a08f414381230226003c04e802b06320bfc019417788720a8c1e94033801e02740968185088e05dc01981c5087905de21281c509c226520b6c0670829058e2fe87dd0dda1fdc35c412383be05bc20389c903be042e098804b0a561454311858081ef133426784db040e136207ac02104bd024e2f886ab0dc21f42046c10b0d6d014e19588a4807b0e7413c827104d500ae01e81df005600840c1403d805600f4049803e805700f4029808d03c200ac07a831f01b202fc01e8053011a)) (q (ReplayFast.packedGroup 6 0xd427d8105055e13ac06a84f509de0c0c02640d5820a0abc27580d509ee099401a84fb07520f644c74035806a058a035c31b090500d601a84ed01e604a403a831901ee056c0b0403580d604a4339803480d704a41e48a150bfe10d40354035856600d40948a150816112c01f812481e703cc15684f281e713ac14780f309ea012c27e80d501fd058e156810589de13cc082845081ff13dc07f84f8823f035427b40ab86d602ac08f84f682c300d4220415b809613f42728205090613a20acc04b09fa00d441081f509ed03ce276836b02b2012c27e80f3009613f408fc13505fe047a07bc0f302b613dc15a84fb01ee19b20adc0f309ee13d427685ed09d503ce27a841f035e13ac0ad84ed0466270206ac4eb083e03cc27680d50bd6022c27740d586c2107c0b084fb01aa16da0b0c0f307be0ada079c3cd01e5057618b815d1042111c1dc415d826a13da0adc5eb09dd05662f684f682ab0554091c3a9075e048a0aac66d09ee095427a8233101a13e20a7c3b3074e0eb427584f7114613d20a5c8ed12d60bdc4b9411382260994329405f80be164a0a3c5a703d9050e2ae8229099105061b2847c80df28fc128806e82630074060412d858a132a094c04b09f9048e27a825509ed047e22884f2823b10a427e411b86b60f6c38a4119883e0c8a051c05b054a028c06f41178b4222b424541158096125a089c72b0a85043609c89b2815302a4366410b800613e2055c4f5015613ea082c30109e5033e06783c704fe11ea07cc65b099503de27a84f7074213ea07ac2f304f903c649582f511b503ae4468891065621e2053c0a704da09ec43f40e781e2000c08f40e38492047206bc669019b102430440b589c6053c29540a986720b42053c90f04ea21f2051c19f02221bc2006c61709c5001e0068007023d02760bf83d90ca5018e271855d013e125c03186330991026e1508548812f0cf449883eb0881024e11a89be80d7139c258867909e101460358050811f0a6c060408d88020e12043c239102d01fe4b58391125101f605480e280ef15642b182310a91004607d801080eb10c4215406f881e023c0c5406d893e0994034406589460f6412b405f844e15da013c02701cd0176208807e809b0ebc104403d87e625f42b5400f801e1602019c55d0aee003e3f58592800700f4019800303c60194025800f021a0f2c29581ff0a29003e00181e3009600f4007805c8077012c29540338006078c0258595001e000c0f1803b0066012c246805e806700ec019800303c6003c12a804b091a0134036865b0b8e184c2e1406d809600c202fc85b00f900ee025800303c600ec032805f0b1d00ee01981b304aa00ea032c00f0006012c0f1853e80bf20c428a403d8366003c1af4033801e000c0f1804b0066123401e4033800606cc0f1803303f5013602587250ce2172c3fb86c4807b00c421f403b830a21040fd4033829a012c2c98031058e1622018c59307ae1652008c5430e521522005c2850121000e20e8011000628dc094400380160044159803d022a002c00180fd009600c401d83110b2615742c4884f0ad500c6007800b000600f408a810d022605540198031136500ce106804b091a00cc04b8a84807b000c0058011001e1074025820d02de103419b87ed080e272424683ff1056104c07c82b5006709642a28323053a0192008c03d0006079c007804b001600cc01d848d041a004404340338066118401985d5001e083400f804d01461084066832d07a627242028403053208b2026c21d00670044007804b041a0232018c3510c7d004601e800f0062012c2468a0702de028c0aa820d00dd002e001800b0366028c002400b8006079c0058011021a0132008c03300060c4402f80111366272417f8407031202044be89e50ac10046001800f0066083402f801102b6012c18883f3064201d202fc0030066003c0258311091a26cc4e482ff080e035c0c44033801600cc051861d072e0602019c00f0006002c03b811d0a8a012c2468011041a056c019822f0456024c02f809b08aa01b41ab83a506e5026e4bd83a500da1ba204cc97b12da09d444c4093872a05b4178807580ea164a03bc9c910e2101c23340338022056c007804b041a1bbc08c88710a8a123402f8863063a257c019893280db17dc3ec87f70d6500ce11a80ea801700440078003001600cc04d8117013208bc0b0823b00ee0274049828d00da0ebc1d287d70bea1b9c3fb86b080ef01a43188077074a127a04cc00b0006004404d81170066003c04c80f5014e024e05a8092814f003c005820d013200cc08b861f01ee25dc4b0837106da029a07bc1d704ad03d608b820d12f6187c0918978813b083449f406d851a0274036820881d71e6413186d4816b0f5c38c81b70d5102763c9886c813704340a040778c62186c0344033801600cc11d80f68067002c133800f009608340188545091a0614503816f025a0bc4192893912ea25cc1f0809a8017004415b800b00ee027401980a3021a101c048828307cd00ce15b800b00ee003c1408032813b003c05a4077801608ac007804b10de281c24680a302ee058a005c003056e0c4403b816f022a03dc075800b01ea0f9a005c00300ee05bc00782b7014603dc188811501d6062404080fd05fe0274005837f045901661c58389124d00ce0d380ee8017) (ReplayFast.packedGroup 6 0x360018035008e164c0188005007602d42c0842f001a074c2bb832b07e60d22018c00d0062028c0ee805e806300c402d80d1008e16041f9834e806316242ae80470ad611e42c0400d801a00c42ca800f08d214fa018c031029a00342c983bd10a204b42c44031801e14fc006856b006203f40278589033e02bc0bc855d00920a5a027c00f0a7e19740064031801a00c4007865d0a7d00c6007853f001a16240cf85930ad6000c01a884f0aba071c0be8496801b011c2c98003006a138c018800d016a0594027400d8b26000c023856b00c6015c00683c507de0d6c2c78a4907e607da02bc003006a015c0824063800600d402380fd009e03f40a0403189c6164c01880fd00c602d40b5406381fa015e0018035008e013e0028497038d00c6023859300ae001405a804f00c600c41e14063800600d42c984e3008e001405a84950b120f24071807d09c5015e031805680fb05ac2c98003105a0032031c003013e125c02388cf001a17bc193886311b1015e0018062809f0a4c2ae4047808e074c0274045801e14fc06c80451302111c00180a0808b015c1568595008e01142c9805f00fa200c524858e80fb011c02f81450ab9015e023855d0b12015c03e822f046615443f482c9009d01f603e844700ad01f6007853f01b2011c2ae805f0182012414a40578b12011c2ae856b046e015c040897e80af003c397853e808f0114007853f000600d4023870909c601f42c48057029d01f6007853f008a011c06c80c7079a1024047819a808f000c01a80470fce1452023c4c9000600d40408497021204842c480470076182c27183d1134e1d3c2ff86490aee00fc03e40478b2602040018497021216241ac8121083619ac515800d008e0dd2022c003024600d2007c1d30aee164c007858906b2000c01a82c3107e1452007c045027a16540018035042a0ab42c0800f0aba028c26480e10ab615ac04f80bb064e218c24d400f83a615dc09e8595055a003a022c1d301da157402f804502860a4a022c045027a04a42ca404583a603b402f8593027a16540018035007602d40aa846b008a162407e81f90b1d03b62c984e3027a16540018035079203b42c48419102600ec0d6830b03dd03b62c984e3027a1654001803506b2040c0aa8057099227c40e383770ad6020411782b301da06420aac4e3000600d40a7c60b007505161178290824703f409141418076000c08e413d8b26116428a412d84aa163a094c2ad0009048e23b8514824303e4321404f8b2615742bb82cd009d010e14f80c08083012c249804300060104196411f803e02b40c5411d88d600d2023c04701050416235803a81f705340e740f385320ada067c17913a20512042c1c106ed01561eb86ae809b0c1c041403b80760bfc02684510a4100ee01d80550906145a02ac4ff009a27cc290404d809a149c15683090a51013601d8055009a148c03a8083010a14941d48529055a0f1c29082fd0bfe147a042c04d0a46015401d841f14ae17ac28d8521010a14a40678526810b00ec1c38003006a123c42984ff01fe145a026c0550076021404183a50a4a0134429852101ab0cf42108440810b00ec02a8003006a03e44d984ff03ca108445c851f144611ca02ac003006a149c28e82bb007602142908055045e26fc17f89c7083e03ca02ac5270a3a0aec01d8055010606bc079405580aa14a407d85230a3a0ea40458525100e146a042c51d01f6148c15d8035060221740fb8343006a149c1ee84ff010a035202ac51d057603ec291852700760ab429083010006015401a82d910ba197c06a40fb8a4e1474001803503d213fa076c0f90649033e025852b078e1fac2e6851e8127020c067809309be0acc2f684d48127033c041841f026a17ac17f809309ad033e1e580cf011a17aa067c3cb082e20ac159836b010603ec12c884701da007409e40838a9a033c2968503010611642a74083820a020c28180cf0a5a0f1c41783db07da152c09c81f8820b020c00180350a06033c296810508b2153c4e484030d2d033e0828083000600d44e581e510a6033c203854b09a6140c1ad83db03561c5428c81410242266c0f981d8810704142a4811d023e079442984690a96153c1d08082823f14b408f854f08b2140a08fc20f023b1524001803509a6040c19a40cd819a0afa07fc205143208640cc811c814f029c07f40558222015208ec1ab103a11dc4e180cb01c9033e0cf865d0222126202ac25b0342033c02a41058096154207fc917122209bc44240f9944a0c6418a8581067a289418c83150b020bfc1a340f78fce00d206ac0d5000a03ce292882709fd03562618827096502ae0018035815600d4279835508a1013620f85ea806b0134094803502ba13ea055c129009a00d427d8159009a01d415780f6809b00d402680d509ea012c27e80f70155035606a82ff01e6120c09440f389d200d427d84e5040a03e427484e5006a13ec12a883109ed035602684ed006a13ec08e80d501e613ac0aa84cb01fe13dc429899f09d103fe01a866d09f503ce08e80d5006a13ec08281af063627bc27b848308060f6427486090259035608e803509f6035409184eb0c12100c4f7810481ab047401a84fb0996035427583a9023d035601a84fb01aa13a40ca8a1909c903560358104809b00d427d804d09fa053c3998424809b))) (q (q (ReplayFast.packedGroup 6 0x39c027804d083e02b40008003004600a4153808e8053013c026841f0bd6271c056800101c20b9c52d839f004601740578a75048201c2011c04f049a013420f85eb04a6296c01680e70052008c42980df017a01c603884c5097e1fac25c407190520434059404d809e01c452d804d000618d404080f680ab000c076404d80aa005403880d1015a0264026853701ab27cc2bc404d806215ec026833d01aa07441a640d582ea01a44f2405581a20354079806502420844054805501a20b8407381bf0afd048602a80d1148e0354090820500e1048638f80310e350356038805504fe120c10880a9040a14f2038c0550a2601c4056809983ca0cfa038c0d10a1601c428084b3067a0d2a038c17501a90156068809900e20e8434f8055140901c604c83df01a2048412586a70d3a01c4502412181320f7c06880a3056e0944353409987be034404c80a302020adc12885828133034413f824b01320f7c241821102420f5c38e8205015104861d0882f09062814388409989060264020870f14861c5a04cc099000620c432740d181a202ac0278a230de90346068824b056a143c28683a10a25034615680d0823b1434018850e81a3013c00186f501a2020401a87e70a1d034602786670bd6101c18b80a306a60344072821103d614f452c84ab0cc1046619181191391020e1378082821f09cc041410d84ea020a084c26d01050416132808282030ebc041400d8866003207ac045067503c610f821080230dac0084063840a018c10c4027804e03d407888ee81eb0e2407a4027804e23bc17a898881e303c417a838b130d029e053808281ff272402740fb8fe6013a076c07f006903a6238800c81cf04dc00640e5888e0032025c231010501162d781e500960112071c303010503364a38943065623f2047c08f0379030e04780c28197023c41540bb811e269203dc08f00f502de0478812816b023c21c40af811e1052045c673009d021e047867480df047401d400d810e0034299402b82ea0ada006c00d0056013c05a808310a615c42f680bb0add00ae0278483062e003405a80830116157a006c02b0aaa023c027800d00de1c9c528856e80df03640f2820a80cb02344e5403f818e10044e5402b809e00ac24180b5063d00ae047800d005619d42aa402b809e00342aa806f10a602dc01f870b0ade00ac36e87b10f5a046c2f3402b816a00ac057806510421a542f187ab0db206ac3fa406589460404216403f816a0034205844b007e04940328126816f272c2008a14815f02bc30040b5809e02dc05a8483063602ee02780150ada15d45388572816f021c02780b70636120c29940b78a12013c05a8483063215bc2b6804f09060bfc2af80b70c4600ea05bc08f0576003439387ef0aa902d60438532815f16c427c87f70c0d021e04380aa81470ea40414087810e1364051810308ee1422051c573009e15bc284801508b215d2043c08701a208641028508810f028c006804f010e21cc01d40a3879602ba042c08f0e4d011e0818084801b000c00680350a66012c0518047016a15bc00a80af815e15d205ac003006a14244f080b50aea012c0518047056a024a05ac003001a00d429980af80821422052c2350105028e28480a30726207203fc07f00bd028e00685328093023c335400d809600342418049062e157c15d848305fe02ac42e84bc809315b4024833d0106214c0f2857104ca253a024c48306320c6c0018049013e07942b6833d11a90266001860c80130024048408f882e013a038c3d90d55018e10289c3014a085c417818f00e2018a03fc357107e117c036c2f910390186429804e808320c402040599322264c1958902804f0bcc3684015878e0e0403f805900da0e0406b83c700b20ac4013826900c2108c1b583df027204ec4458951002a22f202cc381078e01fc02c82ad088e0c7a02cc381034a016410683c700fe0ab4461831e80b30f1c0a9806114420e0409581a5055a016420c8813084101664b6896900b2128a03fc10d08f501860308381034a1274106406d84fe0732030c3c70702023c09c847b039a09fc06b83c714420e04047813902ae20f420881cd08f604fc0a9812b034a108c156836b07be0c7c1cc825100c2111c03f815100d9023e051808e80ff01fc04c8059094602ba03fc14900fd028e1c089c9080616dc09d83c7028e069406b842306d60f7c51f80610146230c21040af912a09d44bb40a3927a221c31688ba811f27242018825136609fc4d982ad063d01fe4608895002a25da02fc81d040a06ac10b821908ee270c03880cb00bd016602c807e80fb25dc1a2890c804f009c37281cc8083010407f40638082061a02fc04101c9015e08180e8809f012c00640498d2212f201ec3dd000900ce019803d033e012424c81788093120c08789b4807b2724203840107ee105c21c8173108500ce3f9819f01dd003e0b880e6801b003422380470b0200cc0068593007a28ac00785890cc6163c1ad83db019a02d41e0400f800600d4006800f0a7e00f4515803b035a0f242c9835900920ff451a8a1d09c603f40d186f08093164c0018035001a003c29f803d145600ec0d684c9016e138c235864d034603f42bb80fb015d00f62c98595008e29c42c0400d8006003424b8047007900c61d28082801b011c2b581d30aee003406883f30cdd) (ReplayFast.packedGroup 6 0x3940048025014e001c018811a8023005c07280290022063200bc0f901c2101c0134009803e005c004806101f200aa004c0290011005e014802d001306340ea8009002d00b603080be8053104c013c0f3003d00961a0898b1306020c454401f803e00941a18032803f007c01280cb01ee03e40708027080a00040c6401b81f20a0400d401f819600a400f80ad01d203dc0174029819603dc014834101c900a60148976804f01f44b9402581ee032c01280f9004d009601285210196000c01a802d102e0204074802f868225844bb810912d100b6000896b12ee0bec476402781c210140c680010295009606580248037006c0c6402580c202a2010ca67007d007600e83db0a21007600e83db02150076010801d07b60f6404d820f010d00764f083db0042036401083d907b60072010c1ab13d60e3c22f806d07e9007600a809a801300240ea801b880a0382004c2810012006c099801301c2101c01380f103d5006e00b801b003a0ad4019401d8116038420380750012004c01280b507a603cc067812f004d006e20080e0802f007c17280e70023000402c802d021e0042009c05306a200ca008c98513160cac48040098022004c0018009003a005400b80fb01fa006c01e806e803701ac07c80fd000600d4032801b038d004e008801d00d6005c1bc823f00260a0c033837b0042023403d40218ba203fa00bc0fb002200740888015002e008400ec01101f600740178a21039a04ac396402f803a00440048015079a0ada00ec01100d603fc201827f0339005e06280ee802300240088017001f003c285401780d60bfc00b805508a20282008c00900220066286801781aa02ca008c06b01f203ec0048011023a00c404c80711039004603580f901f60024008857b020a2542008c33d12b5003e52685068013046403580610006002400780eb0686004400c80350226222c00b80db120e20ec00dc08900150066007800900d60184075800302262382008c06b00c2000c004800f01d6044c004806b00c203ac1a188e1003a00dc45e801b01b601a448380b9019212ec0258050801f000c03580610012027c075804c80130044083811900d601840758009020e004400c806b06a20184075800f009e010a007c011005e01ac0758107003201341a880ff080e02c41a1803901ee02dc0a8837b001d010e08c806b01d6032c09580b700860b5a01cc88711ba00e4482401980d6000c01a811900c2020403988590121004608c810700f202c409080ff080602ec0088a3d033a17ec060401180d603ac02e806100320acc008405d929225040868888803301ac07583430246023c449801900b902ee03580eb00c219a405d80110247237c4a082fb128d04861a8806a823301ac03080eb0231041e03580eb003a0d440604069928217a44454027819602a40348027103d013e08384ae800f001c0e84015802a013a06dc00701b5024e049804e812b001c04a411b800e05ea03ac075009d0456003868880d3001c03440f7800e108207ac1af009d03ce003835e81d70c6c02740e1938e013a06fc41f009d0376003871081b3001c38c40d1800e14c2066c0070df1032e003820c818b001c0d340bf800e038205ec0070a5d02ce0038536815f001c25a40ab800e14f2050c0070a690276003853a8137001c3914099800e14e204bc0070a01021e00384d080c30c5c0274053826a013a019c00701bd008e05289ae8017001c027853100160054055850700fe158a005c003006a15a42838007008214c2003c04f03ca00cc01180070156002c25f885f0a15002e027803300c2001c24182ff0006014c005865312f9002e521800a8067002c029802300c215845218564801700cc029800b0ad100ce027809b09060a14043400b8046001c001805302fe12242bf4007809e00cc0058745000d002e0278033000e0364005803b012e188c26d811b0af9025e027800701b2120c17f80970a15002e02787f3000e036401d857b0c46143a003c4851012013c02980030136027417587f3090602fc0508099000e002a04ec0790175026e02780530906008c18f40998006014c039408f811e161c018858c811f040404d4087809e214c04c40658986131c52184be80a7013c0f280528057021c0154053809e120c03289c9080a062c343831901ca014c0664065809e019402781e5009e199c24183190fe617a419f80f280ef1334081850c80870314021873080e30cf42bd405381d6020c029406b9366013a006c00d0195014e4a788ff0656252a022c04b05b100fe0ca8167132d008e011804e8023004403b402380d6199c0f2800300460114026809f007e03d2022c2ad00d6079402980d9008a04c4033832901690176041890710762382029c06b0cce07940018023013e013646b804d11a2234c08685e910e9013608488d280470ab4026800300460454429865303ca014c04e817f01462572029c003009a008c0358114809b0204397402d9152014c43d40238cce013a000c04d009e107c2f58001002a291a000c04f0002008c026886f0d0a0172014c895021a25a2000c001009a013c13f81348003013c026841f0bd60374016804f009a107c4e5804f009a107c2f58001005100b605680e5005a01c40868913065623e2038c87706562202016c883021a2452014c17b02021a22000c04f14b6)) (q (ReplayFast.packedGroup 5 0xea00ac0090566005400b801f0ab1006e1078008802f002410780110036014c17f8015014a00d402b8035001a017c26640158036002c01a8011002e037c07082ff0012030c0a7820f00fe005200bc011006a003402f8016803700342c1800d0a1e03b400840018002159200bc0010d15005600085b8802700042b1400b8002004c01a8015001602944db40158026004401a807f0965004e2608001001600d4044800d12fa0bfc02985828023004401a8001012a070c0d580968023005400980110166021402d8035029e021a00ac00d01310046000801101660054068800d002e006c066847901b9006e00080d10e26014a00bc0010166034411b80bc802b003407a809880230004059801101a202944df4011801a0bfc0298098801b000400a83570022002401a801708ee20fc08182c3001a135a00bc2bb06ae20fa00ac011001e02cc00e882e8023003c28680110002141a008c015014a08dc0088504802b002400a815f002e0ad40494017949a142a00ac035008e1332008c2b10011003e00a800980060024008800f006a005c1eb8a4b0035007e15d80e30089006e02084cc802f0104288400f81ae003a008c009000600d428982050b221b7c02f4009801e00441e780b701ee09540048098802302ac0078097010e02743fb8481007607f421a80c70022212c05e400f800600d400d80b3001e021c0818477012d003e00d800f002e000c01a809708da1f9a00dc01b001e005c0018035003e00ec07b8116803f006c024800e8037006c0018035003e00ec011804100ee0082011c4dd00fe133200fc03508d6010403b400f8036005c0018035003e003c01180410a19008e1a180b10046141424881ab00c5008e00080410a0e1c0449b850f01ea038a007c001000600d400d801f0082003a00fc00101a202cc05e8237003e0b04050401f8002034411b8701013203d4080880d0139006e00180350a26161c03f80aa802f000c00d80170002001c01a8089013e007c3f3850c803f001c0448023136e0abc05f88150fce0dc404b850b01a6233200dc4c7015e000c01a80410965005e0038003006a005c05784b30082131a00bc003006a26dc044897d05a61f9c2868a0b0a0900460f5841301cd002600e843e800f002c000c001003e281c07940018012000403083528003001c0008029023d001e00d8001802e009c00f802b00220394004800105ce0094053800701460452000c017004e039400f802b001200a40c58001005e001c08a83411041009e0728009004e00b4000802f9236246419588fa805b039400f8175002a005c003811b06820414018898a804f007c0ba8015002e) (ReplayFast.packedGroup 2 0xe003c00280010006004401a801500a50016007800100a600340094001800200140044001801615ec5268000800b0ad4002400d800a003c00680eb000600d400c8015949a0014075807f0a15003600780030021002e001800c800b000c00780350022002c00b801b002a00142c284dd0952)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16785 : (runProg 6 (evenMask 217) (s16785,get4 s16785 0) p16785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h103 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6100 u119 119),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u63 Z1557 63),(R u121 Z2954 121),(R Z5319 u91 91)⟩,⟨⟨Z440,(R Z6787 u101 101),Z440,Z440⟩,(R u104 Z1857 104),Z3795,(R Z5459 u91 91)⟩,⟨⟨Z881,(R (R (R Z7381 u77 77) u99 99) u116 116),Z881,Z881⟩,(R u43 Z2243 43),(R (R (R Z4800 u12 12) u76 76) u91 91),(R Z5613 u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z7813 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2610 u116 116),(R (R Z4887 u12 12) u76 76),Z5766⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6400 u119 119),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1654 u94 94) u128 128),(R (R (R Z3069 u91 91) u107 107) u127 127),Z5365⟩,⟨⟨(R Z490 u76 76),(R Z6865 u99 99),(R Z490 u76 76),(R Z490 u76 76)⟩,(R (R Z1975 u101 101) u110 110),Z4563,(R (R Z5490 u91 91) u117 117)⟩,⟨⟨Z917,(R Z7593 u28 28),Z917,Z917⟩,(R (R Z2291 u76 76) u107 107),(R (R Z4819 u12 12) u76 76),Z5645⟩,⟨(R u84 Z1221 84),Z2667,(R Z4953 u91 91),(R Z5819 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6524 u111 111),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1743,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5394⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z7006 u111 111),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,(R u57 Z2093 57),(R (R Z4745 u12 12) u76 76),Z5515⟩,⟨⟨(R u84 Z1017 84),(R (R Z7741 u28 28) u99 99),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u63 (R u43 Z2413 43) 63),(R (R Z4838 u12 12) u76 76),(R Z5689 u117 117)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5219 u91 91),Z5844⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z6664 u101 101) u111 111),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1763,Z3443,(R Z5428 u91 91)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z7250 u28 28) u75 75) u99 99),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,Z2164,(R (R (R Z4780 u12 12) u76 76) u117 117),Z5574⟩,⟨⟨Z1077,(R Z7773 u111 111),Z1077,Z1077⟩,(R u121 Z2535 121),(R (R Z4861 u12 12) u76 76),Z5715⟩,⟨Z1433,Z2885,Z5285,(R Z5968 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6212 u75 75) u101 101),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u63 Z1571 63),(R u121 Z2958 121),Z5341⟩,⟨⟨Z459,(R Z6840 u28 28),Z459,Z459⟩,Z1876,Z3866,(R Z5466 u91 91)⟩,⟨⟨Z897,Z7457,Z897,Z897⟩,(R u43 Z2248 43),(R (R (R Z4805 u12 12) u76 76) u91 91),(R Z5628 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7829 u99 99) u119 119),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2619,(R (R Z4892 u12 12) u76 76),Z5772⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6428 u101 101),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1694 65),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z5369 u117 117)⟩,⟨⟨Z609,(R (R Z6881 u111 111) u116 116),Z609,Z609⟩,(R u104 (R u103 Z2061 103) 104),Z4665,(R (R Z5495 u91 91) u117 117)⟩,⟨⟨(R u84 Z947 84),(R Z7603 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2295,(R (R Z4823 u12 12) u76 76),Z5655⟩,⟨Z1235,Z2672,Z5018,Z5826⟩⟩,⟨⟨⟨Z247,(R (R Z6548 u28 28) u101 101),Z247,Z247⟩,Z1750,Z3323,(R Z5399 u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z7075 u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2115 121),(R (R Z4749 u12 12) u76 76),Z5524⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z7746 u28 28) u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4843 u12 12) u76 76),(R Z5694 u117 117)⟩,⟨Z1316,(R u126 Z2812 126),Z5239,Z5850⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6712 u116 116) u119 119),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1818,Z3470,(R Z5435 u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z7261 u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2183 u110 110),(R (R Z4786 u12 12) u76 76),Z5579⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z7779 u99 99) u111 111),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 Z2548 121),(R (R Z4865 u12 12) u76 76),Z5736⟩,⟨Z1447,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5290,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6256 u28 28) u77 77),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R u121 Z2962 121),Z5353⟩,⟨⟨Z476,(R (R Z6845 u28 28) u111 111),Z476,Z476⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z4005 u12 12) u76 76),(R Z5481 u91 91)⟩,⟨⟨(R u84 Z903 84),(R Z7466 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2256,(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),Z5633⟩,⟨⟨(R u7 Z1149 7),(R (R Z7838 u101 101) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2632,(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6456 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1723,(R (R Z3123 u116 116) u128 128),Z5375⟩,⟨⟨Z652,(R Z6898 u111 111),Z652,Z652⟩,(R u104 Z2068 104),(R (R Z4735 u12 12) u76 76),(R Z5500 u91 91)⟩,⟨⟨(R u84 Z999 84),(R (R Z7631 u111 111) u119 119),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4828 u12 12) u76 76),(R Z5668 u117 117)⟩,⟨(R u57 Z1248 57),Z2680,Z5200,(R Z5832 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z6592 u111 111),Z269,Z269⟩,Z1755,Z3353,Z5405⟩,⟨⟨Z758,(R Z7129 u28 28),Z758,Z758⟩,(R u121 Z2128 121),(R (R Z4771 u12 12) u76 76),Z5546⟩,⟨⟨Z1044,(R (R (R Z7752 u28 28) u99 99) u116 116),Z1044,Z1044⟩,(R u104 Z2498 104),(R (R Z4847 u12 12) u76 76),Z5699⟩,⟨(R Z1339 u94 94),(R u126 Z2818 126),(R Z5254 u117 117),(R Z5857 u117 117)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6732 u77 77),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1826,Z3519,(R Z5441 u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z7277 u75 75) u99 99) u119 119),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u43 Z2190 43),(R (R Z4791 u12 12) u76 76),Z5590⟩,⟨⟨Z1109,(R Z7791 u111 111),Z1109,Z1109⟩,Z2576,(R (R Z4878 u12 12) u76 76),Z5744⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 Z2946 57),Z5300,(R Z6008 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6292 u77 77) u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 (R u121 Z2996 121) 126),(R Z5359 u117 117)⟩,⟨⟨Z486,(R Z6855 u119 119),Z486,Z486⟩,(R u104 Z1962 104),Z4531,(R Z5485 u91 91)⟩,⟨⟨Z907,(R (R Z7477 u101 101) u116 116),Z907,Z907⟩,Z2282,(R (R Z4814 u12 12) u76 76),(R Z5639 u117 117)⟩,⟨Z1202,(R (R (R Z2662 u99 99) u116 116) u119 119),Z4940,(R Z5784 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6484 u111 111),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1736,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z5380⟩,⟨⟨Z663,(R Z6939 u99 99),Z663,Z663⟩,Z2083,(R (R Z4740 u12 12) u76 76),(R Z5506 u91 91)⟩,⟨⟨(R u84 Z1007 84),Z7701,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u43 Z2402 43),(R (R Z4833 u12 12) u76 76),(R Z5683 u117 117)⟩,⟨(R u121 Z1279 121),Z2731,(R Z5212 u91 91),(R Z5839 u117 117)⟩⟩,⟨⟨⟨Z292,(R (R Z6632 u99 99) u101 101),Z292,Z292⟩,Z1759,Z3382,(R Z5421 u91 91)⟩,⟨⟨Z800,(R Z7159 u101 101),Z800,Z800⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4776 u12 12) u76 76),Z5561⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z7765 u28 28) u119 119),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u57 Z2512 57),(R (R Z4853 u12 12) u76 76),Z5705⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2830 63),Z5271,(R Z5864 u117 117)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R (R Z6769 u28 28) u77 77),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1833,Z3632,(R (R Z5450 u91 91) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z7300 u77 77) u99 99),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u43 Z2202 43),(R (R (R Z4795 u12 12) u76 76) u117 117),Z5603⟩,⟨⟨(R Z1123 u94 94),(R (R Z7795 u111 111) u119 119),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2596,(R (R Z4883 u12 12) u76 76),Z5761⟩,⟨(R (R Z1497 u77 77) u94 94),(R u121 Z2950 121),(R Z5307 u117 117),Z6052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6168 u119 119),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1559,(R u121 Z2955 121),(R Z5320 u91 91)⟩,⟨⟨Z446,(R Z6790 u111 111),Z446,Z446⟩,Z1859,Z3800,(R Z5461 u91 91)⟩,⟨⟨Z882,(R (R Z7393 u77 77) u116 116),Z882,Z882⟩,(R u43 Z2244 43),(R (R (R Z4801 u12 12) u76 76) u91 91),Z5614⟩,⟨⟨(R u7 Z1132 7),(R (R Z7815 u111 111) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2611,(R (R Z4889 u12 12) u76 76),Z5769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6404,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1655 u94 94) u128 128),Z3071,Z5366⟩,⟨⟨(R Z492 u76 76),(R (R Z6867 u99 99) u116 116),(R Z492 u76 76),(R Z492 u76 76)⟩,(R u104 (R u103 Z2057 103) 104),Z4639,(R Z5491 u91 91)⟩,⟨⟨(R Z938 u20 20),(R (R Z7595 u28 28) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2292 u76 76) u107 107),(R (R Z4820 u12 12) u76 76),(R Z5647 u117 117)⟩,⟨Z1223,Z2668,(R Z4960 u91 91),Z5820⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6532 u119 119),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1744,Z3317,Z5395⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z7059 u77 77),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,(R u57 (R u43 Z2095 43) 57),(R (R Z4746 u12 12) u76 76),Z5516⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z7742 u28 28) u101 101),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2454,(R (R Z4839 u12 12) u76 76),Z5690⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5220 u91 91),Z5845⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z6672 u101 101) u119 119),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1764,Z3446,(R Z5429 u91 91)⟩,⟨⟨Z811,(R (R Z7253 u28 28) u75 75),Z811,Z811⟩,Z2166,(R (R Z4782 u12 12) u76 76),Z5575⟩,⟨⟨Z1079,(R Z7774 u116 116),Z1079,Z1079⟩,(R u121 Z2541 121),(R (R Z4862 u12 12) u76 76),Z5725⟩,⟨(R u84 Z1435 84),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5287,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6224 u75 75) u111 111),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1574,(R u121 Z2959 121),Z5345⟩,⟨⟨Z460,(R (R Z6841 u28 28) u99 99),Z460,Z460⟩,Z1879,Z3868,(R Z5467 u91 91)⟩,⟨⟨Z899,(R Z7458 u111 111),Z899,Z899⟩,(R u43 Z2250 43),(R (R (R Z4806 u12 12) u76 76) u91 91),Z5629⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z7830 u99 99) u111 111) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2620,(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z5775 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6440 u111 111),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z1695 65),(R (R Z3118 u116 116) u128 128),Z5370⟩,⟨⟨Z620,(R Z6884 u75 75),Z620,Z620⟩,(R u104 (R u103 Z2062 103) 104),Z4667,(R Z5496 u91 91)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z7614 u99 99),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,Z2310,(R (R Z4824 u12 12) u76 76),Z5656⟩,⟨(R u57 Z1239 57),Z2674,Z5044,(R Z5828 u117 117)⟩⟩,⟨⟨⟨Z263,(R (R Z6560 u28 28) u111 111),Z263,Z263⟩,Z1752,Z3325,Z5400⟩,⟨⟨(R u7 Z714 7),Z7078,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2117 121),(R (R Z4768 u12 12) u76 76),Z5525⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z7748 u28 28) u99 99) u101 101),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z4844 u12 12) u76 76),Z5695⟩,⟨Z1322,(R u126 Z2813 126),Z5245,(R Z5853 u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6713,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1820,Z3471,(R Z5436 u91 91)⟩,⟨⟨(R u1 Z828 1),(R (R Z7262 u75 75) u111 111),(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z2185 u110 110),(R (R Z4787 u12 12) u76 76),(R Z5582 u117 117)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z7780 u99 99) u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2560,(R (R Z4866 u12 12) u76 76),Z5738⟩,⟨Z1459,(R u104 Z2920 104),(R Z5294 u117 117),(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6260 u77 77),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R u121 Z2963 121),Z5355⟩,⟨⟨Z483,(R (R Z6846 u28 28) u116 116),Z483,Z483⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z4043 u12 12) u76 76),(R Z5482 u91 91)⟩,⟨⟨(R u84 Z904 84),(R (R Z7468 u99 99) u101 101),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2259,(R (R (R Z4810 u12 12) u76 76) u91 91),(R Z5634 u117 117)⟩,⟨⟨Z1182,(R (R Z7849 u111 111) u116 116),Z1182,Z1182⟩,(R (R Z2634 u59 59) u179 179),(R (R (R Z4899 u12 12) u76 76) u117 117),Z5780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6460,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1724,(R u126 (R u121 Z3156 121) 126),Z5377⟩,⟨⟨Z653,(R Z6923 u77 77),Z653,Z653⟩,(R u104 Z2070 104),(R (R (R Z4736 u12 12) u76 76) u91 91),(R Z5501 u91 91)⟩,⟨⟨(R u84 Z1001 84),Z7656,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4830 u12 12) u76 76),Z5669⟩,⟨(R u121 Z1268 121),Z2683,Z5202,(R Z5833 u117 117)⟩⟩,⟨⟨⟨Z270,(R Z6596 u116 116),Z270,Z270⟩,Z1756,Z3359,(R Z5413 u117 117)⟩,⟨⟨Z774,(R (R Z7130 u28 28) u99 99),Z774,Z774⟩,Z2138,(R (R Z4772 u12 12) u76 76),Z5548⟩,⟨⟨Z1049,(R (R (R Z7753 u28 28) u99 99) u119 119),Z1049,Z1049⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R Z4849 u12 12) u76 76),Z5700⟩,⟨(R Z1340 u94 94),(R Z2821 u117 117),Z5265,(R Z5858 u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6733,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1827,Z3545,(R Z5444 u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R Z7288 u75 75) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u43 Z2194 43),(R (R Z4792 u12 12) u76 76),Z5591⟩,⟨⟨Z1112,(R Z7792 u116 116),Z1112,Z1112⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z4879 u12 12) u76 76) u117 117),Z5745⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R u57 Z2947 57),Z5301,Z6016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6316,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u126 (R u121 Z2997 121) 126),Z5360⟩,⟨⟨(R Z487 u76 76),(R Z6856 u99 99),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u104 Z1963 104),(R Z4539 u117 117),(R Z5486 u91 91)⟩,⟨⟨Z908,(R (R Z7486 u111 111) u116 116),Z908,Z908⟩,Z2285,(R (R Z4815 u12 12) u76 76),Z5640⟩,⟨(R Z1203 u20 20),(R (R Z2663 u99 99) u116 116),Z4946,Z5786⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6492 u119 119),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1739,(R u63 Z3231 63),Z5390⟩,⟨⟨Z689,(R Z6992 u28 28),Z689,Z689⟩,(R u57 (R u43 Z2086 43) 57),(R (R Z4741 u12 12) u76 76),Z5509⟩,⟨⟨(R u84 Z1008 84),(R Z7737 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u63 Z2404 63),(R (R (R Z4834 u12 12) u76 76) u117 117),Z5684⟩,⟨(R u121 Z1280 121),Z2735,(R Z5214 u91 91),Z5840⟩⟩,⟨⟨⟨Z293,(R (R Z6644 u99 99) u111 111),Z293,Z293⟩,Z1760,Z3384,(R Z5423 u91 91)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z7220 u75 75) u99 99),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4777 u12 12) u76 76),(R Z5562 u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z7766 u28 28) u111 111) u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u57 Z2518 57),(R (R Z4854 u12 12) u76 76),Z5710⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2836 63),(R Z5273 u117 117),Z5866⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z6777 u77 77) u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1834,Z3645,(R Z5452 u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R Z7305 u77 77) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u43 Z2207 43),(R (R Z4796 u12 12) u76 76),Z5609⟩,⟨⟨(R Z1124 u94 94),(R (R Z7796 u116 116) u119 119),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2605,(R (R Z4884 u12 12) u76 76),Z5763⟩,⟨(R (R Z1498 u77 77) u94 94),(R u121 Z2951 121),(R Z5308 u117 117),Z6068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6188 u75 75),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u63 Z1560 63),(R u121 Z2956 121),(R Z5324 u91 91)⟩,⟨⟨Z450,(R Z6791 u116 116),Z450,Z450⟩,(R u104 Z1862 104),Z3823,(R Z5462 u91 91)⟩,⟨⟨(R u84 Z892 84),(R Z7444 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u43 Z2245 43),(R (R (R Z4802 u12 12) u76 76) u91 91),Z5625⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z7821 u99 99) u101 101) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2612 u116 116),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6416,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1658 u94 94) u128 128),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z5367⟩,⟨⟨(R u43 Z512 43),(R (R Z6872 u101 101) u116 116),(R u43 Z512 43),(R u43 Z512 43)⟩,(R u104 (R u103 Z2058 103) 104),Z4641,(R Z5492 u91 91)⟩,⟨⟨(R Z940 u20 20),(R (R Z7596 u28 28) u119 119),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2293 u76 76) u107 107),(R (R Z4821 u12 12) u76 76),(R Z5648 u117 117)⟩,⟨(R u84 Z1226 84),Z2669,(R Z4963 u91 91),Z5821⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6536 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1746,Z3319,Z5397⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z7061 u77 77) u99 99),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u57 Z2100 57),(R (R (R Z4747 u12 12) u76 76) u117 117),Z5519⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7744 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2461,(R (R Z4841 u12 12) u76 76),Z5691⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2744 u54 54) u61 61) u181 181),Z5227,(R Z5847 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6704 u111 111) u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u43 Z1773 43),Z3447,(R Z5431 u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2171,(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z5577 u117 117)⟩,⟨⟨Z1082,(R Z7775 u119 119),Z1082,Z1082⟩,(R u121 Z2542 121),(R (R Z4863 u12 12) u76 76),Z5730⟩,⟨(R u84 Z1438 84),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5288 u117 117),Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6232 u75 75) u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1602 u79 79) u91 91) u127 127),(R u121 Z2960 121),Z5346⟩,⟨⟨Z472,(R (R Z6842 u28 28) u101 101),Z472,Z472⟩,(R Z1897 u39 39),(R (R Z3987 u12 12) u76 76),(R (R Z5469 u91 91) u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z7459 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2253,(R (R (R Z4807 u12 12) u76 76) u91 91),Z5630⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z7831 u99 99) u111 111) u119 119),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2623,(R (R Z4895 u12 12) u76 76),Z5776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6444 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1706 u99 99) u101 101),(R (R Z3119 u116 116) u128 128),Z5371⟩,⟨⟨Z623,Z6892,Z623,Z623⟩,(R u104 (R u103 Z2064 103) 104),(R Z4679 u117 117),(R Z5497 u91 91)⟩,⟨⟨(R u84 Z997 84),(R (R Z7615 u99 99) u111 111),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2313,(R (R Z4826 u12 12) u76 76),Z5664⟩,⟨(R u57 Z1242 57),Z2677,(R Z5052 u117 117),Z5829⟩⟩,⟨⟨⟨Z267,(R Z6576 u99 99),Z267,Z267⟩,Z1753,Z3326,Z5401⟩,⟨⟨(R u7 Z719 7),(R Z7080 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2119 121),(R (R (R Z4769 u12 12) u76 76) u91 91),Z5544⟩,⟨⟨Z1023,(R (R Z7750 u28 28) u99 99),Z1023,Z1023⟩,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z4845 u12 12) u76 76) u117 117),Z5696⟩,⟨(R Z1336 u94 94),(R u126 Z2815 126),Z5250,Z5854⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6715 u77 77),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1821,Z3501,(R Z5437 u91 91)⟩,⟨⟨(R u1 Z830 1),(R (R Z7263 u75 75) u116 116),(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z2187 u110 110),(R (R Z4788 u12 12) u76 76),Z5584⟩,⟨⟨Z1103,(R (R Z7781 u99 99) u119 119),Z1103,Z1103⟩,Z2563,(R (R Z4876 u12 12) u76 76),Z5740⟩,⟨Z1461,(R (R (R Z2926 u116 116) u119 119) u128 128),Z5295,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6272 u77 77) u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1606,(R u121 Z2964 121),Z5356⟩,⟨⟨Z484,(R Z6853 u111 111),Z484,Z484⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z4239 u117 117),(R Z5483 u91 91)⟩,⟨⟨(R u84 Z905 84),(R (R Z7471 u99 99) u111 111),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2279,(R (R (R Z4811 u12 12) u76 76) u91 91),Z5635⟩,⟨⟨Z1197,(R (R (R Z7852 u111 111) u116 116) u119 119),Z1197,Z1197⟩,(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R Z4901 u12 12) u76 76),Z5781⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6468 u99 99),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1726,(R u126 (R u121 Z3157 121) 126),(R Z5378 u117 117)⟩,⟨⟨Z654,(R (R Z6925 u77 77) u99 99),Z654,Z654⟩,(R u104 Z2073 104),(R (R Z4738 u12 12) u76 76),(R (R Z5503 u91 91) u117 117)⟩,⟨⟨(R u84 Z1002 84),(R Z7657 u111 111),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u111 111),(R (R Z4831 u12 12) u76 76),Z5680⟩,⟨(R u121 Z1270 121),(R Z2690 u20 20),Z5205,Z5835⟩⟩,⟨⟨⟨Z290,(R Z6600 u119 119),Z290,Z290⟩,Z1757,Z3372,Z5415⟩,⟨⟨Z778,(R (R Z7134 u28 28) u111 111),Z778,Z778⟩,Z2145,(R (R Z4773 u12 12) u76 76),Z5549⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z7763 u28 28) u111 111),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2507,(R (R Z4851 u12 12) u76 76),(R Z5702 u117 117)⟩,⟨Z1352,Z2826,Z5269,Z5860⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6738 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1828,Z3611,(R Z5447 u91 91)⟩,⟨⟨(R u65 Z847 65),(R (R Z7289 u75 75) u119 119),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u43 Z2196 43),(R (R Z4793 u12 12) u76 76),Z5600⟩,⟨⟨Z1114,(R Z7793 u119 119),Z1114,Z1114⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4880 u12 12) u76 76),(R Z5748 u117 117)⟩,⟨(R Z1495 u94 94),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5304,(R Z6020 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6340 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 (R u121 Z2998 121) 126),Z5361⟩,⟨⟨(R Z488 u76 76),Z6859,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u104 Z1966 104),Z4543,(R Z5488 u91 91)⟩,⟨⟨Z910,Z7535,Z910,Z910⟩,(R Z2289 u107 107),(R (R Z4816 u12 12) u76 76),(R Z5643 u117 117)⟩,⟨(R Z1205 u20 20),(R (R (R Z2664 u99 99) u116 116) u119 119),Z4949,Z5817⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6496 u28 28),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1740,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z5391⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R Z6994 u28 28) u99 99),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,(R u57 Z2089 57),(R (R Z4743 u12 12) u76 76),Z5511⟩,⟨⟨(R u84 Z1010 84),(R (R Z7739 u28 28) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u63 (R u43 Z2407 43) 63),(R (R Z4835 u12 12) u76 76),Z5685⟩,⟨(R Z1282 u91 91),Z2738,(R Z5215 u91 91),Z5841⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6648 u99 99) u116 116),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1761,Z3385,(R Z5425 u91 91)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z7248 u28 28) u75 75),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4778 u12 12) u76 76),Z5563⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z7768 u28 28) u116 116) u119 119),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u57 Z2524 57),(R (R Z4857 u12 12) u76 76),(R Z5713 u117 117)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2840 63),Z5274,(R Z5869 u117 117)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6785,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1838,Z3663,(R Z5457 u91 91)⟩,⟨⟨Z864,(R (R Z7354 u28 28) u77 77),Z864,Z864⟩,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R Z4797 u12 12) u76 76),Z5611⟩,⟨⟨(R Z1126 u94 94),(R Z7799 u99 99),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2607 u116 116),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z5764 u117 117)⟩,⟨Z1553,(R u121 Z2952 121),Z5310,(R Z6080 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6200 u75 75),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u63 Z1566 63),(R u121 Z2957 121),Z5332⟩,⟨⟨Z457,(R Z6839 u28 28),Z457,Z457⟩,(R (R Z1868 u99 99) u116 116),Z3854,(R Z5465 u91 91)⟩,⟨⟨(R u84 Z894 84),(R (R Z7446 u28 28) u99 99),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u43 Z2247 43),(R (R (R Z4803 u12 12) u76 76) u91 91),Z5627⟩,⟨⟨(R u7 Z1137 7),(R (R Z7828 u99 99) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2613,(R (R Z4891 u12 12) u76 76),Z5771⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6424 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z1672 1),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5368⟩,⟨⟨Z606,(R Z6879 u116 116),Z606,Z606⟩,(R u104 (R u103 Z2059 103) 104),Z4643,(R Z5494 u91 91)⟩,⟨⟨Z943,(R Z7598 u99 99),Z943,Z943⟩,(R Z2294 u76 76),(R (R (R Z4822 u12 12) u76 76) u117 117),Z5653⟩,⟨(R (R Z1232 u72 72) u87 87),Z2671,Z4966,Z5823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6540 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1749,Z3321,Z5398⟩,⟨⟨(R u7 Z707 7),Z7073,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2102 57),(R (R Z4748 u12 12) u76 76),Z5522⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z7745 u28 28) u111 111),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z4842 u12 12) u76 76),Z5693⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u126 Z2809 126),Z5233,(R Z5848 u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z6708 u111 111) u119 119),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,(R Z1788 u39 39),Z3469,(R Z5433 u91 91)⟩,⟨⟨(R u1 Z821 1),(R (R Z7258 u75 75) u99 99),(R u1 Z821 1),(R u1 Z821 1)⟩,Z2177,(R (R Z4785 u12 12) u76 76),Z5578⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7778 u99 99),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 Z2547 121),(R (R (R Z4864 u12 12) u76 76) u117 117),Z5735⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5289,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6248 u77 77),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1603 u79 79) u87 87) u127 127),(R u121 Z2961 121),Z5352⟩,⟨⟨Z473,(R Z6844 u28 28),Z473,Z473⟩,Z1924,(R (R Z3995 u12 12) u76 76),(R Z5470 u91 91)⟩,⟨⟨(R u84 Z902 84),(R Z7461 u99 99),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2254,(R (R (R Z4808 u12 12) u76 76) u91 91),Z5632⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z7832 u99 99) u116 116) u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2626,(R (R Z4896 u12 12) u76 76),Z5777⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6448 u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1712,(R Z3120 u128 128),Z5374⟩,⟨⟨Z625,(R Z6894 u99 99),Z625,Z625⟩,(R u104 Z2067 104),Z4683,(R (R Z5499 u91 91) u117 117)⟩,⟨⟨(R u84 Z998 84),(R (R Z7630 u111 111) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4827 u12 12) u76 76),Z5665⟩,⟨(R u57 Z1245 57),Z2678,Z5196,Z5830⟩⟩,⟨⟨⟨Z268,(R Z6580 u101 101),Z268,Z268⟩,Z1754,Z3351,Z5403⟩,⟨⟨(R u7 Z720 7),(R Z7089 u101 101),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2126 121),(R (R Z4770 u12 12) u76 76),Z5545⟩,⟨⟨Z1032,(R (R (R Z7751 u28 28) u99 99) u111 111),Z1032,Z1032⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z4846 u12 12) u76 76),(R Z5698 u117 117)⟩,⟨(R Z1337 u94 94),(R u126 Z2816 126),Z5251,Z5855⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6716,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1822,Z3505,(R Z5438 u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7276 u75 75) u99 99) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2188 u110 110),(R (R Z4789 u12 12) u76 76),Z5588⟩,⟨⟨Z1105,(R Z7783 u101 101),Z1105,Z1105⟩,Z2564,(R (R Z4877 u12 12) u76 76),Z5741⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2945 57),Z5296,Z6000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6284 u77 77) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 (R u121 Z2992 121) 126),Z5358⟩,⟨⟨Z485,(R Z6854 u116 116),Z485,Z485⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z4437,(R (R Z5484 u91 91) u117 117)⟩,⟨⟨(R u84 Z906 84),(R (R Z7472 u99 99) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2280,(R (R Z4813 u12 12) u76 76),Z5638⟩,⟨Z1198,(R (R Z2661 u116 116) u119 119),Z4934,(R Z5783 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z6472 u101 101),Z141,Z141⟩,Z1729,(R u126 Z3197 126),Z5379⟩,⟨⟨Z657,Z6937,Z657,Z657⟩,(R u104 (R Z2082 u72 72) 104),(R (R Z4739 u12 12) u76 76),(R (R Z5504 u91 91) u117 117)⟩,⟨⟨(R u84 Z1004 84),(R Z7659 u119 119),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R (R Z2347 u77 77) u101 101) u111 111),(R (R Z4832 u12 12) u76 76),Z5682⟩,⟨(R u121 Z1271 121),(R Z2692 u20 20),Z5206,Z5838⟩⟩,⟨⟨⟨Z291,(R Z6628 u119 119),Z291,Z291⟩,Z1758,Z3373,(R Z5419 u91 91)⟩,⟨⟨(R Z780 u12 12),(R (R Z7135 u28 28) u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2151,(R (R Z4774 u12 12) u76 76),Z5560⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z7764 u28 28) u116 116),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u57 Z2509 57),(R (R Z4852 u12 12) u76 76),(R Z5703 u117 117)⟩,⟨Z1358,(R u63 Z2827 63),Z5270,(R Z5863 u117 117)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z6764 u77 77),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1832,Z3613,(R Z5448 u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z7298 u77 77),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u43 Z2198 43),(R (R Z4794 u12 12) u76 76),Z5601⟩,⟨⟨Z1118,(R (R Z7794 u111 111) u116 116),Z1118,Z1118⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4881 u12 12) u76 76),Z5750⟩,⟨(R (R Z1496 u77 77) u94 94),(R u121 Z2949 121),Z5305,(R Z6028 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6364 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1640,(R u121 Z3046 121),Z5363⟩,⟨⟨(R Z489 u76 76),(R Z6861 u116 116),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1969,Z4561,(R Z5489 u91 91)⟩,⟨⟨Z915,(R (R Z7590 u28 28) u99 99),Z915,Z915⟩,(R (R Z2290 u76 76) u107 107),(R (R Z4818 u12 12) u76 76),Z5644⟩,⟨(R u84 Z1219 84),(R (R Z2665 u99 99) u119 119),(R Z4952 u91 91),Z5818⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z6500,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,Z1741,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z5392⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z7002 u99 99),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,(R u57 Z2091 57),(R (R Z4744 u12 12) u76 76),Z5513⟩,⟨⟨(R u84 Z1013 84),(R (R Z7740 u28 28) u119 119),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u63 Z2411 63),(R (R Z4836 u12 12) u76 76),Z5688⟩,⟨Z1288,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5216 u91 91),(R Z5843 u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z6652 u99 99) u119 119),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1762,Z3388,(R Z5426 u91 91)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z7249 u28 28) u75 75),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4779 u12 12) u76 76),Z5564⟩,⟨⟨Z1076,Z7772,Z1076,Z1076⟩,(R u57 Z2525 57),(R (R Z4860 u12 12) u76 76),Z5714⟩,⟨(R u84 Z1431 84),Z2878,Z5275,Z5956⟩⟩,⟨⟨⟨(R (R Z436 u75 75) u77 77),(R Z6786 u99 99),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,(R u104 Z1855 104),Z3756,(R Z5458 u91 91)⟩,⟨⟨Z869,(R (R (R Z7355 u28 28) u77 77) u99 99),Z869,Z869⟩,Z2242,(R (R (R Z4799 u12 12) u76 76) u91 91),Z5612⟩,⟨⟨(R Z1127 u94 94),(R (R Z7801 u99 99) u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2608 u116 116),(R (R Z4886 u12 12) u76 76),Z5765⟩,⟨Z1554,(R u121 Z2953 121),(R Z5316 u91 91),(R Z6092 u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16785 ok16785)
