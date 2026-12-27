import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13690830902) (lf 57349) (lf 57349)) (node (lf 3020193804) (lf 1130514566271811592) (lf 3020193804) (lf 3020193804)) (node (lf 14564368595) (lf 882790194729222170) (lf 14564368595) (lf 14564368595)) (lf 3178821)) (node (node (lf 774704907479523460) (lf 16107044922) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148170917) (lf 134700510019610) (lf 12148170917) (lf 12148170917)) (node (lf 57731139264549) (lf 1071975470918910040) (lf 57731139264549) (lf 57731139264549)) (lf 8456585227)) (node (node (lf 48930482233367) (lf 954873080621727816) (lf 48930482233367) (lf 48930482233367)) (node (lf 55530505183301) (lf 1103492971191943216) (lf 55530505183301) (lf 55530505183301)) (lf 69826438324327) (lf 1117015860944044056)) (node (node (lf 864779649745649808) (lf 15301689444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 110514207752328) (lf 1130534363252768862) (lf 110514207752328) (lf 110514207752328)) (lf 1121531563521802424) (lf 1035926877187260468))) (node (node (node (lf 1597575) (lf 16643981366) (lf 1597575) (lf 1597575)) (node (lf 7449600047) (lf 1103473177566429196) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 891800694129475616) (lf 136904298930389) (lf 136904298930389)) (lf 3178841)) (node (node (lf 927837191354318982) (lf 131948912394298) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959832602) (lf 1130525562998865952) (lf 3959832602) (lf 3959832602)) (node (lf 65428391780391) (lf 8191327250706466537534) (lf 65428391780391) (lf 65428391780391)) (lf 109955995058200)) (node (node (lf 2147721242) (lf 1035937872572366920) (lf 2147721242) (lf 2147721242)) (node (lf 125907571875973) (lf 138002266783818) (lf 125907571875973) (lf 125907571875973)) (lf 62129856716849) (lf 8412580074508629049372)) (node (node (lf 55528894341157) (lf 126452293746778) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 909828288926007304) (lf 44535388921925) (lf 44535388921925)) (lf 3293443) (lf 116560312827956))) (node (node (node (lf 1155205) (lf 1080990361923141686) (lf 1155205) (lf 1155205)) (node (lf 91882494649641645491191824) (lf 1130488178931875862) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12913153249393756454942) (lf 7305766428382346068006) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1080958476085461003)) (node (node (lf 11879456905) (lf 125357211287616) (lf 11879456905) (lf 11879456905)) (node (lf 12819218590) (lf 1103500666968145956) (lf 12819218590) (lf 12819218590)) (node (lf 66527500755045) (lf 909835981749305414) (lf 66527500755045) (lf 66527500755045)) (lf 1035933474257109016)) (node (node (lf 4228112407) (lf 9150611993433217990732) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1103512763341062206) (lf 127007486189767) (lf 127007486189767)) (lf 2007219) (lf 85770363551772)) (node (node (lf 10847144907794593103878) (lf 1117018060370149476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 882780300735184904) (lf 6376005711) (lf 6376005711)) (lf 3211535) (lf 105557411708982))) (node (node (node (lf 79791760533807327459983364) (lf 1035933474257109050) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 132504104607889) (lf 1130525562327777302) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101313240) (lf 1071961177267748926) (lf 15101313240) (lf 15101313240)) (lf 1026932871938015243)) (node (node (lf 14295670917) (lf 1035933474525855808) (lf 14295670917) (lf 14295670917)) (node (lf 4765294659) (lf 134701315129382) (lf 4765294659) (lf 4765294659)) (lf 7181451338) (lf 1008922871206674456)) (node (node (lf 35736342732825) (lf 1035944470984310868) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 1130534361642156102) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 900814491930394668)) (node (node (lf 12416589961) (lf 1103469878763061256) (lf 12416589961) (lf 12416589961)) (node (lf 62127843418185) (lf 8191210129628363997196) (lf 62127843418185) (lf 62127843418185)) (lf 3277089) (lf 1008911876090232886)))) (node (node (node (node (lf 548869) (lf 1117004865827602486) (lf 548869) (lf 548869)) (node (lf 11611185293) (lf 1130522262853320712) (lf 11611185293) (lf 11611185293)) (node (lf 53332287332425) (lf 855785095008075808) (lf 53332287332425) (lf 53332287332425)) (lf 3162439)) (node (node (lf 385035) (lf 126450683035706) (lf 385035) (lf 385035)) (node (lf 34638307680279) (lf 1103473178908606496) (lf 34638307680279) (lf 34638307680279)) (node (lf 55531914428452) (lf 7969876249829001691198) (lf 55531914428452) (lf 55531914428452)) (lf 1035913683047514136)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1103500667773452336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110621361578709332299202606) (lf 126450951569432)) (node (node (lf 1008911880453062800) (lf 15435907174) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 828747002958528520) (lf 1663051) (lf 1663051)) (lf 2007277) (lf 98963160514612))) (node (node (node (lf 873787397950718084) (lf 7114276918) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040468655) (lf 1103486371706159116) (lf 16040468655) (lf 16040468655)) (node (lf 123159866671304) (lf 7969849213937586257956) (lf 123159866671304) (lf 123159866671304)) (lf 3178857)) (node (node (lf 3288473613) (lf 131949851967546) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 1103473179177041956) (lf 69823350956091) (lf 69823350956091)) (node (lf 127008828350631) (lf 8781650082664010203198) (lf 127008828350631) (lf 127008828350631)) (lf 125351036895256)) (node (node (lf 88521223397517) (lf 1080973869248757832) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167502018) (lf 134705074077790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507124990128) (lf 900805695837372444)) (node (node (lf 12148056227) (lf 131949851967578) (lf 12148056227) (lf 12148056227)) (node (lf 43985633099788) (lf 101164197412872) (lf 43985633099788) (lf 43985633099788)) (lf 3211529) (lf 125356405981236))) (node (node (node (lf 1613957) (lf 136347495776310) (lf 1613957) (lf 1613957)) (node (lf 12953460911) (lf 1130494776001740822) (lf 12953460911) (lf 12953460911)) (node (lf 123160269275294) (lf 909818391173873702) (lf 123160269275294) (lf 123160269275294)) (lf 7113981963)) (node (node (lf 1237139) (lf 12885934144) (lf 1237139) (lf 1237139)) (node (lf 4362584096) (lf 1103512761596231716) (lf 4362584096) (lf 4362584096)) (node (lf 66527500755017) (lf 972886377069412422) (lf 66527500755017) (lf 66527500755017)) (lf 13422362648)) (node (node (lf 10805829783) (lf 1080976069211586636) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278150) (lf 1103500669115629636) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023603) (lf 864785690750533676)) (node (node (lf 15503515811) (lf 1080990362862747750) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 909801896888844296) (lf 7449731147) (lf 7449731147)) (lf 3326223) (lf 123151745237046))) (node (node (node (lf 13490069641) (lf 13422362682) (lf 13490069641) (lf 13490069641)) (node (lf 3959857203) (lf 1130491477735243802) (lf 3959857203) (lf 3959857203)) (node (lf 15101264032) (lf 999906881764573252) (lf 15101264032) (lf 15101264032)) (lf 737291)) (node (node (lf 116560313335940) (lf 1080969471202246720) (lf 116560313335940) (lf 116560313335940)) (node (lf 13624713411) (lf 1103503965637296166) (lf 13624713411) (lf 13624713411)) (lf 15906676941) (lf 15033171992)) (node (node (lf 53330676293657) (lf 15301640282) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333745221) (lf 134703731245130) (lf 57730333745221) (lf 57730333745221)) (lf 8523800679) (lf 11543756844)) (node (node (lf 101166211170440) (lf 1103473177297993736) (lf 101166211170440) (lf 101166211170440)) (node (lf 101553901283135817486237712) (lf 855785094336987158) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162407) (lf 1116998268757737526)))) (node (node (node (node (lf 286739) (lf 1026937269984591926) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 137997836943368) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972287513) (lf 999900283084193824) (lf 48933972287513) (lf 48933972287513)) (lf 3293511)) (node (node (lf 1433745) (lf 123152416636986) (lf 1433745) (lf 1433745)) (node (lf 136902151184565) (lf 134702523744288) (lf 136902151184565) (lf 136902151184565)) (node (lf 1099004218327990436) (lf 891817185193279550) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 11543085080)) (node (node (lf 85231410240267290920763402) (lf 13422805064) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 1103512762401538096) (lf 125907571876035) (lf 125907571876035)) (lf 131957436235950) (lf 85765799723036)) (node (node (lf 11208532131) (lf 16107044970) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 828750301493461000) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826908110942) (lf 864790092957876276))) (node (node (node (lf 4630585349) (lf 1035951066443415606) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 1130512367516958732) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 882806693175001126) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3285391)) (node (node (lf 5435957257) (lf 8412616123096857378880) (lf 5435957257) (lf 5435957257)) (node (lf 34638576148511) (lf 134702523777060) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 891820485338775620) (lf 135805189808295) (lf 135805189808295)) (lf 8456159256)) (node (node (lf 1302559) (lf 1080973870188331080) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 138004682702958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974947) (lf 136349911810076)) (node (node (lf 15369347237) (lf 1117015861346893920) (lf 15369347237) (lf 15369347237)) (node (lf 130305886822541) (lf 855758701360300040) (lf 130305886822541) (lf 130305886822541)) (lf 3326217) (lf 136351522422836))) (node (node (node (lf 319495) (lf 136347898544182) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 138001058545686) (lf 11879686289) (lf 11879686289)) (node (lf 14966964382) (lf 1071957878195994672) (lf 14966964382) (lf 14966964382)) (lf 105557411708939)) (node (node (lf 10403111059) (lf 105560230543424) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 138001058676774) (lf 106115691389089) (lf 106115691389089)) (node (lf 66528037642313) (lf 111057654382666) (lf 66528037642313) (lf 66528037642313)) (lf 109958276907032)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 1130514570432561222) (lf 48933166964805) (lf 48933166964805)) (lf 1859795) (lf 1116987273641377836)) (node (node (lf 12416508069) (lf 136347898544234) (lf 12416508069) (lf 12416508069)) (node (lf 13893198023) (lf 74773770665992) (lf 13893198023) (lf 13893198023)) (lf 3293463) (lf 131948912001078))) (node (node (node (lf 614411) (lf 1035940071326974010) (lf 614411) (lf 614411)) (node (lf 3959840787) (lf 138001058578458) (lf 3959840787) (lf 3959840787)) (node (lf 6778806339) (lf 108864000032838) (lf 6778806339) (lf 6778806339)) (lf 16643981323)) (node (node (lf 10256524826167014998022) (lf 1116998269160849472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161600707) (lf 1103512761730449446) (lf 14161600707) (lf 14161600707)) (lf 1957999) (lf 16107044888)) (node (node (lf 87046201075363972919787536) (lf 1032282) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852041) (lf 138003608223824) (lf 48933703852041) (lf 48933703852041)) (lf 2039929) (lf 1035922480751755308)) (node (node (lf 11678351522) (lf 134702523547656) (lf 11678351522) (lf 11678351522)) (node (lf 6107603027) (lf 999900282413105174) (lf 6107603027) (lf 6107603027)) (lf 3309863) (lf 13422362678)))) (node (node (node (node (lf 1204357) (lf 15033172022) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 1130485979237498892) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769369) (lf 855771895499833376) (lf 66526963769369) (lf 66526963769369)) (lf 3211601)) (node (node (lf 1695879) (lf 125352782102586) (lf 1695879) (lf 1695879)) (node (lf 34638576115739) (lf 1130512368859136032) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616135) (lf 8781541996272953114686) (lf 61029942616135) (lf 61029942616135)) (lf 1026919677798285336)) (node (node (lf 10470252690) (lf 1026930673317609544) (lf 10470252690) (lf 10470252690)) (node (lf 117111747322053) (lf 134703329247300) (lf 117111747322053) (lf 117111747322053)) (lf 131407076245678) (lf 1035913683047727132)) (node (node (lf 1368227) (lf 16644030584) (lf 1368227) (lf 1368227)) (node (lf 13826097355) (lf 828753600028393480) (lf 13826097355) (lf 13826097355)) (lf 3187075) (lf 8412616116499787612212))) (node (node (node (lf 9463472261) (lf 125351439925302) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 1130525561656688652) (lf 35737416622125) (lf 35737416622125)) (node (lf 51683154083914) (lf 972878685722574886) (lf 51683154083914) (lf 51683154083914)) (lf 3219847)) (node (node (lf 9731940489) (lf 918839885556187200) (lf 9731940489) (lf 9731940489)) (node (lf 12886466734) (lf 1130512369127571492) (lf 12886466734) (lf 12886466734)) (node (lf 1108012517094375590) (lf 999906875724660804) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136347495383064)) (node (node (lf 6375612447) (lf 136353133035596) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 138001460625470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 64877763379250) (lf 1035913683316555804)) (node (node (lf 125906229502117) (lf 1080989262411546724) (lf 125906229502117) (lf 125906229502117)) (node (lf 129756131000460) (lf 7453367386077380771848) (lf 129756131000460) (lf 129756131000460)) (lf 3260685) (lf 1026919679543509044))) (node (node (node (lf 1368199) (lf 12885426234) (lf 1368199) (lf 1368199)) (node (lf 132503030833297) (lf 1130514567211335702) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332689952801) (lf 104465953325118) (lf 53332689952801) (lf 53332689952801)) (lf 12885426187)) (node (node (lf 14295670931) (lf 8486511185782886891584) (lf 14295670931) (lf 14295670931)) (node (lf 106115624272032) (lf 1130511269750145062) (lf 106115624272032) (lf 106115624272032)) (node (lf 61030076801099) (lf 122052770775120) (lf 61030076801099) (lf 61030076801099)) (lf 1008918473160097816)) (node (node (lf 14966841503) (lf 14228111444) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874311) (lf 1130525565549002822) (lf 57729796874311) (lf 57729796874311)) (lf 2040053) (lf 94566456180780)) (node (node (lf 12416508041) (lf 1103464381204840456) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 828759097855049740) (lf 16040714439) (lf 16040714439)) (lf 3277083) (lf 918839882200645686))) (node (node (node (lf 81000833945388945089052676) (lf 14227767354) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1130514567479771162) (lf 1482805) (lf 1482805)) (node (lf 15504007363) (lf 122058139484240) (lf 15504007363) (lf 15504007363)) (lf 1080989262411497483)) (node (node (lf 86871553228934) (lf 116561655005256) (lf 86871553228934) (lf 86871553228934)) (node (lf 8338874188302428700867) (lf 1130507971886301232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856929839) (lf 8456454168)) (node (node (lf 106113677893777) (lf 131956428636256) (lf 106113677893777) (lf 106113677893777)) (node (lf 110514274869385) (lf 138004682096720) (lf 110514274869385) (lf 110514274869385)) (lf 8121024600) (lf 9150666019036560490540)) (node (node (lf 1417261) (lf 1103489669972656136) (lf 1417261) (lf 1417261)) (node (lf 48384216547396) (lf 855766399552307222) (lf 48384216547396) (lf 48384216547396)) (lf 3260721) (lf 109958276907062))))) (node (node (node (node (node (lf 90117) (lf 112156226453558) (lf 90117) (lf 90117)) (node (lf 11879686309) (lf 134699301863432) (lf 11879686309) (lf 11879686309)) (node (lf 14564368581) (lf 882790196339834906) (lf 14564368581) (lf 14564368581)) (lf 3195205)) (node (node (lf 918820095555379332) (lf 16643981370) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622757) (lf 137999044902938) (lf 12416622757) (lf 12416622757)) (node (lf 57731139018789) (lf 130854232637544) (lf 57731139018789) (lf 57731139018789)) (lf 131949851967495)) (node (node (lf 48929945346057) (lf 13422510152) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042054213) (lf 1130514568956166192) (lf 55531042054213) (lf 55531042054213)) (lf 61030076833871) (lf 123153758814232)) (node (node (lf 1008894837821505680) (lf 131956697071716) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 972888033719779464) (lf 134706147213416) (lf 972888033719779464) (lf 972888033719779464)) (lf 1121531563521802424) (lf 98963160481844))) (node (node (node (lf 1335443) (lf 1032246) (lf 1335443) (lf 1335443)) (node (lf 1450159) (lf 1130494775330652172) (lf 1450159) (lf 1450159)) (node (lf 136903762026697) (lf 87967910199328) (lf 136903762026697) (lf 136903762026697)) (lf 3342681)) (node (node (lf 1187857) (lf 136347495776314) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 134700912672800) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 972881980096708670) (lf 61029808136231) (lf 61029808136231)) (lf 112155286749208)) (node (node (lf 1946370060) (lf 8855473093253559795784) (lf 1946370060) (lf 1946370060)) (node (lf 125908377247941) (lf 16443179088) (lf 125908377247941) (lf 125908377247941)) (lf 62129454063665) (lf 8486367050803601473564)) (node (node (lf 10773132750418740527108) (lf 131948912394330) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921869) (lf 101164197216264) (lf 44535388921869) (lf 44535388921869)) (lf 3318163) (lf 8412670159695316156468))) (node (node (node (lf 11074117765) (lf 1117019159478976566) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333678096) (lf 1103469879702585366) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 105785658228184424664121374) (lf 855775195645329446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 94566456066059)) (node (node (lf 11879587985) (lf 12885770304) (lf 11879587985) (lf 11879587985)) (node (lf 1581121) (lf 1130525563267301412) (lf 1581121) (lf 1581121)) (node (lf 57731273498697) (lf 8191264204709729747014) (lf 57731273498697) (lf 57731273498697)) (lf 1116998268757737496)) (node (node (lf 6375596055) (lf 8855473095452583051340) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 1130534361105285182) (lf 927851487757353094) (lf 927851487757353094)) (lf 2056439) (lf 1080949680932519964)) (node (node (lf 10847144912192639614982) (lf 1080990361923174502) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449747535) (lf 891787498379329544) (lf 7449747535) (lf 7449747535)) (lf 3244303) (lf 112155286782006))) (node (node (node (lf 9740205138888510980100) (lf 105560230330426) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8855301943827497320592) (lf 134700241584150) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709958062240) (lf 891820490707484740) (lf 123709958062240) (lf 123709958062240)) (lf 112157300195339)) (node (node (lf 98966516678788) (lf 8855473088855513284672) (lf 98966516678788) (lf 98966516678788)) (node (lf 5033730115) (lf 137999850012710) (lf 5033730115) (lf 5033730115)) (lf 16175177957) (lf 1026937269984591896)) (node (node (lf 53328528777241) (lf 1080980466318524500) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852101) (lf 134703731048522) (lf 48933703852101) (lf 48933703852101)) (lf 8523817079) (lf 116559775957036)) (node (node (lf 828759099600830600) (lf 1130491476527284232) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192781) (lf 855760901994168332) (lf 62128917192781) (lf 62128917192781)) (lf 3326241) (lf 1026926274868150326)))) (node (node (node (node (lf 155659) (lf 112158642372662) (lf 155659) (lf 155659)) (node (lf 15906218149) (lf 1103503963624030216) (lf 15906218149) (lf 15906218149)) (node (lf 66526963769429) (lf 882806692772347936) (lf 66526963769429) (lf 66526963769429)) (lf 3211591)) (node (node (lf 647215) (lf 7114276922) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 1130494776672829472) (lf 34638307581975) (lf 34638307581975)) (node (lf 125909316706469) (lf 8191237178713918963774) (lf 125909316706469) (lf 125909316706469)) (lf 1116978477548142616)) (node (node (lf 50029725442067) (lf 13422641224) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681115943860034904068) (lf 1130525564072607792) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 132507192058063) (lf 126452293746712)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 7231817306008113594376) (lf 50032947060803) (lf 50032947060803)) (lf 16779215084) (lf 98964502691892))) (node (node (node (lf 1089541) (lf 131948912263222) (lf 1089541) (lf 1089541)) (node (lf 1433767) (lf 1130507969470382092) (lf 1433767) (lf 1433767)) (node (lf 136354476007636) (lf 855774096133701668) (lf 136354476007636) (lf 136354476007636)) (lf 3228009)) (node (node (lf 5435957261) (lf 136347898544186) (lf 5435957261) (lf 5435957261)) (node (lf 35738356211759) (lf 1130494776941264932) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805726941383) (lf 1071961172301643838) (lf 135805726941383) (lf 135805726941383)) (lf 126450682740760)) (node (node (lf 10537361549) (lf 1117002666804592712) (lf 10537361549) (lf 10537361549)) (node (lf 7822338331541218279556) (lf 138003608961118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507124990128) (lf 9150503880653881835548)) (node (node (lf 15369281699) (lf 1026943867457142880) (lf 15369281699) (lf 15369281699)) (node (lf 42336164282380) (lf 1071957875511640072) (lf 42336164282380) (lf 42336164282380)) (lf 3227913) (lf 126455917625396))) (node (node (node (lf 13221798021) (lf 8456585270) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 1103478675795738646) (lf 16174686383) (lf 16174686383)) (node (lf 15034212510) (lf 8781559997477323096102) (lf 15034212510) (lf 15034212510)) (lf 136347495350279)) (node (node (lf 1269907) (lf 1008911876090445888) (lf 1269907) (lf 1269907)) (node (lf 35738289045536) (lf 1130534359360454692) (lf 35738289045536) (lf 35738289045536)) (node (lf 66528037642341) (lf 108858631127110) (lf 66528037642341) (lf 66528037642341)) (lf 1008916274136809496)) (node (node (lf 12819112095) (lf 1117004866230616140) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 1130525565414785092) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056419) (lf 900814488306368556)) (node (node (lf 15503581351) (lf 1117019159881777254) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 909801898499457032) (lf 6375989319) (lf 6375989319)) (lf 3162391) (lf 125351036928054))) (node (node (node (lf 900799099506311300) (lf 109959619084346) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3557187603) (lf 1130493676758532122) (lf 3557187603) (lf 3557187603)) (node (lf 1859683) (lf 107764488405060) (lf 1859683) (lf 1859683)) (lf 15033171979)) (node (node (lf 116560313417860) (lf 105561572851776) (lf 116560313417860) (lf 116560313417860)) (node (lf 14161584323) (lf 1130525563401519142) (lf 14161584323) (lf 14161584323)) (lf 15906676909) (lf 15301640216)) (node (node (lf 87045020344130017658339344) (lf 15435874394) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166948361) (lf 138002266128458) (lf 48933166948361) (lf 48933166948361)) (lf 8523800631) (lf 8486511174787770613804)) (node (node (lf 101166882275464) (lf 1130494775062216712) (lf 101166882275464) (lf 101166882275464)) (node (lf 101553901350691461298487312) (lf 882806692101259286) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211559) (lf 105561572507702)))) (node (node (node (node (lf 548883) (lf 1035944469373550646) (lf 548883) (lf 548883)) (node (lf 1062946280693858444) (lf 1103512759717183496) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426865689) (lf 101165808025632) (lf 66526426865689) (lf 66526426865689)) (lf 3342663)) (node (node (lf 1695889) (lf 123153758814266) (lf 1695889) (lf 1695889)) (node (lf 16711622837) (lf 138001058627616) (lf 16711622837) (lf 16711622837)) (node (lf 9003074083391570215076) (lf 7969885257028256448574) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1035922479140667416)) (node (node (lf 85232590831888008332066826) (lf 109959619231816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289283) (lf 1130534360165761072) (lf 117111747289283) (lf 117111747289283)) (lf 1080995317645164718) (lf 864776894657511452)) (node (node (lf 1351843) (lf 16643981418) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 7305631303900850290696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826908110910) (lf 7527172400960118521908))) (node (node (node (lf 2483134469) (lf 123152416636982) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 1130514566540247052) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905947) (lf 891813892429758502) (lf 52232909905947) (lf 52232909905947)) (lf 3309935)) (node (node (lf 3288604689) (lf 900825487046672448) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 138001058660388) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720846534) (lf 909834882237677636) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 105557411708952)) (node (node (lf 2214846491) (lf 1117002667207360584) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1130511271360757822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 974931) (lf 8412724189696705167388)) (node (node (lf 12148056197) (lf 8855473108646722584676) (lf 12148056197) (lf 12148056197)) (node (lf 129756131049668) (lf 8191210127429340741640) (lf 129756131049668) (lf 129756131049668)) (lf 3178765) (lf 12080627764))) (node (node (node (lf 581639) (lf 900825483422728250) (lf 581639) (lf 581639)) (node (lf 16174686381) (lf 1130507970141470742) (lf 16174686381) (lf 16174686381)) (node (lf 1843297) (lf 7969849220534656024624) (lf 1843297) (lf 1843297)) (lf 475147)) (node (node (lf 12013756563) (lf 1080969471202115648) (lf 12013756563) (lf 12013756563)) (node (lf 106115691323553) (lf 1103486373450989606) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282196222757368004680) (lf 1071967769371410506) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1080973869248479256)) (node (node (lf 14966579355) (lf 14227947604) (lf 14966579355) (lf 14966579355)) (node (lf 57729259987013) (lf 134703462613062) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 94566456148012)) (node (node (lf 11208532105) (lf 1117024657439916144) (lf 11208532105) (lf 11208532105)) (node (lf 14966972619) (lf 972852293282758664) (lf 14966972619) (lf 14966972619)) (lf 3326231) (lf 136347495383094))) (node (node (node (lf 1155085) (lf 112157300195386) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1130507970409906202) (lf 12148170915) (lf 12148170915)) (node (lf 15504023779) (lf 1071965575314260038) (lf 15504023779) (lf 15504023779)) (lf 1032203)) (node (node (lf 10256632915856673923078) (lf 112163608428616) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15235342531) (lf 1130534359494672422) (lf 15235342531) (lf 15235342531)) (lf 62129856929895) (lf 16643981336)) (node (node (lf 106113677910173) (lf 125359358771296) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874249) (lf 16442523728) (lf 57729796874249) (lf 57729796874249)) (lf 66528373178456) (lf 1080958476085968940)) (node (node (lf 1425580) (lf 138001058430984) (lf 1425580) (lf 1425580)) (node (lf 14295916739) (lf 101165136936982) (lf 14295916739) (lf 14295916739)) (lf 3178801) (lf 109957203165238)))) (node (node (node (node (lf 1335429) (lf 15301640246) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 1130488178260787212) (lf 7449485359) (lf 7449485359)) (node (lf 66526426767385) (lf 7969849211738563002400) (lf 66526426767385) (lf 66526426767385)) (lf 3244369)) (node (node (lf 1433759) (lf 126450951569466) (lf 1433759) (lf 1433759)) (node (lf 4161232946) (lf 1130514567882424352) (lf 4161232946) (lf 4161232946)) (node (lf 61029942616103) (lf 972881979022901310) (lf 61029942616103) (lf 61029942616103)) (lf 1035926877187244056)) (node (node (lf 10604470418) (lf 8855464086054305038408) (lf 10604470418) (lf 10604470418)) (node (lf 125907840344261) (lf 134703463465030) (lf 125907840344261) (lf 125907840344261)) (lf 1974385) (lf 1116978477548355612)) (node (node (lf 1466531) (lf 123153758814298) (lf 1466531) (lf 1466531)) (node (lf 13691871426) (lf 855785093397463048) (lf 13691871426) (lf 13691871426)) (lf 3195139) (lf 7822338320538517733428))) (node (node (node (lf 1122437) (lf 1117018059967332406) (lf 1122437) (lf 1122437)) (node (lf 62126769446957) (lf 134699570495500) (lf 62126769446957) (lf 62126769446957)) (node (lf 51683154018330) (lf 999900283486847014) (lf 51683154018330) (lf 51683154018330)) (lf 954848888546885643)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (node (lf 12886466718) (lf 1130514568150859812) (lf 12886466718) (lf 12886466718)) (node (lf 1108016365720617126) (lf 107759119499332) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 8456192024)) (node (node (lf 2080595991) (lf 1117004865827717196) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 1130525565012131902) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2023669) (lf 8855473069064303984668)) (node (node (lf 125906229436549) (lf 1117018059967381604) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 882780299124572168) (lf 1695823) (lf 1695823)) (lf 3293453) (lf 1035926878798266420))) (node (node (node (lf 1630343) (lf 105559156588602) (lf 1630343) (lf 1630343)) (node (lf 12953460881) (lf 134700241387542) (lf 12953460881) (lf 12953460881)) (node (lf 53332287299617) (lf 972881985465417790) (lf 53332287299617) (lf 53332287299617)) (lf 105559156588551)) (node (node (lf 12147990661) (lf 1008911878103760960) (lf 12147990661) (lf 12147990661)) (node (lf 106115624206496) (lf 1103490771497566246) (lf 106115624206496) (lf 106115624206496)) (node (lf 60480320979018) (lf 999917871512141912) (lf 60480320979018) (lf 60480320979018)) (lf 1035940071326973976)) (node (node (lf 8191210140627843104918) (lf 8412724220483030745172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453641) (lf 134703462809670) (lf 44535120453641) (lf 44535120453641)) (lf 2007269) (lf 864785693569187884)) (node (node (lf 12416589989) (lf 1130485978969063432) (lf 12416589989) (lf 12416589989)) (node (lf 16040845519) (lf 882806691430170636) (lf 16040845519) (lf 16040845519)) (lf 3178785) (lf 954868679756480566))) (node (node (node (lf 81000834017446539126980612) (lf 116556688949306) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557179428) (lf 137999044706330) (lf 3557179428) (lf 3557179428)) (node (lf 15504007331) (lf 12348883024) (lf 15504007331) (lf 15504007331)) (lf 125352782102539)) (node (node (lf 10134634630) (lf 8486457146985404858440) (lf 10134634630) (lf 10134634630)) (node (lf 1613893) (lf 1103489672657010736) (lf 1613893) (lf 1613893)) (lf 69826572574823) (lf 1026943867054456856)) (node (node (lf 123705863938193) (lf 136354475212896) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125705) (lf 134704670769240) (lf 119310502125705) (lf 119310502125705)) (lf 136905775325369) (lf 98959939256372)) (node (node (lf 26941055082509) (lf 1103490769484300296) (lf 26941055082509) (lf 26941055082509)) (node (lf 5906276434) (lf 828753601236353050) (lf 5906276434) (lf 5906276434)) (lf 3309873) (lf 1080973869248479286))))) (node (node (node (node (node (lf 155653) (lf 1035940071326974006) (lf 155653) (lf 155653)) (node (lf 11879686285) (lf 137997836746760) (lf 11879686285) (lf 11879686285)) (node (lf 1098997070630109380) (lf 84669375315994) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227973)) (node (node (lf 918828891648401540) (lf 1032250) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098979476296319140) (lf 1130534358689366042) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57181383442500) (lf 7305793463174249873470) (lf 57181383442500) (lf 57181383442500)) (lf 85765531074584)) (node (node (lf 48930482233353) (lf 123158724870216) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 134701986218032) (lf 55531042086981) (lf 55531042086981)) (lf 61030076833839) (lf 1035953265466703896)) (node (node (lf 1008911880453079196) (lf 136354743648356) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 118760746303624) (lf 138004682096744) (lf 118760746303624) (lf 118760746303624)) (lf 136905573990584) (lf 98964502659124))) (node (node (node (lf 1597587) (lf 125351037190198) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 1103478675124649996) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930377) (lf 828753601907441700) (lf 136904298930377) (lf 136904298930377)) (lf 3277151)) (node (node (lf 1140957193) (lf 8456585274) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 137999447556128) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526599) (lf 8781623061066245931070) (lf 131407143526599) (lf 131407143526599)) (lf 442392)) (node (node (lf 2147721228) (lf 9150620998433449492552) (lf 2147721228) (lf 2147721228)) (node (lf 125907840311429) (lf 16845832272) (lf 125907840311429) (lf 125907840311429)) (lf 132507192107185) (lf 864776898818342940)) (node (node (lf 10773348923200854310916) (lf 136347495776346) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 972878683709308936) (lf 42336231399437) (lf 42336231399437)) (lf 3350935) (lf 12080332852))) (node (node (node (lf 13221601413) (lf 126452293746742) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1130491477466808342) (lf 11879702701) (lf 11879702701)) (node (lf 12913288357382577569822) (lf 8781505954281794551846) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 12080021515)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (node (lf 35738356162593) (lf 134701181108260) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 909835983359918150) (lf 66528037642343) (lf 66528037642343)) (lf 105561572507672)) (node (node (lf 6375858207) (lf 1035940072937799756) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 1103490773510832196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023651) (lf 1116978477951549468)) (node (node (lf 10847144912193109417990) (lf 1117019159479009382) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 7969885227341442498568) (lf 5302214727) (lf 5302214727)) (lf 3260687) (lf 475190))) (node (node (node (lf 9740205143287027277830) (lf 1116998268757737530) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 137998776467478) (lf 1466419) (lf 1466419)) (node (lf 15101313184) (lf 909834889216999492) (lf 15101313184) (lf 15101313184)) (lf 1080976068271767563)) (node (node (lf 116558702723204) (lf 9150620994035402981440) (lf 116558702723204) (lf 116558702723204)) (node (lf 5033746499) (lf 1103500667102363686) (lf 5033746499) (lf 5033746499)) (lf 16175177933) (lf 1035944469373550616)) (node (node (lf 53330676293661) (lf 9150666041026793046100) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 138002265931850) (lf 57729796874309) (lf 57729796874309)) (lf 8121147495) (lf 8855392013067104190508)) (node (node (lf 101166882275492) (lf 1103472077786349576) (lf 101166882275492) (lf 101166882275492)) (node (lf 62128917192777) (lf 828750302432985110) (lf 62128917192777) (lf 62128917192777)) (lf 3178789) (lf 1035933474257109046)))) (node (node (node (node (lf 286731) (lf 14227767350) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 1130525561388253192) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332377) (lf 101165807829024) (lf 53332287332377) (lf 53332287332377)) (lf 3227975)) (node (node (lf 81605370723245044590002182) (lf 131948912263226) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65425170161687) (lf 1103478676466827296) (lf 65425170161687) (lf 65425170161687)) (node (lf 1099008066820260036) (lf 882809987549134910) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 85770362912792)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342723) (lf 134701986414640) (lf 112713432342723) (lf 112713432342723)) (lf 132507192058031) (lf 1117024657037197336)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 693629114774667272) (lf 58829979623499) (lf 58829979623499)) (lf 69826975227967) (lf 105565196386356))) (node (node (node (lf 872488965) (lf 8456454198) (lf 872488965) (lf 872488965)) (node (lf 1564847) (lf 1103489670241091596) (lf 1564847) (lf 1564847)) (node (lf 136354006204616) (lf 828759099599880230) (lf 136354006204616) (lf 136354006204616)) (lf 3309929)) (node (node (lf 2214731785) (lf 7822320312737077985344) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 1103478676735262756) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726941351) (lf 891820483728162884) (lf 135805726941351) (lf 135805726941351)) (lf 131948911968280)) (node (node (lf 10805813389) (lf 109959619362888) (lf 10805813389) (lf 10805813389)) (node (lf 8412634141899923931268) (lf 16443179112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175186096) (lf 125354795368476)) (node (node (lf 125906229436579) (lf 1035951068054077536) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 7231979435594699227144) (lf 112713566560397) (lf 112713566560397)) (lf 3260681) (lf 12080463924))) (node (node (node (lf 73735) (lf 1117024657037197366) (lf 73735) (lf 73735)) (node (lf 132504104607919) (lf 1130500273559961622) (lf 132504104607919) (lf 132504104607919)) (node (lf 123160269275294) (lf 855785096081817648) (lf 123160269275294) (lf 123160269275294)) (lf 136347495350283)) (node (node (lf 1466515) (lf 1026926274868363328) (lf 1466515) (lf 1466515)) (node (lf 4362469408) (lf 1130500274633703462) (lf 4362469408) (lf 4362469408)) (node (lf 62129454227529) (lf 972886378143219782) (lf 62129454227529) (lf 62129454227529)) (lf 1026930672914726936)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 134703328591940) (lf 1646665) (lf 1646665)) (lf 2056403) (lf 1035922479140749356)) (node (node (lf 1035923583015338118) (lf 1117024657037197418) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 972852292208951304) (lf 7449731143) (lf 7449731143)) (lf 3227927) (lf 126450682773558))) (node (node (node (lf 106507) (lf 954875276826345530) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1130494776270176282) (lf 3959873587) (lf 3959873587)) (node (lf 6913040483) (lf 1071964475802632260) (lf 6913040483) (lf 6913040483)) (lf 15435874315)) (node (node (lf 1237015) (lf 9150666030031676768320) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 134701315325990) (lf 15235326147) (lf 15235326147)) (lf 15906480301) (lf 15435874328)) (node (node (lf 87046200935750735069642768) (lf 16107044954) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 1130534361910591562) (lf 57729259970569) (lf 57729259970569)) (lf 16712130791) (lf 8486529189186280128556)) (node (node (lf 101166882259080) (lf 1103478674856214536) (lf 101166882259080) (lf 101166882259080)) (node (lf 101553901350691461298454544) (lf 101165136740374) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227943) (lf 918844280247222326)))) (node (node (node (node (lf 548899) (lf 116556688949302) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 1130534357481406472) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 1071957877122252832) (lf 66526963769417) (lf 66526963769417)) (lf 3195211)) (node (node (lf 1302663) (lf 125351439925306) (lf 1302663) (lf 1302663)) (node (lf 16711688377) (lf 1103486373048336416) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820014244) (lf 8191246185913173721150) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116987273641295896)) (node (node (lf 86871888846994) (lf 1008916276150272072) (lf 86871888846994) (lf 86871888846994)) (node (lf 125907840311491) (lf 134702926594110) (lf 125907840311491) (lf 125907840311491)) (lf 131957436039342) (lf 900805692213346332)) (node (node (lf 12013838499) (lf 136355548954736) (lf 12013838499) (lf 12013838499)) (node (lf 113263389532354) (lf 720650712538939400) (lf 113263389532354) (lf 113263389532354)) (lf 69826907979838) (lf 7822320306140008218676))) (node (node (node (lf 4630618117) (lf 1117015860944044086) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 134699570298892) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 909828290939273254) (lf 52232909840411) (lf 52232909840411)) (lf 3252619)) (node (node (lf 5436088337) (lf 7822338327135587500096) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705583) (lf 1130507971080994852) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720846502) (lf 909834883848290372) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 109955995090968)) (node (node (lf 2214846487) (lf 9150539935839179931724) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1130512370872401982) (lf 1630279) (lf 1630279)) (lf 974899) (lf 8486511165991677591580)) (node (node (lf 15369412773) (lf 9150621013826612281444) (lf 15369412773) (lf 15369412773)) (node (lf 112713499443340) (lf 855758702970912776) (lf 112713499443340) (lf 112713499443340)) (lf 3195149) (lf 8412724202890844700724))) (node (node (node (lf 1122439) (lf 918839882200645690) (lf 1122439) (lf 1122439)) (node (lf 106114751766673) (lf 1103489670912180246) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690018385) (lf 855780693203468336) (lf 53332690018385) (lf 53332690018385)) (lf 9060565050)) (node (node (lf 12147990675) (lf 105561572720704) (lf 12147990675) (lf 12147990675)) (node (lf 106115288670369) (lf 1130507971215212582) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196226605860044872) (lf 999917870841004112) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1117002666804314136)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 138001997496390) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 864785690750566444)) (node (node (lf 12416589991) (lf 1103458883646619656) (lf 12416589991) (lf 12416589991)) (node (lf 16040714443) (lf 999873891047030792) (lf 16040714443) (lf 16040714443)) (lf 3195163) (lf 8456192054))) (node (node (node (lf 42334217805837) (lf 1117004865827602490) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 1130511268944838682) (lf 12148170899) (lf 12148170899)) (node (lf 15369789635) (lf 111063023091786) (lf 15369789635) (lf 15369789635)) (lf 9060728922)) (node (node (lf 10256632915856606773254) (lf 918844282260521032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 134702523875376) (lf 14161633475) (lf 14161633475)) (lf 69826572574827) (lf 1032216)) (node (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745161) (lf 16845176912) (lf 57730333745161) (lf 57730333745161)) (lf 8121139304) (lf 1116987273641803820)) (node (node (lf 1409186) (lf 1103486371437723656) (lf 1409186) (lf 1409186)) (node (lf 14295916691) (lf 1071957876451164182) (lf 14295916691) (lf 14295916691)) (lf 3211569) (lf 1008916274136809526)))) (node (node (node (node (lf 1597573) (lf 15435874358) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 1130491476795719692) (lf 4228243495) (lf 4228243495)) (node (lf 12691792317210304249880) (lf 8191210140623480274976) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293521)) (node (node (lf 1695903) (lf 1080990361923141690) (lf 1695903) (lf 1695903)) (node (lf 34088820293658) (lf 134700912476192) (lf 34088820293658) (lf 34088820293658)) (node (lf 57731273252903) (lf 999903577189777470) (lf 57731273252903) (lf 57731273252903)) (lf 3892756504)) (node (node (lf 1286173) (lf 9150611991234194735176) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 138001998348358) (lf 125908377215173) (lf 125908377215173)) (lf 62129856913489) (lf 85770363125788)) (node (node (lf 1859747) (lf 126450951569498) (lf 1859747) (lf 1859747)) (node (lf 13826089154) (lf 882806691161735176) (lf 13826089154) (lf 13826089154)) (lf 3227907) (lf 112162266251316))) (node (node (node (lf 11074084997) (lf 125352782102582) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 1130534357749841932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 101166210678822) (lf 1826911) (lf 1826911)) (lf 11543085067)) (node (node (lf 11879456909) (lf 8486457142587358347328) (lf 11879456909) (lf 11879456909)) (node (lf 105565935485086) (lf 134701180911652) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870067985174806694) (lf 972885278631592004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12885426200)) (node (node (lf 4228112411) (lf 112158642487372) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 134702925938750) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056437) (lf 1035913684658733084)) (node (node (lf 8412526040113556504708) (lf 9150666049822886068324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 7969876220142187741192) (lf 5436465227) (lf 5436465227)) (lf 3326221) (lf 98964503085108))) (node (node (node (lf 1122313) (lf 1008911876090232890) (lf 1122313) (lf 1122313)) (node (lf 16174817457) (lf 137998776270870) (lf 16174817457) (lf 16174817457)) (node (lf 53332220182560) (lf 999903583229689918) (lf 53332220182560) (lf 53332220182560)) (lf 105561572507659)) (node (node (lf 14295474309) (lf 1026926275271098432) (lf 14295474309) (lf 14295474309)) (node (lf 106115221553312) (lf 1130512369261789222) (lf 106115221553312) (lf 106115221553312)) (node (lf 7382851682) (lf 1071975465952804952) (lf 7382851682) (lf 7382851682)) (lf 1080976068271767576)) (node (node (lf 1318945) (lf 9150611997831264501844) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 138001997692998) (lf 57730333745223) (lf 57730333745223)) (lf 2007253) (lf 864785694911365164)) (node (node (lf 11879620745) (lf 1103466580228128776) (lf 11879620745) (lf 11879620745)) (node (lf 1071978770998051014) (lf 909828289194442764) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3211553) (lf 12885426230))) (node (node (node (lf 81000834017453136398098442) (lf 737338) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 434226) (lf 1130522264061280282) (lf 434226) (lf 434226)) (node (lf 1035953273856082082) (lf 130854232637520) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 126452293746699)) (node (node (lf 10604437638) (lf 8855392028460266979400) (lf 10604437638) (lf 10604437638)) (node (lf 55530505150531) (lf 1103490772168654896) (lf 55530505150531) (lf 55530505150531)) (lf 62129856897103) (lf 1035951066443415576)) (node (node (lf 123708011454621) (lf 15033417824) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502109321) (lf 134705073422430) (lf 119310502109321) (lf 119310502109321)) (lf 136905708437720) (lf 864790088797044788)) (node (node (lf 3221594148) (lf 1130512367248523272) (lf 3221594148) (lf 3221594148)) (node (lf 5704925252) (lf 882806692369694746) (lf 5704925252) (lf 5704925252)) (lf 3326257) (lf 109959619084342))))) (node (node (node (node (node (lf 286725) (lf 112157300195382) (lf 286725) (lf 286725)) (node (lf 15906250925) (lf 1103500665089097736) (lf 15906250925) (lf 15906250925)) (node (lf 1777753) (lf 828753601639006240) (lf 1777753) (lf 1777753)) (lf 3342661)) (node (node (lf 918828892453707908) (lf 123151745499194) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638307680295) (lf 1103472079396962336) (lf 34638307680295) (lf 34638307680295)) (node (lf 57181383442468) (lf 882809985938522174) (lf 57181383442468) (lf 57181383442468)) (lf 1026906483658555416)) (node (node (lf 48380659310600) (lf 125357748158536) (lf 48380659310600) (lf 48380659310600)) (node (lf 97926090784102505085681668) (lf 138000521101360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438324303) (lf 125352782102552)) (node (node (lf 1008911880453079184) (lf 15301853284) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 118760746287240) (lf 828744803935240200) (lf 118760746287240) (lf 118760746287240)) (lf 2056429) (lf 864790088797077556))) (node (node (node (lf 1597603) (lf 126450683035702) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 1130500272888872972) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454554312) (lf 101166076264484) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3318163)) (node (node (lf 2214731789) (lf 1117024657037197370) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244527) (lf 1130534359092019232) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407143526567) (lf 999903577860980798) (lf 131407143526567) (lf 131407143526567)) (lf 123151745204248)) (node (node (lf 10805813403) (lf 1035937873914544200) (lf 10805813403) (lf 10805813403)) (node (lf 125908377182341) (lf 134704671424600) (lf 125908377182341) (lf 125908377182341)) (lf 16175186156) (lf 109961632350236)) (node (node (lf 11611185315) (lf 8456585306) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 999900281473581064) (lf 44535388872717) (lf 44535388872717)) (lf 3178761) (lf 123157382692916))) (node (node (node (lf 1351813) (lf 131948912394294) (lf 1351813) (lf 1351813)) (node (lf 106114751783085) (lf 1103472078725873686) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034212558) (lf 7453376409769309945894) (lf 15034212558) (lf 15034212558)) (lf 105557411676171)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (node (lf 4362584112) (lf 137999715991588) (lf 4362584112) (lf 4362584112)) (node (lf 62129454243913) (lf 8781560015069509140550) (lf 62129454243913) (lf 62129454243913)) (lf 918844280247222296)) (node (node (lf 10805829787) (lf 9150666036628746534988) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 134703328395332) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023635) (lf 94561892745260)) (node (node (lf 88859811120685952352403462) (lf 9150666050922397696102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 891787499989942280) (lf 6375989323) (lf 6375989323)) (lf 3293455) (lf 6040272950))) (node (node (node (lf 13490004101) (lf 105561572507706) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 1130534358420930582) (lf 3691421747) (lf 3691421747)) (node (lf 123709958062240) (lf 107764488208452) (lf 123709958062240) (lf 123709958062240)) (lf 112158642372619)) (node (node (lf 116560313417874) (lf 1035933475868033088) (lf 116560313417874) (lf 116560313417874)) (node (lf 13356277955) (lf 1130522264866586662) (lf 13356277955) (lf 13356277955)) (lf 16175177901) (lf 737304)) (node (node (lf 35736342700049) (lf 1117009264277127252) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120437257) (lf 1130525565817438282) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 123156845821996)) (node (node (lf 96768164659336) (lf 1130493675550572552) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553310987325458780586000) (lf 828753600967917590) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195173) (lf 105560230330422)))) (node (node (node (node (lf 548875) (lf 1008922871206674486) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 134699302060040) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426865737) (lf 972878685319921696) (lf 66526426865737) (lf 66526426865737)) (lf 3260743)) (node (node (lf 1302673) (lf 8456454202) (lf 1302673) (lf 1302673)) (node (lf 12953526453) (lf 1130500274231050272) (lf 12953526453) (lf 12953526453)) (node (lf 1099008066820260004) (lf 8781532989073698357310) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 94561624227864)) (node (node (lf 50031738740763) (lf 136352864600136) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853827) (lf 138000521297968) (lf 117111478853827) (lf 117111478853827)) (lf 131957436235982) (lf 136347898544152)) (node (node (lf 3422871587) (lf 15436071014) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 693629116385280008) (lf 58829979639883) (lf 58829979639883)) (lf 69826438225983) (lf 8486367063997741006900))) (node (node (node (lf 2483101701) (lf 1026943867054456886) (lf 2483101701) (lf 2483101701)) (node (lf 1958063) (lf 1103490769752735756) (lf 1958063) (lf 1958063)) (node (lf 136354476007624) (lf 855785095410728998) (lf 136354476007624) (lf 136354476007624)) (lf 3342697)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (node (lf 34638576148527) (lf 1130500274499485732) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 7969885260326791331908) (lf 131407143297191) (lf 131407143297191)) (lf 136347495350296)) (node (node (lf 87971467575436) (lf 9150666034429723279432) (lf 87971467575436) (lf 87971467575436)) (node (lf 8412670170696942895236) (lf 134706147819630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175169712) (lf 131951865233436)) (node (node (lf 12148121765) (lf 9150666047623862812768) (lf 12148121765) (lf 12148121765)) (node (lf 130305886871693) (lf 7305766411889671651336) (lf 130305886871693) (lf 130305886871693)) (lf 3293449) (lf 131953475846196))) (node (node (node (lf 188423) (lf 131949851967542) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 134702523662358) (lf 12953460909) (lf 12953460909)) (node (lf 123160269275294) (lf 101166881570864) (lf 123160269275294) (lf 123160269275294)) (lf 8456159243)) (node (node (lf 1728659) (lf 1035933474257322048) (lf 1728659) (lf 1728659)) (node (lf 106115691389105) (lf 134702523793446) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500738633) (lf 999910174259544138) (lf 66527500738633) (lf 66527500738633)) (lf 1035937872303685656)) (node (node (lf 10671579287) (lf 125358553464916) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1130534361507938372) (lf 44535120453701) (lf 44535120453701)) (lf 2056371) (lf 94565113970732)) (node (node (lf 11879637157) (lf 131949851967594) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 999873890375827464) (lf 7449862223) (lf 7449862223)) (lf 3277079) (lf 7114014774))) (node (node (node (lf 221195) (lf 112156226453562) (lf 221195) (lf 221195)) (node (lf 3959840803) (lf 1130500273828397082) (lf 3959840803) (lf 3959840803)) (node (lf 7181475939) (lf 108863999836230) (lf 7181475939) (lf 7181475939)) (lf 868363)) (node (node (lf 84022336846697872777953286) (lf 1080969472141819968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 137999850209318) (lf 13624729795) (lf 13624729795)) (lf 1080994217999302828) (lf 868376)) (node (node (lf 87046201075363972919820304) (lf 16643981402) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333810761) (lf 134704670638160) (lf 57730333810761) (lf 57730333810761)) (lf 16645021926) (lf 1026915280154820652)) (node (node (lf 11678351522) (lf 1130500272620437512) (lf 11678351522) (lf 11678351522)) (node (lf 101553901350691461164236816) (lf 972878684648833046) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3260711) (lf 954873077803057206)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 1103464381473275916) (lf 3288719399) (lf 3288719399)) (node (lf 53332287234073) (lf 7231979448788838760480) (lf 53332287234073) (lf 53332287234073)) (lf 3178833)) (node (node (lf 1433735) (lf 1117018059967332410) (lf 1433735) (lf 1433735)) (node (lf 136352328261812) (lf 1130507970812559392) (lf 136352328261812) (lf 136352328261812)) (node (lf 1892455) (lf 891817186803892286) (lf 1892455) (lf 1892455)) (lf 12080021528)) (node (node (lf 10604478619) (lf 8486529204579442917448) (lf 10604478619) (lf 10604478619)) (node (lf 125908377182403) (lf 138001461477438) (lf 125908377182403) (lf 125908377182403)) (lf 1080995317645164718) (lf 1026906483658768412)) (node (node (lf 15235063971) (lf 16107159664) (lf 15235063971) (lf 15235063971)) (node (lf 113263389532354) (lf 720650714149552136) (lf 113263389532354) (lf 113263389532354)) (lf 3162371) (lf 109963242962996))) (node (node (node (lf 4630814725) (lf 123153758814262) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 137998105182220) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 101166210482214) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 5436219409) (lf 9150503900445091135552) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705567) (lf 1103490771363348516) (lf 69823216705567) (lf 69823216705567)) (node (lf 1071983720075411622) (lf 972885277557784644) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 7114014744)) (node (node (lf 4228128799) (lf 13690945612) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 1130514569895690302) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 679987) (lf 1008892086894460956)) (node (node (lf 15369281669) (lf 1035953267077333092) (lf 15369281669) (lf 15369281669)) (node (lf 129756131049612) (lf 7305793433487435923464) (lf 129756131049612) (lf 129756131049612)) (lf 3244301) (lf 8486511179185817124916))) (node (node (node (lf 1237127) (lf 954868679756480570) (lf 1237127) (lf 1237127)) (node (lf 132504104607917) (lf 1130512368188047382) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690018337) (lf 891817192172601406) (lf 53332690018337) (lf 53332690018337)) (lf 131948912001031)) (node (node (lf 14295474323) (lf 8412724209487914467392) (lf 14295474323) (lf 14295474323)) (node (lf 106115624272048) (lf 1103489671985922086) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282196226605860028488) (lf 118754235842640) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 109959619084312)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 1103500669249847366) (lf 48933703852103) (lf 48933703852103)) (lf 9224480056518695862450) (lf 94565114003500)) (node (node (lf 11879637129) (lf 1130480481410842632) (lf 11879637129) (lf 11879637129)) (node (lf 14966972615) (lf 828753600296828940) (lf 14966972615) (lf 14966972615)) (lf 3244315) (lf 900825483422728246))) (node (node (node (lf 80999653353768227677749252) (lf 112158642372666) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 98968060313746) (lf 1130512368456482842) (lf 98968060313746) (lf 98968060313746)) (node (lf 15369789603) (lf 118759604551760) (lf 15369789603) (lf 15369789603)) (lf 125351439925259)) (node (node (lf 86871553228934) (lf 9150503904843137646664) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235375299) (lf 138001058758704) (lf 15235375299) (lf 15235375299)) (lf 62129856929871) (lf 136347495645208)) (node (node (lf 123708011454623) (lf 15033253984) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502125765) (lf 134706147213392) (lf 119310502125765) (lf 119310502125765)) (lf 8121139288) (lf 94566456573996)) (node (node (lf 1425570) (lf 1130507969201946632) (lf 1425570) (lf 1425570)) (node (lf 1744981) (lf 7231979443291280621590) (lf 1744981) (lf 1744981)) (lf 3244337) (lf 1026930672914726966)))) (node (node (node (node (lf 1335431) (lf 16107044918) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 1130493675819008012) (lf 7449468967) (lf 7449468967)) (node (lf 123709622493385) (lf 891800692518862880) (lf 123709622493385) (lf 123709622493385)) (lf 3342673)) (node (node (lf 1695919) (lf 126452293746746) (lf 1695919) (lf 1695919)) (node (lf 4161232922) (lf 137999447359520) (lf 4161232922) (lf 4161232922)) (node (lf 61029808365607) (lf 104460584615998) (lf 61029808365607) (lf 61029808365607)) (lf 105557411676184)) (node (node (lf 18143888236557) (lf 1026930674659786824) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 134703731900490) (lf 117111478853765) (lf 117111478853765)) (lf 62129856913457) (lf 1116978477548388380)) (node (node (lf 1351717) (lf 1080990361923141722) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 891813890416492552) (lf 1679437) (lf 1679437)) (lf 3252619) (lf 8412634130898297126964))) (node (node (node (lf 13221568645) (lf 126450951569462) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795126800) (lf 1103466581167652886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825498701915) (lf 1071957877524906022) (lf 69825498701915) (lf 69825498701915)) (lf 94565113888779)) (node (node (lf 10805715081) (lf 954868682575216704) (lf 10805715081) (lf 10805715081)) (node (lf 105565935485086) (lf 137999715794980) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129454243941) (lf 999906876395864132) (lf 62129454243941) (lf 62129454243941)) (lf 1026926274868150296)) (node (node (lf 6375596059) (lf 9150593979034708475980) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 138001460822078) (lf 127007083520195) (lf 127007083520195)) (lf 2007267) (lf 1116978477548781596)) (node (node (lf 10846928735012479320070) (lf 1080989263351119972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 8191237149027105013768) (lf 5436465223) (lf 5436465223)) (lf 3162383) (lf 9150666023434607001652))) (node (node (node (lf 9739988966106397196292) (lf 1026926274868150330) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174686353) (lf 1103500666028621846) (lf 16174686353) (lf 16174686353)) (node (lf 123710025179297) (lf 104465953521726) (lf 123710025179297) (lf 123710025179297)) (lf 13690830859)) (node (node (lf 14295670941) (lf 1026926276613275712) (lf 14295670941) (lf 14295670941)) (node (lf 1597507) (lf 1130514568285077542) (lf 1597507) (lf 1597507)) (node (lf 7382851658) (lf 1071978764487688286) (lf 7382851658) (lf 7382851658)) (lf 14227767320)) (node (node (lf 35736342749209) (lf 1026937271729553492) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166964745) (lf 1103512763877933126) (lf 48933166964745) (lf 48933166964745)) (lf 2007221) (lf 109962706092076)) (node (node (lf 12416491657) (lf 1130488177992351752) (lf 12416491657) (lf 12416491657)) (node (lf 53331750395977) (lf 101164465651724) (lf 53331750395977) (lf 53331750395977)) (lf 3244321) (lf 105559156588598))) (node (node (node (lf 112711552966797) (lf 15301640250) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622771) (lf 1130525562596212762) (lf 12416622771) (lf 12416622771)) (node (lf 1876069) (lf 118759604682840) (lf 1876069) (lf 1876069)) (lf 9060728938)) (node (node (lf 18143619768329) (lf 9150539933640156676168) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412161093) (lf 1130512369932877872) (lf 46734412161093) (lf 46734412161093)) (lf 62129856897071) (lf 1080987063388209176)) (node (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (node (lf 118760746303684) (lf 138003608305758) (lf 118760746303684) (lf 118760746303684)) (lf 136905708437688) (lf 12080037940)) (node (node (lf 3221594124) (lf 1103492968507588616) (lf 3221594124) (lf 3221594124)) (node (lf 5906276420) (lf 101165405175834) (lf 5906276420) (lf 5906276420)) (lf 3350935) (lf 954875276826345526))))))
set_option maxRecDepth 524288 in
private def p23448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc011809b02350a860c581f484df0a7c15182a104de09b413489cf10960aa470487830fcd382670487e6939f07e42c381f503e6009c0cc809f042a088c117839d14da29bc5428a7900a206fc03883c90be2189c2e38a7b0a5602dc290808d056e273a563c1a109962b1a704ce0505b135f60cf828f1af9381e0a381289c0b051c701c0cb023535460a78d509c0300b45158dff819604ac08c4dfd87960f1c1e08ddb14f11e0e14787829bf708d411389c29bf308d4160429d84da0acc14e4d8981763622225c44b13bd37de25c85189beb08dc2c389c3046a0b046f9c09d1be314bc28a4ddf87960f1c6ef4def8172362a6b0c0cb1ac137b60478d4482ab015c0aa80f69bd7144428c851b077609026f4c2c30485379e31a85ec9bcb18d42d54de387920f346efcadf1a362b726c9c04f011a364c07a4dab816e02326c1c1f91aa5270e4e18db11b06377c52c4d83938636ac6b38d851bbe360a6f0c09d0581377e11682c1013a37761ce802703ed360e56f822d03e607dc6ce81f900462a6c6b080b3026a29e4160806f02b2360c1e78b669bb7346c5aa4dd9816602bc4f14dd391c2238c27d88ea9afb09ec3de49c39aa635f40fc8dd91ba636141e480711b56359c2c3854b0a8608b40fb8d9d004635846ed8d83016629a429484b5154a147c24d899f0c12270c1c6807f1285376e09a813b14d137666e98d85079201c46d88dab045a07cc0fb8d9d03f2008c5228d61016629040998d829baf147c24d89c29bab00ec68648479096211c27d883e9ba736146b38dab1b62292402783c900e2086c11681f303ee07e40118d6114da04ec6ce8a8b0166353428f8aee9ba32b7c2518b509b9f18e42da4d4d9a9a08fa6e6cadd09322bba5aec4a309362d726e5ca6d14f2128c68d8a769b9302dc5714dc789f613cc4d34043808602026c8cd910bd937160be82dc9b8713d44d04dc18b7e18dc2d94dbf815207ec11f4d8b8072020239dc89f09ea226a304c99f113a043439d4599805a168c03181c10b4e00542cc8609067118461e483cd16a11696309808d0b4a17222d1c5e90be216642d185a70c22362a6dec5c30119167e04685bf0b8616642cf85a70c1a362e6c580629b7718d43064db982aa0b026dbc20903e536d62f886270c2136ce028805315b936c60aa8daf80ae03f26d5cd3d1b56052c54780b5160d36b6172833c9b5736146d08d67159a087c0288d3d013604c40a88a6f00de02342e1859f0bda2c3c24d8da98382369e0c581f69b4b008c0fb4da389362c3a6d0c3c9079a2c0c68d8afe9b3f148428f8b749b3b052c1604d9b9a362d626ccc05f000a03ba6c7c0b70786363a120c2410119365e2da86390be923be31a85cc91c723bc474850111c536562c385289b2717346c8c6350b85363e04685210483171c1208d8d8b4617ea6c5c009067136260968d449b0f18dc2e54d49811a35242d345d98c6217626c2cb311acf08c46acc19903ed2cc659881311a7b08b41604b3196622c4c6ac82b896632bcc6a981f9045a07dc0118d61150a01bc69e8d8301662a9c6b38b309a7b08b40fb801f1a7a0eec6a180a102b22e026c1c21700a2353c16182b89ab7356c2f441298252045a6c0c2091aa535fe31b85e89afb161c109822d1af135ee1098d79832607da6b9cd1b075a2d845a78b7905c20d3c6b98b811aef0f4c2284d758c6e18226b9c3bf00a604fc04685c30b3e183419b4d71822602342ea8d6f8c7217026b6c14b044e0b4c15e4d6b8582089c16e4d69859e0ae26b3c14b05a20af26b2c08d0b86358e2cf85cd01e135860a8811a9abf032407b4d5d81de017c2e58d5b8c6e169a6acc2cf1661355e04f845089b711bc26d4d558be202342d185c69aa708b40f94d5181a2046a6a7c23d1a9b02346a5c5f31a9318dc2df4d47816e08f42f985990b7e02341de83bf1a81351602080809a870f2c1e38d4196c2346c5b64d3f812a025c1604d3d811e34ee04882c09a73100c0744d378ad2164a69ac1b51a3134ce1eb84509a63158c2ba42bb8a96150c25a42b98576026c15c4d2f8aba0c64202457f8ab20a542bf457d8ab2108c2be4121821a0482696c5630b2934ae2ac857e832b06540144d298ad61652693c169059134960b282c89a4715642be426182fa11a2126c261049a028223ec023004a11f2690c54b0a7e162a0f7c22d03dd347e11581f09a3b13a419183b299ff0efc2918cfe872b0bbc1ca4d1b87a20bbc1ce4d198abe0a3c1424bc59a322f341ac8bc49a3334445e8835d1785345e0038001042e070411f8d158bd218dc2f94449811e024c2244d13812602740c14d1186de0d5c5e34d0f80b60d0a686c055017e01aa685c009000a00041df8357066e03c43078d098c62173a0cbc099005106560ca81970aad341e02d83d10685341614180e29a070f6c0504d01829a112267fc00900020d6419b8cf307d1160e2b6858299fb0ef41f54cfb817e01541be806a8313032407241858312023c0c24585884a161267cc5590b0933de061826299eb0f9c679c60919e318dc30b439587a20e52225ca01086a2832223c44b013a111a0ddc1bb035a00a2677c38d087133b611781f299d706640f74ce989da162a673c97908162552672c5670aed338e1f983f5005113e62bb853504f513de27b84f9011933860cc822b039924fe1f083e5127d) (q (ReplayFast.packedGroup 6 0x2b7c0388d59058a2b34328884b0c62288c2dc80769ab303fc6a1878902d6178431885b91bfe01dc51142ab8112054c155822b15d50aae0798089028e0544098809d01360134115878915aa2a2c07f8ddf1a861e0c0fb81f90046009c08c839d023a2b7c03882ab0c7216d403b8a2310962b3416282191a9d0aae2e085dd011a0aac0b54d43805a37fc51146b7858a090a323c5870a5d03ce0448d5104562922077c45907d902260a3815302a23544098809b009a02240778a4514a62984056821d139e03cc6ac808d0b8618d42f681c481e735440a880ef14a608740a38a45015a022402682db149a0b143238d6e81df051c02e80ef01e602b46ec8a8e81e702240a3815302620134079821d002203fc5508dff143a01b40e285f10c4e1ada0e2c09b0ee900460268cdf0c4e17c40df8011000e3572077c089028e054c098809b009a03cc10e81c501de2a8407f8cdf0c4e17c43ba4cdf809a16bc2e88d98838b051c05680a51bfe2872077c0f3043a0224098809d0136013407786310b8a17bc0df81c5001a125c04685190c9f0f3c6a140ef81e6087404481090252051c098809d01360134077865119be193c3c182530a2a213c55384f309ee35866c881c499bf02240a38153087e119440c40ef8bc2173c0798089028e027404d882d1532163c3ef80ef04ba145455340f3811205440a38131009a380454b80ad01fe017c2d386370b9603ca54cc82d05521f1a32eca9b1a362a62328c5cf0262013407f80f281df04c402680ff01de05ac0628cde811302240a381511aa201345228a53015a08746b082db11d60b146b78651056619726b7cd51028e29140a88a53058a054c53089cf0262385c6a74d619aa2054c53089cf02a2294c10e8147148a02b4098809d013601346ac808d0b7e18dc2d98dff143200b40658119023a01e41cf839914b20e8c52e4d5980da33c64258a18939f0f1c1e58a591a36295a044c14702a2026c026828b1c022a5c05680ff00be169c2d486370c7216fc2da89cf0112085c57c8783109607dc0fc8a2b004601dc66fc11d02312b1e1e3808c939f05440a38a97015a054c59d8131009a37fc515806d1c1a0232475caf905162932474c227139d238600b808d1ade166a44dcd79155d2256064888a912308a428c42038326080a445c05702ae03e2302c6350c09218e2ff8612909708140f948339b8202323f3c08d0fce0f9a414c08d07da1f9e67885be8f7b08a42934789815a02945458e071445080e10181f48edf210415989c88eb737942db4757818e03ba3a7c22303ed1ade2e3808d07820f1c1e58ddb15351a0602680ad026a05ac07788ef0bbd195630f85a18bfe16f2021c0bd041a010a115c199045607da158c6270b4109be31885c484d309a413e412984de1adc3ad82b11aa204a457c8a53009e381454b80b3026a380c04d809d02a62cec0fb8d59004e2b541ce8217166e01c41e38d4d0a36145432a467f8b0e37c232acb430a422ce2094c54b0a86161c324874f0ee60b5c16d8295051e051c08d81170252008c0be821303ee07440d8809f045e12d422685290caa19fc3de82691af919fe32a82b3105221244198839107e211c21f84c119bd1956452888b1146224444a889b087e13045bf42b18eb629cc158864985861dbc70c88a485631adc3ad8a730caa29bc10c826f045608bc5368a8500a219fc324868110960ac43ab464984320acc15b86490eaf363c53d467f950a29bc2c38a7b0a56148445046558eb629cc35b8d5914da1e2432a867f05b51d3e3a787568cab1e2416186548cff05240a68177148229fc145884b105210fc41946558d6e29bc3ad8a73043209bc32a87770bd218dc2f9823d016e29ea32ac6550eb629cc159828b0cfe1f9a32ac75b14e619543e7828b0fcf29046d280f68f131d6c53987891c3622923c4c75b0ede29ca3bbc0510eeb369c0df47738ede218a3adc6b71ac237d453746b784de1adc6b0826f0d6e0ae41678a708d6f1adc3ad876f049e1d3e3bb82b30e9d1dbe3b782a5056623aa3b7c84b05521f9a3adcac7046e2cfc163854b0a7a076c2c3848f0ede07542a1875b11ba094c12288e9097e1e24470476f849e0a5412e87730ede132c3ba4ac78d6e2b1c12787771b061d3a563c6b7158e1f9c4758d8385662c5a563c6b7162e0aa4152884a8d6f22943ab8253049e091443186b71c2a2284452853d0a96150c2c381d503b6123c3e78895055a2cfc25f889b0f1312d425c83d90a291ade15e81510d6d09be3c48d610f12360c13786b794e235b45348dfb03c236e470786b68f13360c13788a50a7a153c2a58587158e29cc53881db14d6123c44a81a10f12346470d4ac7914a2b1c3e78e1d1c12218a70ec655111622942c382d90492097412d81471142045c09480a102fa224421f8b2b07a60edc59283e310e52b1e11b88a50a7a152c2c381db091e1f3c44a8e1d10c60a54147825d11461e2456388a09c3b0ab41634d839c2e360a70dc8631c330ab43e74e1783f21e0a70ac7cf1c130ab458b4d8394de09bc6c18a73114a07e470880910136027c7048a6b03f6286c0fa822f00362a14040858f14fe11346ca88a10476218c709c17d05b538260fc8e089c2307e40f94e0f948203fc4ef4e0d878e0f2c1e08ddb166d382e59b83c9168538260c981f4939f0544160478383ea) (ReplayFast.packedGroup 6 0xa2c07980c70516087404d804d0eea04c407a415b87920f3432e40f3843a022404d81110eee17c431385c70b5e0224098804d14f62a0c05883c106e60234001806281db02240b88a7300222a5c0218d7901da026c27e815b01e601340e18b170b9e0f3c5a1816b11d602bc2e5416b813a026c0b545dd84a607ca1e7c08914e601bc6bc80ed0262026c026821f079e17444758343038217c431385c7011a02944258a2a8ba3087c02680af011a16fc2e186370c6a17cc2f682430382146c27984971ba5173e0448a7300de35e4098809b009a0b5447580af042e172c5a183cf0b9b38446a745cb842e027404d85190a2a125c28d81c11a2a090a0b8c09b002203cc021809d1b3a0ae40b88217043e2a3c5538d5304ae14520b8c09d0136013454982cf151e02bc0b88aa70a32145424b851b048617dc31a85ed1b5105c627889c281e70044044809b01e613f40b88a731b3a29a227ec14d02b22a5a0b8c09b01da0044079815b0586010c04e82b9038613f410b821f02e223aa27ecd79018e01bc098809d013602540268b3901620f0404685bf0b82170c31b86390c6a169c2cd85d50c2a17b40e084970a322d0c2518b351a362cdc21a8113023a13f416f80090b570d141a6806289fb023c0268017072200ac016839f010628aa1a1c49b167d070e6bc80c7026201340e180f5037d070e04e809b042e087c57c8171968605ae0f982530a2903d62f886270ba203d20adcb3b1b3a2a82079c0f30085044653f814d14d103ce14587c50552208a021c0110112027404d8a6d151636740a68ad515d6010c03284351bba2b7a032ca99054a0ab4447404380222a2c0a68aeb1bbe026c6ce8ad5011229b40378131013a01340218af30a2a146c0fb81f3004e07e41ce8adf086a017c12b8acd015e0864120405f8fbe2354159885a80870044545814d15d6026c6ce8ad50b1e08846ef808914da01bc098809d009a07dc0f9802703f20e7456f843511aa2b4416a8acd015e353a008c0650022010c02f8d6915a1017e008809d0136161c6f889c2808703fc056804d0086177c31a85ab0b9a017c07f8131009a0014078404381e6056407f80ad026201340b8816b023a010c2e585cf0c6e18c42d385f30b8a17bc02f802b0006001c016811116161164583411182620274047809b042e08f4121808d038207e428d84fd0102145451e4043826202b407f816b023a010c15c815d01e60b74044804d022229ac07880c5008e3412021c0f301fe02b4044809b009a010c2d385ab0c6e18d42e585f7022229bc10b8e110479044609880c701e103ce07f80ad011204c40268d6914e2031c1018ab30086169c31b85cb01e1010e02687888023019407f80ad011204c402680f30222350c0088a7315f2031c3ab86810b96047408f86371ade28ac2d38061008600bc55a4011826203cc08880ff015a0874008411181e6022403280ff015a026c5368ad5018e070c3408343144503ce0ae80ed0112056c03280ff015a026c0798ad50386288c0888343823a37b40fc804d109608245668aab043200bc11e805f055f37942fb41118386288c0448a6d00ca03fc0568131013605ac08885e1055e18c42fc81f3109607e411e8acc83870224536806f00ca03fc05681310136047c0b585e10c6216e40f981f9005a01da088c0c700de177408840f3811203fc0568131009a0a2c53980c701e604746b1816a81e702241458a7300de35e405680ed0262023c0268d6f16720d0c015802d005e00c45158ab516660204041804303f20eb44758b37042e0ef46a7406581fe02b407680890262023c02682c301e60ae40e1828b14e601bc6ac8d6f1af22ce41a1802b005a00bc0188a2b156a2ccc0418043075a23ac59b8217077a35240324343811229cc063806f02ba03b40ad80ff015a027404a804d00c2169c31b8597002e0b7c1ce8447166e11a417182e516662cd41bb83429af3026c6d34d6f9ade2ce26acc08905720a2c53980c701fe02b4098804d023a35640b68d639ac6177a6b7c34d013a02541ad8367166a2ccc6aec2e7068535660ae8089057203b42eb815a99bf02b4513c04d00c917762ea86390bba05b42ebc453088d070e16180f3057203fc56a82a5055a1aea079c0ff015a0224098804d01e6070c53687570b9618dc2d385d715561e26017805e8baf02b4047804d00be00ac0168a2304120202153c02d0bad070e04481311a860a9c53781c3040629aa0e1c0ff015a0224098809d013601340c6801119be087c3138a850be2070a153c1311a860a9c07f80ad009a1d5c2e586370b4e1e24513802d00bd350e07f80ad042e00423c4c04d01fe04c43ab85cf0c6217bc2e586370b4e02b404e809b0022017c10f8007005e0aac0e1c1c30ca3125c28c45d7823e01da155c203159503ce079815d011204bc153c04d01fe04c415387570b9618dc2d380ff015a04c404d804d0022017c10b802f1096226a153c0ff015a0224098809b0022085c4258a6e81e70574044812f023a03fc0568131013a0134536806f018e1d5c2e585cf0b9a18dc31886350b4e17142eb8111022603cc56f8d1b07320eb456e8ae315b20d6c018806081e701bc098843515d6056456a8649054e0e3c04640898262027404d8151028e022407982ab04561e2456a8a8b1a861e0c0fb81f90046009c08c839d023a))) (q (ReplayFast.packedGroup 6 0x3ca24fc5870a4214ac454807d8a022282010c02100fa2e0424f8d1b16b20f34037822b15d6087c251873909422cec09e859e8e7301f439c459f8e82346c2cf8b588e83346c5ac835b16e1127e03e849f0e7302c45b846098446212a24fc07d16ce127c59d802100fa270c008822715260af2250c0111a79127e115807d15d600845c083c900de04f40268221011a10dc3048b0b0087010c28f8b7e8087088404685c30c6a17b46a681f903ea062c07981bf0942127c02146098b8218e42cd85bf0c6e16cc03e806f009a088c42581f303ee28e40fc818b005a0e2e3a180770716042e0858016886702b405780b116722c1c6b68a9e87d72cd415e82cf163901f6115802100fa2294219864f027e01bc1f5809f042a08b4111839d0d022b5457c82e9094602bc4148b3287d7008403e88a50866004454c83eb0386086c10f82bd159a0b3c56843eb83ee009c1cd839f03e607e42a18d1b0a9612f4327813f00de01342c3808d0b7e18dc2d986170e8633cc1d6884b00fe14ac3a0843f0e7218241f58ae309462d5239cc4f509f61cec0868738914b36145a1407d845610cc03e809f073a009c10a822303ea229405780b1160d229601085430866346c2a584bd073a0ba41cc864f027e01bc026808d0b7e18dc2d385cf0b1e1d062c383b90a5601fc3a0810d114a227c27988a88b9f01345b085cf169d01f654c822b00f92a6605780a501622c1c4258a3680fb008415181c30a8610cc68d854b097a193c09f806f009a161c04685bf0c6e16cc54c858f03e607dc0fc802707360e7c03e810d114a227c27988a90a56212c6798743805a01ea03ec39f03f2013404685bf0c6e16cc2a1854b097a161c03e8cf3109601fc29587418e861d04279873c99e728dc5118a3106b62d2e251859e953301bc00881f303ee07e4013819307362b2c1cf8d73005e01ec51e461196da152c2a18b4a8867008421a8433153218425a5c4bd1ba2227a54cc64f00de04fc5b280b1009a085404685c70c4e18cc5b68587045a08ac1118b3715be14ac581858f0a4222a42848299149b128424f85388c2310d45b280b100422db4327813f00de184407ac04d045607dc56f801f004e062c0c9821f1576023401785bf01e618dc24b80f51ba1184621a8b6501620264010843516da193c09f806f0022013411581f715be008c0c5821f011a170c31a85ed037e03dc160875505162cda010c021149a346c1ea8399073a2d641cf82df05d22d2c018835516e201bc02680b1077e2a6410a8235167604f43084a99877e02c428a85190a36125c1f48cf319e129361178a4d15312ace1de804d05ca2aca678c04d15670d6c19c4a998a2a00442c381f303ee007c05082590a5d29360108b6716e229345328b3a95270b3c5954a6580220b02526c02107b22d641ad83bd016201bc09e888f809a08ac0fb8aeb032608742f78ac290b7185c1f4482986aa167a010c22f0022161c42d802110b61454414843500222cdc15e86471a7e093242dc829086a00441ea888e80430e641ce802101420ba442d83b8939f01341ad833a905310d409f806f0eee2d941e0822b03ee1d5c0c58828911f0b0459b485b817a19fa04bc01f012e07da414c04d16a22d9456f83d901620f0410e85190fbf125c0794789845e02823abc04d16ca08ac11780b10ead1dde1ea839d0eeb009c3aec22f03ed1d5e0fb835b15be064c10e8abb0bdf023401785ee8eab298421a8a588e932e0421a8d408b3b18d42ce4681966a2cec68d8435166d11162c784448cbb100c2144611811a17be2df86370b4e018a2e8c04d01fe03c2008c22b0021173e018835500c5172e22c88288b77379430d45ab86c2167e026859e851b169419d4289851a0a2429c45039a362d9a27ec61116c20f145b644f78b7e02321e7c7550eba0acc3a442a79b4e03ca143c3c716c9071604682c51a96090a0e1c1c3043e088456a41c395e608745a141719b362d9a07ac5a70b550046008809b012a07dc01180fa81db163c21a84448113027404d8ddc80870a1c29c4011808600440448131013601345208a4914c201bc6bc89cf03ee009c0768a67043e03d407980af014a33c452640f5813a025424b84a30696295a076c011011229040218a61013a026c52481f3139e35e40378131009a146428a849701da03cc10b8253149903ce6aa81c081db02c452e40438022055c5248d7901122904037815914a608740a68a45015a150c098809d013601342a580430c9201940768a670a32125c0e084b914ba17c468d862714b2171c1de808c81db35e40448a4100de08740568131009a03b42f886270b8e02341c783c3079a376c52c40ed843a070424d8a64808700440ab8a491af20224520806f02b2294c10e814d148a02b4098809d0136013402181c1092e03cc28c8a4d14ce128c52b8d1b14b20f2404685bf0c6e16cc07640f39af20224520806f148a02b45298131009a08dc16d87730b96299c28185d080870134008815702b2294c0448a411492053452280ad008601bc10e8131013a026c2f885e90c4e18dc2e385f301e623ac16d82430ee6146c27b851514cd03ce00885f10c4e16ec076c08902ae2904037814d148a02b404d81f3109607e41538a18808701bc10e8131013a026c0e285f10c4e171c04681f7004e0e7452c83bd14b90046008804301da) (q (ReplayFast.packedGroup 6 0xa36026835b07d503b609e809900de01341eb83db07a6070c04685bf0c6e185c0768add15be1d5c52640ed80de04f4026808d0b8218e430a85bf0c6e16cc1e983d7013e0084076835b143a2d42076c06f027a013404685c10c7218542df86370b4e0f6c1eb83d3004203b45a8889d01eb34141c840ed80de04f4026808d16962c7204cc02100de013414680990fbe03b459d8ad5166a04fc02d8d1b166e244c0e1808d0b7e170431b86390b4e185424f82df002a34141a680f492270044114825984b214523efc3c1077a05c2076c13d01320a34010806f0022013451181c3011a171431886250cea016c0768aeb15e6163c22184591516088c06180a081db346c037813d009a023407687df0b8a18c431285c10c72185409e802100de244c58e47df869a016c037813d009a0b7c00a80f58fbe0d12076ca651a36016c2e286310c4a170431c8615027a00840378011163a03b42c78443044603d412c839107c626a233ac54b0a862d645b084bd0b1e26844d3867509e626a4515c22304b1288e0088ae70452223e28a805b04b11776026808d0b7e18dc2d38063000e03ca12cc1f304b2028204cc28d004201bc026809f0776026459d8b35027e346c1ec8b37038602342df85c10c6e18e42d98615093e002430481f3145607e41d1807a81330eec146802100de013409e8a23038602342e085c50c7218c430a86250bba346c4478b1d0132244e2c380ed0b1e110c1ef893d0c120eda076cb67072218241d18a3881330a34026802114460eec037813d038602342ee85c50c62189468d80ed111e0d342e186350bda026416f8015068e125c0e040ed827a0eec5758adf01da2bca447c0210b0e2c74447858f134e244c1a089a109e6149c4d4488f827a0eec04f806f111d29962df86370b4e34122eec09f0042152c2a18b5916c212f42c789a7134213cc2ee89a8944704f41dd809f00de0f541ec8b5115ba087404685bf0b8218dc31c85b30c2a287644e8391001218240f98a3103f201ea44ec3a30c1228c2146c06f009a0cd41df835b051a2b9c0e18a1d167604fc44e4a1d866a0a3457381c306b60efc037804d027a227604685c30c6a18341f547578746184e3048a2287d70cd419b833b05be0b941ce8dd116d90a361ad83bf00de01341f58b3b15aa04fc30988a50386128c1464613877e008403783d5166e0b942d08ab3093a2cfa2d0c60b0c72185424fc391074610ce3048a2a87d70efc19a806f009a04f41f581c307ba02342e186350c1a170431c85d50b7e18dc30b85a7027a024c1ad83bf004201bc008804d066e0cec16f800900260e6c0308113073e04741f38b1d08a6058c251818315150fae1ea813d013e0d6c1df806f009a0fac046821d0eae0b9430481f3066e288c0fc8613074616843a143eb809a170c31a860d066e0a8e09e806f05ca1d5a010c2a30866008215ec23514c9042e11a8df0804300840088451054600841eb83db02162cd44e18011013e0a8c01083d707d6042e151802107b6042c59c89c30022027c151810b16720af41678b24821708ac01083db0b0e042c29582a3114a0f5c1dd854b0a8612f4153810f0e76128c24f8acc8e771cec44e42a78b6a0a9a439c5211a9916d610d821f1599042e11582a300420f6c45283d307ae027c008854b0a8612f42da887310e218241518a2b021635b40998a1c90e3161c03983a3076e21c2439cdd1166e07cc39d82bd04ae2272438c87310ee140443845b580420eec037810f021a354c2da860902170a8c01083db114a0f4c1dd810b1445354e151802107b622941e983bb15be042e10f810a8b6b00b41d180790b6a18e430c8a4c9a970f5c5aa42a38546352605280b1015e28dc5834d4380b208940504a378c1228da69fc60914792b9e2a5854315cd34f61b08b749a730d9c1f34d158a96150c11485191a6612e239cc13d00de1ce2682c04d0012018a679c58d0a712d0e1198df095cf08a46fb4ad987b62de2526c35b0bae0f9a151c021054600446bb42a3804200444148b4304560a8a50fc01108a10a8e15180210022287c5268d3316a12936010813d00de2ae421b8a4c957300446998adc949b0884026808d0022355c00881f303ee07e40c581931a66170c31a85ed0b7e18dc2f28221009a2ae401781a3038206fc1338a4c943f088409e82a780de01340468011054e355c2df86370bca169c02681f303ee07e400d80230316064c555802f0346018c13c835f06aa2b9c69c8ad8854f013400884a308a2027c153438b831603ca085c06f009a023401080110446080c30481f303ee07e40c5810b1a662d442e086390b3616fc31b85b300de013455c8a31005e0e2a085c06f009a02342e086390b3616fc31b85b3143e00bc55d8adf14460b940854abb809a167a50fc5c10c72166c2df86370b6601bc0268abb143e0b94016810b821601da151c021105200441518b439a6613f2151c22b0546070c09e806f0022013404685bf0c6e169c5998d3316c12cce599835b16f12cce008804d00c600b40178451147a2b2c04f8db6963b170c31a85ed04562bcc15181c3002201341558223031a07dc0df801f00460a2c07b8a6695332a645a883bd16a92a661e283bf16c92a4e10c821d159922a62c3822f1be1212e0268add045e36a2414c0110e830f6c2284739818e0a2c6c9459f8946) (ReplayFast.packedGroup 6 0x8453d4221804208840088632844308ac0108221093e050407681c30569127e04f80111a66175215ac0111c0602c41dd809f0042013453b8d1b14f2080c30481f300e229ac50d81f9011a00bc1d18dc100f50886076822104bf0044701422184560084542822106b602c41dd8a6d0946008402686090b32286a126c021150a29b425183350a86152c25e822101620eec026814114fe163c33e808d0b8618d430689ce81db00840088651056a03b4114825f0a2903b611482b50a2a03b40088ae700b6093402f425f8022097c6a142b581da3524010801107760f541ed81410c2a127c53d8b651aa2046c0388a5d018a25c443e82b50a1118561ec86148a130acc6c9449f84560f5411485090452004424f802107b605041dd8d4914da0874032849d150503b6010801101da19467018a728c67380c53d4615804200442d2ce0314ed03b611580ec857b35d42d340ed84520044076888f15cd03b615e822900420f541ed83d90b4a17542848141043a03b215ec0a5016228da076c071077608a4026808d0b8618d430682bd01da36b22eac0210022127c53b45a58042004424f8a6c8a1300840088a79093f369408d42bd804204a41c68098828305040a28a611aa229fa04cc07106b60134032808d092e16fc28886370a36216a032c04d00e2169455940219a92008202fc06500bd008604c802081eb0b1402f4021804203d45bc83cd07922d5468d8b64854f3684589409980420264150c3bb1151008604c802113860af4010428d8a3e26a2010c22b01ea2ce4153849f013200842c382a115e62ae41468aea854303d4284806f009a127c0e182a1013200842c3852b16f2175424b8dc707b9175604685bf0c6e17cc079818b00ca07d40fc823c854f03d424f809900420a9a2e0c1f503f23532153c5430a960cd425e858715c614ac5bc84a3054e267a284c13d1671127e15080f515c62ce410e822f03e604f432842a181ea0264583428d8b1e14a44d3854b0a8626a4279810b896a268207ac0f5077e0f0c1de87df1052350207ac099051a270c11586750022127c14681c301ea02642c3852b004201bc026810b114a2b5429085cf092e353407981f90541042e14681c300de013404685bf0c6e17cc07a80990b0e14ac010810b0a4226a444682a90485042e14681c300de013404685bf0c6e169c010810b0132161c29580f50a12016c33a8d410b82018c1a683671aba2d3a2e0c06f009a02342e086390c2a1754010802b001200140168391022618cc51e839f023a07e40434675845603d404c8587051a14ac08580210a120f5c222828d01ea070c04f806f009a19d445285211c22353233ac09f03e619460fc863380de013401080651a9d1796290858f135114262a5854316c212f42e740f58132161c146852b0216008457c8aff1626346c5818651143e2c2c2c785e5027a01bc0268221011a171c31386330b8a18c431285c10c7218542df86370b4e00842c784430a120f941f180f48ca302641158acd044204f4010806f009a027c1eb81f71616062c2c780f30bcb269c27989a8851b00446fc822b0132161c297810b051a17942f7c22f0a291796010806f009a027c1ed83d9088a2b7459a821d011a16fc2e186370c6a17cc2f6884b092e144428d806504850a3604c8aff07b222a2085c0990042152c2a18587066a042c295828d1ace2cc425e85cf07ba2b3425182a79b862672146c22b0132161c085852b054e0cd4010806f009a152c2a181c3097a0a34046813d114a173c57c428d8b8618d4306828c8b9f14841ee42a38b1e128c4d0410b854e02642c3810b01320a9c2da8011093e0a8a2dac58716850a8e04c85b505462a4c10b8ad485470a9c037804d011a1ddc1178651054516d604c8af90eee08bc2f242a784560cd404c80210a96150c2c385ef0a5612f4153813d114a0f74290867515f10f764d489a30a02267a153c0990bde0a9c0e185b516610a9e2c38099013e17bc0f981f70326084c013833500de013404685bf0c6e169c30b87570b9e0f741538b328b9f0d6c19a839b073e0eb41f485210b9d1d5e566889b1626063455d45ef813e00441ed85ef058211122f7c09f00220b042f746758022027c16045ef87aa027c1ad809900de01340fb81930bca2b5457c8ab5042e17ba2f2c09900de01342c38a93011a0a8c2d0c4970a0714bc28840998456026224fc45108890c361868380888b04f409f8b3a8547170c31a860d156633c41518b36850f358404640998132004413cc2270581026604c8b39013200840088279077611441dd82870c9e2e041e683c90a0619d2143c3bb15ce346c1438b7084f309e404c8a1f0042152c2a1809f07ae0f6c56c8d4b15c612f4251899d1112268415484f5119e267c12bc25703e509e609e806f009a026413c8a23038602342e286310c4a2de45b8813d0042111213cc13d013201bc026809f093e070c04685bf0c6e16cc2f28a37040607dc0f9802d157e006c011818b03f2068c03b8279023a038a24fc13d013201bc02683d507b22d945718b5505ca087404685c30c6a18340768d3d067103b624e8b748133026407683bb143d03b60768ad501320044228802100de0f5c1ed83d3166a229459b84a305ca168455943eb8c721852076c099002203b41dd83bf07860ef468a8d4081db026400880ed08a1)))) (q (q (ReplayFast.packedGroup 6 0x161c11781f303ee064c109818b003e07e4549813d00de0034150809507b6028405c822113dd025616d8a93027a01bc0b88221017202841ec84651b6603dc5718a8b012a2baa07bc06f027a2a4c07b85c30c6a17b42c385a10381088600689eb13c6376402882c51a9d05c65478b0b086a119458384591196221c154899a82d702dc1e0808c82230ef46d540f781ee2c1c54f8b7101662b1a07bc3bd011a02dc05a8a8e81db01546af4095858a10d422c88ca8023004404d8131012a29cc53c8a6d00e2014410e80ed150a080c30481f3079229ac50d81f9006603dc28480a7022229a42c7814914820a2c41140f7874629ea076ca6d043a014453c80710262027404d851914f6125c1de860903ee286c0c580ec812b02540b840ed815603ca04ac095001a28040f08b20812b004404d81f7004e008c00d81f303f203b40a686090406150c0b580f700de04c404e80950a7a152c2a684a1096a0d141bd8379080a04bc07240ed81da05ac07b8609066a152c2a184b5093d03b60088157029205ac11081e105b203b2110c465001a28542258a0d140a278c2c78459133505ae0b5801083871f3c3e3838d0f8503de07b8171801a0ad207bc54300220274573854b097a026c0b88adf16da374407b809d15ce2db46e885430a9612f40a4815716ce163c30889a1021a1cf4304812e82e3004404e8ae70386150c2a584bd09fa36cc0378131013605c4110814d04ae080c30481f303ee04bc0fc818b04b20aac56e8a491516184c55582e5018e047c01980a7002e167403b42ab8516295c5228a190946029c079425984b237345ae82598f9a209c086871884af150c2a584bd15e6299c5b0828b170a12743e68827021a18240978718844305c4008809d15ce026c2e081f282e3004404e8ae70292055c12c81e105b2026402f40f794b20a2c3e6883f108a0aa427a87e504ae2102008c011001a0882008c0110b0e05c445280f7066a34cc15d86811672149c59f851d07b903de0b8843304062ad40198ad500a2004470588a5166e01bc11181f703162cd417284a301ee294c06380170b3618e43058dac82e30044304858705560cd469980f70576149c24f8b6b15be2db45b281710a3a126c2c789c8893f161c29383b70b4616642d2849f05160f74571851d15dd16962d288470a0213cc427459995e60a2c5bc8d3f0e920e8c40144a1801a28541e489eb00a21662155c0110386182427e80f705562b7c52c8b65146602ac39c42ab8b0e18241db8203044607cc0fc81f700de04f425085430a9612f46d9818b055617542ee81e115a117762c383b70516297450c8a57074621c425182b31289175630485a50bba184c2ea8ae28b4b169441345dd89462d5451885d58746201c280880a8b4b20fc1c68804855701bc5338b791a7e0aac5b080c70b4917062ea849f0b8117562a1854b097a17545798add15d62bbc21a8499104d175640b8435086e2e045ae883f0f9a211426c85ab853233ca250c4fd1b6600342cc8a0085471c7438882a90e2503de11180f703ed09662a1854b097a00344f58a1513fa112c1518a0c8023088c0fb86090b0e0edc0088a7314f229b453d8a1b01ee0e8c520828b1001004612c83d907b6161c30483b700222cdc59c843316760e8c21a893684b3088c0fb801f04b1004603784a1044607dc3048a9901ee004456f8a5916ca28cc10e828b018e02ac6c94011802236cc0378609044607dc0c581f303f2080c2d180c70b5610d42e0c24f00bd16ae5b88b59158628e42d2c2e500660e8c055807b002e16762ce85b68b47161c1db875514ba28641d1886f127a0acc40140f78046007c07b4599801a27ac50289e713ae087401983a301561426419807a8943142453984a10281142622284a19a66004224fc4350eaa0a2c57542b593ee078458b425f84920282128c4b90a21093600689e3016a2812110c9df03c229c2076c00d00be112c0f08b21013310d45954021886a017a008c3db15cd0036250802100221944115800c80cb14841f4400d80ca0084008800d1aee0502006c0651a36008400885a501da019412f8a930eee0e24010804d150a29bc5368dcb079a02bc04c839d05d229d41aa85dd0b4600340e0409980420f4c1268a7a80cb08ac07680650132070c12f802100222a145378a7914ee29b403883c9044234cc0a04221815e0084094804d011a16fc2e186370c6a17cc2f6822114820a2c14381bf09e6062c2e04221815e0084110802303ea07e411f852114f50886008805b01f1026611580ed00ca070c12f83350a86152c25e84fd0042161c5428a6f14f229b425180990a5629ec39d8521056e272204cc4a300e2008453780af0b562a0a032c0ed115203b40088e0300420f6c0a08d4907b20eec049809f002201345378a7914f629fc53b821900e20264032835b011a0e7c1d083a3092e16fc53a8a1b0a2218dc02280850a36185c0fc83ed01de37ac2298a690586061a076c0210022194411580ed044200447018021002229dc02d822303e6094405040ed84420044228854301da152c19a84bd038608840108011009a050415a8389073a009416f82e9023629d45428a7f1b960d541e6858f067219f430686350b86352404642b58022127c70182b4893f03b401081410386004470180b1066a13f40108a8514da29e42518064856b) (q (ReplayFast.packedGroup 6 0x8653f8dfd14e605045368051152629bc00689df0b0e29ec05b816b0b7e18dc30b802114e2077c535852f1506063429180f3012a125c04d8510804329cc0a08a6f00a229fc0b585bf0c6e17cc05b82c30042090a021c01f14da014453c8071002229cc5498a6f02520b6c5348137058a02cc021807d150a0f2404685bf0c6e17cc6a786b703f213cc1c581f480fb29cc536812900fa0e3c07a407d80e201f4059813700a20712021c011003e29cc16d8a6d152629bc53480b314f201c409b805114fe37f404685bf0c6e185c1628a7f14d202cc53c812914f6119422c88cb071a33f4010c5231505007e008858700de007c59b8ad515f2008402188a51c1603b40a68b390a5602dc0878111162d043e4528ad50a96150c69984bd166a173c251810f0e75044600689f703be2ad40c6821700a20d0c07940ed81da010e02180f7829a1d02021cad500de111459d83c7162e2be400689f703be2ad40c6821700a2161c59c80b701e6125c11785028043007c0088b37152e008470588a515f202cc0998ad5042e0144037854b0a86161c29484b5167e010c28f849b1bae10dc4e480f3050e13640c7856b0a7103b659d84350087229457c854b0a86161c29484b5167e147c1ee4021962e2be454b80b315aa085c028800d13ee00841ed81df156a0634021851b08a2026c28c8497038217a431b85f31c2208fa021c3db008501f61ed851b0087145404d845080432a5c099806f15f202cc028821716760f1c04685c50c62189421a8b3908b2110200fc06f0022003409e8a93003e010c010814d00fa280456f8b0316da2d9402883c3016e148404685bf0c6e17cc30b80ed012b02fc02a81870076114c04a40ed9bd22c0a03ec011003e010c010814d00fa03dc07683c90b0e14ac549813d00de00340ad818b13d637245718055017e14840c3803b08a601ac1a683ed0c3e17fc2e481110cae0aa4341418b8022007c02180210b0e14ac03e814d01ee03b40ad854b0a8612d46cf8d3316ba062a0adc54b0a8612d46cf88e281db03b457b415783860aa440540f7952604f40378b1315e62de402883bd016e02342df86370c2e02dc0068a15017e01540c38b850076114c291809580d60d341f6407d8b0e14ac0a68a93027a01bc2a5854305860b5c04a80ed096a367c03e8dc915c6090c2fd86270b8e09bc088407d829a01f44e48d3316b901f607b82b300fa1cea07bc8410a02211a076c5870a56003429e854b0a8627bc5668b0703be2abc25a848f161e126c28e873b139226cc1ee82990b1a120421b8538812b0b0c0a6800d142a2c4c5798b79017e077c1de80b701ee0a3451e81f91b1605f4128844c8043007c008802116da2d9c2c78b6d16062b7c2a585430b0e056a010c0ed003e0044010809502ae2bac2a585430b0e14a425a8b7f0a3e126c471818b8e760aa44e441578a96150c2c38156804300845c040ed803e00442a585430b0e03b456f8b0316da2d9c2c7815b8a5212d45b5851f09362722076c01105ae010c00f854b0a86161c076815b15d6055e29484b502ad056e07680950a96150c2c38529096a055c5bf851f09361dbc39d4157886a163c1ee89a7021713cc4d040ed801a14f42a585430b0e28545798b8103be10d429484b5091e2e14085828b14ce0524076410b904e20ac25f882481db00340768a1481ef2b2c05481fb051902565898b0b086a163c5898acd0a96150c6d1810a8087007c0088a93027a01bc16d80950136010c56f8b0316da2a6c02882c50166056c5b3815714b21dcc14587eb0a0e13d470882408087025404d801105b6007c2c38043087a055c02f81f302e2095c5458aa7148a0a2c07b8649071a062c3ea852909ea1f4212bc1f900be10dc549813d00de095c16280b30ee60e3c14684d904b2292414480f6851b2bcc12cc0511a9d095e02f8437159a2c4c47580f70c9233bc0c587d509ea191c3e8418b80be043415482a300fe202a07bc05f086e095c3b9404380220b6c00f8043159a2a3c1538b131616014407b409580220b6c00f8a93027a01bc04a8adf16062a6c02882c50166056c5b38451077609620adca9b16da04f4037864f0b1e023446a88670b7e043431b85db02de11645b2409580220b6c00f8a93027a01bc0c58043012a2a2c553845100a2056c04f81f3153e07e405b887284af13643e085ab0fd5025654982c504ae0254228426f9a6636ca04acaf30a96150c2c383d70a562b8c25e809484af02cc162813d00de095c1e4845104b3014404f85cc84af0b1409e806f08a20946028809f15b207cc0fc8d468087004416d801f04a20b140218af31bc62bac21a865b01ed09462c38aa7154210d42c78529051a2a92021c2db058a094402188d111aa13d46ca88d2808702cc02883c905b603dc21b83c900a204f4037804284a32e0421a80f483170b6c549813d00de2b3454782a71626014407b8b0b03161142110c0510381062e0288a8f013e0f5c0fb8b0715fe062c05a859e82e3161c6bd81f281ef2a4c09e806f086a163c46a86f902d2059c221808d04de189204ac52111c5007e0088587045e07cc0fb801f0326084c04a80bb01ee161c008822f1be503de05083d90a96150c2c3852f04a1025611781f303f20044549813d00de025456f8b031536014416280b30542353a04ac011045e025404e867e812b) (ReplayFast.packedGroup 6 0x20ae27182588b4b169403c42af855e08fa414c28d060d201e5d28101170d200e07f8c108fd70ab4694424d89d606e4126823c8fbf11cc25c47d58b5a183c1ad83370012018210fc21f044111161f384450c351f4601c80b900d51f3e04e8093030d1f1e17483968f83012419683310ee7100c1c24205844a0814675468f8ace207a342c68f00ea1a12354c6ab09821aa2092c07502491dbe2118d2e8eb70c0c3abc46f09091d56097804101091d3e23982588e93130c3a1c46d09090c461888321005101f600c807c8e7b0ab4164473b98da2eac1aa8c728e7309b4159829a8e3b15b46954713860a1212388c4e30b151be620f82408d6f159c2ba468384ce09f2340c46f090d179620585e48cff0fc420683fa8b470f142d1467d83ba0b7233ac55f0b15196e01680610eb60d2232bc2a5059106761f883fa8337066c0ce8556850f01440c682868ca301c41e382b48c9f02f410280848c93052c0504647818618e60a680a08c6f0f640e1403d807a01aa31ac4cf0996248a319c4c50992130448d448988de12222d0c5a1066d18c601683a300f118be02380e88bb317642dc80788c5b1d6c03b40d381a6046a315c04f1ac9189e1e68499067118966cb823e8c471484121405b87a2016a107c20f0c3f02f4042461588da121a309c24f05b9184614a8cf881d706bc11e40e781d60064073460d89ea164a199c3db0a2d016e177805a86530ca400e83328c13152c2c5460784ce09ea126c5530499180e154829e8ba3158c2e845ff864609322fdc40708c117ce27a84de8be305f416c45ed88ee00a221dc43f087517a62b185768bcf097416e45e587f614ce29985768bc305a422e45dd88ee11d401445d582f605d405045d1880e15da2e7c1b5047917360c981f08b9301c42e045c78ac215da2e2c24f05ad170e1f183a88b8311bc27045bf85ce0ddc68745ab808a020a2d2cdcf0c15168e172836106720af403145a1857a01822cfc53b0b15167601780628b37166c1e083cb1981166e66783bf198512ae01280cd019e03b4252c4a50956155a2ccc55d0b15165e17982f10aad163e1bd806a8b1b0f0415a4585805a0d9c1d3806100af1d6c03c402180ae00822c1c09b03011606272858a89fb056427e454d81ca03ac066823c8a7b0b8419b453985d60cba295c221002a0ce2284c3db0919140e1eb80ec89fb08d468144f787ae070a26cca270b760f9a250c3d71a1d127e1d38078892b169c6c3843689270b9c68744918ab2162a247c2b510b5123611a85168903008c0de444d81aa06a4014444b85ce03b2222cde500c5110e2af8559052d11061708338886f04ec06380f08867185c1f34405863613a4690825887bb379451343c985ce0cba175c2ed05d6155a09fc13f05690846108858a872736d419c4391816234e2077c3c101dd0e3e05b8cfe871704d42e8434b877e33c21a4c06d0e850d1e1b88d10868b15642c24063809a018a030c04d00c106fe02881be80f701b403d411380de044a19cc053067101de0368076868701c41c9433780a60cda19ec05306790cee029833a81e3013c07842bb80e20e4203cc06d00f10ade31a862a856b18dc27b42878c6e0a1a158c5ff0c5d0aae2ff8622854f17fc30f42a38bfe181a150c6270c590a6631885e0802f18e400b428d8c72180a144c6390bcd005e2cd8016850f165c00b42858ada15f2137c5590b0507362ad848e80b301640e6405b80b60d12035c05500d503e602b80f884b3156c24642578ab61252128c55b092109362ad849284831574202423d8abe0a120e3c5590b01071602d83468387016c1a44095871202520e0c56d1a45063e1778d06831700fc67d417180b23382006c00d142905ae0068a0882b700345024157801a28020a0c00d13f904f600689ee825300344f14111801a27da087c00d1421042e274858a8213032407dc05701f503f610c80b3058a08f207bc057029203f207ac4ed076503ce0a6845f030503b602d834a813305342284095802223a400882270582027415c854b0a86025404c89a704ba14544d184b501da361204cc095013204a204ac0111ad229c400882270582027415c854b0a86026412e8515012902660088227058205646b4809881db13ec4ce4095896a36141ee84f50215010e03680a903f600cc03b40118022010c701809b1bfe05c2046c017056217c2021c00d008607540eb89f280fb009419840438022010c0a3811b00461d3a02fc00d13e5010e00682b50022010c0f082d900222c8402f8d51021204a42c3838d14a2023403e8dff076d02361458ad080fb055c3ec4043821204a46a8800d13d628044f189db00a2087403881370516010c50a83c90f06080c304822303ee07e44f389d70046029c019850902360e340a9882d0b1e2832021c07100a200341148a05049a0ef404685c30c6a17b40218da7038d010e114800d092e14641ec8a11093a27f2010c1490141007e0138330802308ac2c38011003e29cc53c8a6f152601c4021802114f60ef405b80f7150a14ac2908a71150a29b4028800d13be152c2a181df14d612d4541818d0936272407982b70e750086021801f14da014453c8071002229cc549814114fe0084542858f14f201c4537800d13be04a42c3852b14f6179405b816b0a420e342df89490c6e0edc1d98617007233ec67e845514f9))) (q (q (ReplayFast.packedGroup 6 0x2a86701812e893f00d424f459b85d200a21e3c3c70b35267e1ce801092df267c4b748798b2a34a443c4a73811e29ca455c8ab054a214206ac0d5037529ee53d8aa095730aa443449f3882a27ca55ac35906e62e7a557c0d500512aae139827500512a9e2b28576954b024404985189543219415987e88d7b1af44634a1f85520ab43e248798ad2210a42bc2a910f11aee15286ba8dcf1b9c37446658cca287a3edc85705661f6a53dc2ad05521f4a066c0cd019e155a3c3c56314f510261ef84088efb1df4159878688130bfc2048cb68d7b22ec20986bc92a70f5c1c2490b9216254a3b1c9570de61044487440f881e2a82348c76308261a42550c41b0dbd2a7e2aa824092171bbc208890a953717a467288229533057423442bf8122023c15f4a9782ea1192549c2e703892a3e09683b4951707ac01e81e4950b130c4e34a8382fa29fa2b9c5650ae529fe14785e6890f121c2b94a7d94d608f2347c68f0aed23de18288f68f7f1de40d087be94f715ac4104a7985220b6253bc56d124d29d6341879694e7024c22848f7860623da3abc30309861d5a538c4f309b929be20c86ea94db17a44c3451188f21442535c1a9036600a2534c3410971299e27283b88a6319541f344878a62121a532c4130dd117861f185e094c313bc2c54a5d8ad625f24efc9df0141296621e859494af011c2404a5382d21cf2528c40d07f5293614981c6949329143f5881e948b10fc4b64839855a20e2520c56b0efd1b9e21f86e6947b0a5416c44dd88de137251cc4c30c2928de0978a33808203a250fca1f11f1288e5118904946306d41284a2388221ba250fc4170dbd1e2627a8788943b1a0c3ee4a1b8a9234aa50cc01b004603a2190c32104a128561e983969423279c508840b0a692846341880c941b10f42c8453389c6095a1fcc53307f1282600d8027065524f601f81e68ccf24f4333841512ad24f64a6893d12f515962b18564940b159c3bf4a01897212cc0e585148b8f171c2ab49f793ee1e9a4fec2d903b60b6a4fbc4190d2d105620c84150d9127ce374841b120927be4f78c9d08b630724f7c45708aa30624f5cc1b1936116465049e78d062062388c55b0e21278e20c86f493bf05e416d49db897212d44ebc3d91a1d235627488d493731a0c411432389d20c8c3a743a987c601d41d4492988e6094248cc9290996134448c49299372133c49449cf887e16524e1c5190a5926d62108460935310fc4b449a78082268605e8080933f10fc4bd499d8bd21eca2b2c565131d266e1b7836906ba32b229ac5350aed25c627285269293012c19749258a7614fc25947bd8f7a24922f6c5490aa612ca192c257039a0c942f6494584ba0b5a3dec7bd0a5d224629388910a5d24f62078904926f09742c2492d8d0620ba493c4251a4517ee2fd85768a6f068430343fd84fa14dc1fe492587aa1462491c16502c21bea490c0d7005119be33787209227132c266892a91d7007407148e9804600940fb809f0739238e2b582ad0b252386012801d01d1235618d874e91a70f5428a486f863619da42dc46d097e1212420c56d096519962068664868f216c1a347d58136061a3c4c4f312c11dde15488808eb713d42c84749884a118235fc4fb1a6d19ee0a380a08cf3132c69846778362095a244c303091119be0b186be8cdb13343ad445d87ca1172333c4090816243a332c4090d91198e129852e87f70fec29b827c888b02c4222444d83661132322c0b10fa9190e18087488c4702dc31144ab87b212aa31fc03310dd18d61b088408b93130431a449f8156127a2c2c4e50a5d0aee055858481df02d40774153877a0aea08ac15302290eae25f8614869302941a4420180de01c453c8d1b14ee08ac5368777150a152c2a183aa823304640128117013a0e740a8801083ff07fc322863f073e19bc321820109d617220f8c19303e208bc111852c8c87139c321852d0cc3088c0f9464389ce33b2320c1e10a59138604881f2897b0f6c3c4446b87a60e621d5c4a3097a19b2100c64109de01c40368201075613840cf82fb08d609422e4c5c90cf107fe32281ff0cdd17ce20f846089bf05f423241ff8c7e07fc03885c90be6190c275867a83ff01c426f807100da07fc29083a88c7f01c431f84e309d2198c33285f30ccd18fe31f866109ca19e433b80710be619ea31fc8d50c7e13b446948d580da0684100463f8b9218fa469c5c90cc523462b6857e919f154c25c451387aa08bc28948cb860a1222454c4cd098e13444da48a586b6211a44ec89d124e13cc496489d89f613d4490485b8c1e2f121a3c60f17a20d1c5e9460f90b6183a44dc4bf099a132c4924633923a18cc48b488f831a08740df488d82a6045a288c47b00510aee17183a1057506660cc8d1e82ab00dc1b284830611034606881548323064402c450f8a1e027c2884889808a0202443c06f018e04ec470421f8946087a43ec14301e10b3611d82cc908f211c1b3836d199521ce1b68b4490e30d945e1484186b22102437c1fb00f5211e4238cac90cf13ec1568d3690b70d7c1b0835b19ad213e273858a909702540ab484786e632c229ac53504f9183e307837106e63332307ccc906ea332a005c60f1b7634246de800b01e121061a98bba906711cc0e644bb86aa32ea25bc4bb0a8a12da416cbeb01fe302a2c8c5630b21) (ReplayFast.packedGroup 6 0x29e0538b7e8c4b08bc2e640778152189403b462786a6189a2bec4e70b31151e3b785470af905e612d817905b92cee2b6883303a21f7a4e3c38708960e1207ac18f01e917ae210861085130a244e3850113990a2627a84fb138909ae4e589d309e627420d1cb851735005e60a8bf501fe2eaa00ac18d00a207ec019806d0bd60054144801704d6068a47cc95908261bd2207c40f0d92104c47c4a23967614ba332c6651446253260cc403125d2de60248b7898232dd42cb4c0f980e2f9c07f8b9897cb08c402c4b3f85222cfa5c8c16102412cfe11e8549038d2a161df83e8854700d418382a300f124ce26684cb1265299612d82dc941305643a04005877e00124d9c13502d91496292858a91cf0c6c473492f8092238419749218b2e343a3ccc01b004603922c1c0910b050c96011802714120c9419747958f321e4e3c983050f2914e6024853891d70a0c31748b394ee15b43e88dd51a562ccc14988ab81ce22a639280cb025d0cf61e5833c91370a9415988b28fbb02ec041c04101051a363468185181d172650f87dc89931724454889b099e13244d9489b915226f423f88a91509176601381f4822700d4053811f0bb2044a3e6c4e70f990c862398320900f058416446e189da084a36fc02511d5103620684130832253235dcb3f12a118e61e98638881b25ec20689568d671bcc3598a650dc11ace20586de8c93201c45541458782051415a4235846a1922319c055124110e621c86bb055a0acc359458f8076163a2c6c0b50b19172631985c9113624ba105c20b0b152d7e018836705e9218601788608a57085c1df8359093a0b1430d8dbb1bce14aa220c3bf069e1102328c1390ca112b61128058837f0a2c0df44a9895212c42ab44a7894e12b22e5c1390b952d4608280608017002c19b4adb803a01aa4adc2a707cd14f61a7853c91bf009407d489f833607da431c5d310c60cea010c0c3004122662918ada90c3356c03145cb8782172a42fc055018202822fcc02f05eb02c403142c5816e148c1f6413787a60bd207ec0fd058a04dc2fc47cd89ca1d523e5c4130832256a3acc861113e0a944224753907a237c15288988e8f1d1c3f182b310bd1d1e15682a90f951b1643082ad05521f321e7c3cf0e8e1d4c15287588d7710e435d86c48d6306440f6443988721ac2455cc0f1722040c5f2485d94f622aa3f0c7e105662172416c82d1739189e170862696872e0c5ad84a315d92c2e02583308cb7029432d4045808a156c2ae82e916a12b6e1d08b0a9193232424d849d16bd2326578849915b522fe32a83e890f701145a1469f96ce0d641b989fa8c5718ac005869d80260cda21cc69d0d3d0fc61f884388f930aa415687c8902b205443d82a5117d22164428823054a2322605c03f00d530261ad834f17812fae1b28cc8978b09740f64bc3883e11a25d2c4190bd12e1e149871c970b302407f8be8908f0d844234b8183b212e2467c549119d2dfe08f816c96f3100c197432589d20c925bac027004a09da5b8c4e7092109ae135827c96cf283c5b38b7296db02fc01e4b5986b60d9c5ac4b6b8b1214ba5accb5916b52d9e1ad8b5a96cb02c40578b0493bf350c25a4247848e277a5b0c4130d2d2d760be846296b32d340258b4296ab0634110c21704412d461d683308b4b02ac57983a30b490e2e058838a969f0e8c2224b4b807e0f225a1c55b0aba0f2259fc40b08261bf259dc7130a4d2ce620986ea95df1b9c37a4add8ad60acc2c94ad5851e25124cfc37b1a1d0bd617a839c89d7033401441b1836213ac0e6471387b62b722c8c43f0b2100e601c8ad488e3267c174801088df11bc38942fd84da0a6a0d2c4eb15dd00560fd8015001217ac6e782890726069423882fd0909239e274825690c3239c43082b30fc92cde0528062966710846914777918a1ddc4cb4b319662312466284a319a52cc65988c470932312a598c49d0936331a2fcc16f053217e2403c807020a03fc5f74b2b82ba100c2344b218046038a58ec29119f12c4e17283c5067127be01680608e6b15dc391c5670fe10bae013802504ee0baa151c2a30b791a2639a868902d21c8a4f5c0bf0292061a39bc9ef13d51c9601d80e88e0702fc0c343d187a20bbc076468d8d1a236c36281630e491a36346873702c21c0a346c16902ca1a32587c2e914290abe05782af00c5007e025801f03792c2e1de83e8960f0a4c0da8b03943608f2243c4cb090d2bfe05f818295f3012c2cd4065816e019257bc0b7047e0fa415385fc95e70f141728336911f30e41458c5a905702bc0314803833e07a23a7cbf110062e9a10fc3cd031a087a33bc31d1055191618e874e811b0634046888e8c7f0efc32246238436188a1e3c43d078d17fe27586768b4313a42ff4393815218fa005c04f0015087e2518393043d0e2e1b3803100c1001607f864506b634241c58013000a168212ac253035e07b2123c255048e0282577c1b110652bae01d806a95cf072c25a4ae380920caa56fc23b05952b76114864695b3024404985148a1b092c286852c8c13138c2ad8661036218240e64ad581720212566c475062e0962565c17d0bcd2b1e20384688cc3138c330852e895b12b42ab469d85521a72561c0910fa92afe09780cb0c5d23c602480e8915722ac478413d9bea04f23a3c2ad05521d1a55dc2a50f09)) (q (ReplayFast.packedGroup 6 0x101c12e852d09e2283423041618a1a15940b0889b0aed164641e84c11089058603a87290bd2101c0b08457863a11d20b0c5e90a1a1c5c37181610982115c28088e30b2105860b086c1083223620b0c2ad02c20b2238bc50d0bd201d437187230e2e130434cc6990d061ed234cc6830d311c5e37187230e2e106434187b68e2f1a0c34d46e38d52106441884c1105d1aee35d84c10dc5115e22b883911b9115e38b89ab08ae2372394c571081a1c52371c7cb0dc51c8e53f828f15aa052c0c8806903051c562868aa6832309740f681eb032208c416b431f863e0c3c55546b791720a9443b444d889a1a12351c57108191a1611e80db1555106e12e894508360b722e1c33f0701143628681f289a31a14351441b82961434160441593ee15da207c2ad13c501d603a84c508362314486407580ea106c48443238aee159c40e407580ea069420a4075881e01d406f84d080eb106c46285c300ea1fc43918577080e243444486b70ec21b5c5ee872880eb106c4628571081e12f41918cb50ff21d2c3fd87150fda01d43fa45c3881e106c2b888c5097a2244268c4d1083629d203ac0750b860e343f948c58c12105620d85710829134620d87f088af1fac15684570591106e20d84d11896134420d868e915f29cc23248918aa234d4438c317108f09cc3eb4635908e18d44388bb68fc72ad45d1836118dd106e304841a8d6f0ab435b47178fc61c5c692882e8837224420d893091233394267881a89f313e40cf892905f60fe2207c40f1535144628884b4911322bc26888c48fbf033407246fd88e61f7c17389da8d130c7420f84748aa306d4193447588ea154412045fb833e11d22a8c3f307ea00a22a5c093010100a60db81ab005111de31788f104a111d6128855104810c9e128825788ea11dc3eb41cd8aca22441ed85fa832b006419381cd159a156c12c85510a9615140ca41618d1205840b286fc839b095c0e683270bb91ef65e1841f18da06045158bc30a5a160c28c47099672253a36dc6db11961c22376c95108261bb237dc97109ca1ef444446e38df6102c37148cd91e21c941c344a7894e14b22dac7c10701164646b85911199129e2da8b6b094d1f5e07087d694472fb407f8ba293c72a64164493d88c2288c2344933809624f2498c6c9099e1baa482c40709f1226e4f1897c90a70f441c047fd92f2106437847d781b200a234cc7b9174a1a620bfc17f14c91cd620a890e8e4f052c69d8182882b10543f8891110d204344814415882a1c9a35bc2c902ba1f5a20ac6b70e6a105448246b78d6e05f44888ac70bd11d7e481843f12091ade3f8891d053a1adc15c890701be0a5c58b857d0ebd1ade35b87f08faf296423146b78ec63392331c07f025d12f633184bd120d198e69887fd0d6e247c4998930853b0a743eb829d1136214a14ec29d054a2ae43fe419b833607d2273c4e70cc532d62b38c1d0aed1d7e3cb85370ebd2f760b082cc97b733dc35843a58162168a196c32d074a0e8c1d08bda874b31941d38bdc865b2f7c63a83a518cd0bae175832c993307a40f28c45818201aa5bacb751241097e12d825e897b132c4864097812e12f233dc0970cf5065604b81949447025c5114a2b812e28aa31cc0970c710c9604b83248a23025c2884af9812e2be211ac0970469091e04b82468bbb025c2ee425f812e097a389c0970e25166e04b859a81ab025c06a4aab812e2aaa535c09714d50c4604b83108c8f025c32345d5812e1752226c097089913f604b84fc8377025c0dd40a1812e0282014c0970051300e04b8ce297df1cd4487491d921a241c48784cb12392fae2af858097b315646744b7f8abe33a248ec6b70fe123fe65f8cb5086a300a47bc8ff11ee247253ec09714f92abe1898240819f1f7409680e301ce033c69749bb812e036c557491988560e12489c2e1060d087e170821e8c7f342431f48a59956311424e8c988dc301fc370488f880e33923d1c88f17dd12ee3d18bd10976332a116c22d0a811e8e4528b7f178d1e7e48c89bb122627323cac7950f460bfc3cf40a981522f7c05b8bd8815302a40558c4e90670cbc19584e91065218e17383790126343a315c35317d5003e65e8ccd069e335a005c62b001e002a359c86301e110ce22c84328cab0ef41d183e70caa01ea206c40d0d65330e19f85ec91db213447682a5114d330627683b8995b13d46524ca1878614841f64c6d88d205342304c4b88361bc244cc3d5072d194605b8365113104fe037813e88670ef405a8651086513ae21f891080ab015401d84ea989300fc1984c47901a1a9420988208513272c4e984bf138109ae144826a911314bc1db80bd111130764f986f3121e105c4bd4889876e22241d94181812602740c04c1587aa1f1a604c3f501c521ae1c98d971b7d0a7655c886a821b043414e4bf5869a018a3bdc2ad05521dea55dcabb0f151d4e62c8c4d0a4231823a3c7470ea515062a485410a9e155444f4bab8aa615242a78555033608ac3ae84b48ac7159c2b18822814f04cc05341bf843a06fa5c2c3cb06752dfe1ac8c08815f02bc5134065878601922fcc3730bf121be276886e8a7b0efc29e49ef814a27ba59bc02d166d17be1ea85ee8fbb04b43ee4b35966a346c00848799a5a21e2443c04f110d1d8e20787628edf063c1db46b18d6207aa0cac0470329) (ReplayFast.packedGroup 6 0x1d7c48184eb122919160f58be505ad18d632286d2897718d425d468985ba1c9c16b468789de26841da467783a2276a2b3c5670cee0dcc1b28b9c8cef2ea41b38c6a8cdf0384035466d8fc619ba20bc97b082e1bca110c1a504820c4c06c884714f900560c6801504411666274859889eb19b427a86768cfb2274486467791a2243444e87f112222b74434466d88422c7227ac29119f213d4336466f975231ec1ad8c7089eb2344287829111a219bc53c8d13038634ac2a4823d16da100c27a466f91a20a442d081c31a56152411e81b3080613d4686867c8b8f171c4bc466d91a22c1c4cb898b1306140426e46338aa60be223dc47908f61f5a1d4c3a9080e2c743b1461f899a26121d4c61f085a0a3c29a8799075207d230fc2910c3e18cc38e850f113a320c148871d160e241c25f89088c8b1b3c53886cc8c6718cc30f44f58e7613cc27a898e8c670a444688b070a1e18cc32284cd098e25fa322cc830cda13cc4bf46338a1e253c26687891905187e486895511a22c1c4c587571305178638789b102c61d122e3ca45132d168604f8de08b2308f402381888a6b09ac29a45639186158c4c943f9925627343cf84c711220fe44e2458d80922de401280e48aef13dc17c45758fc6102a2b3cc7b17460db4633424d880609320dcc24d03720fd222ec16308b9158e4c88b0711a215fc2a48d19033e15464c083ab1311150604989c68a6b143c640425784ae168227cc4f708c9103e20789230cde235a260c1c505e2090225ec5710979129e05b8ca088eb0d3423a4005815a001208bc151022d0236028808c864b00fc319413980360c9207ec1390b1902ce05980fc88eb0dcc5ac44578dda263206ac0d50d09103e390868702d21cca205cc6b18e20d3c63d43f9851e11cc0da8a3107eb01242a64327851e0384127822b064d09160e5824503c50cc664b8bb506aa32320fbc6e1048a07da193c0eb035e078c03580910a810c8e0248330859b139449e427b82c21be213bcd13030602fc25381ea83770c0c180886c813311840c08098836f101c234840c83572e041c041a5851e15541fa83f314f9035e03a80d682c30c3c3eb40d78ac615d203ac07502c213140dd81a501ae1a2413d81b700ea06ec06b81ab034a1a2413b41b781ae01d40d281bb0d1206da0d5c1a501ae01d40b081bb098a1a240d5827b90261aac2098322835701d40d281bb01ae1a240d581b78ae2311a06bc161098a069406b81b71026179441841b7834a035c0db81bb081609de2bb8a0509f220320dbc1a501ae102c03a8161098a06ec0db88310d5606d42e888e71a3220142f087e4836f035c0d281bb081606ae2398a3105f60fe440640d782c213141938323037601d418e8929059a09ec322858708e60c9c2ad81b70356300c06b82770b8d0c9e0dd845700e90b3616681bb82c2132c40d81a58ace15dc0b081a50cee01d40dd81a5083e159c0b084cb064e09ec4c089870eb6183421e82ad16ba2302193c161099606940dd80df10fe1cb44c3810d12d106ee0d28ce50a6a05820d2c1a5037601d2166c55100e906960d2869a83770c744478474834b01d40dd827b064e05842b386890aee101c0d285710d22098435e8a9905990c9e03a8689064d06ee03a81bb0ba234d42b88ce5080e1af420788f8864f058426286ed19c906ee18e86f9064e03641f981ba864326fc26089c882c3058440f832102c2164406f86988bff056413c45d18aa609cc13a831114610836106861e8aa30c742a8459182c21cbc0b0881f02c2265c440810d12d90ea6147855f175603aa13dc07504f60ea42c88689140a1a9c3d043a98b221ab41d485918b22132c073827b00ea1a24341881a8b231a0c354432182c210542e841b7836e0c8229ac4cb0e1110564aa84130de109ee13d8a05082909ee2c88693098a01d435185350d760c742ff827a8d4714d403a8591063a11cc128819f120a11d229ac5350d26132c537892c8b232844351899c88171644205880c8d770c7446a84e91a3a0ee41e8838110de37ba349c1610f5e1a4c29a43a982c21eba13dc27b0e3220c4402874d107e0ea441346ad89961ea222bc40708ad0ea61c683a88d53058440f45fb99ca1ab213dcce504ce101c2fd827a8d4f2d842bb469b8ae2103467246998d061eba33bc4cb0ced1a4e0b087fc8d1f262c26089828cef29bc4b945d182c21a3a286cbe902062e6a271c31907710586273816088331b143ac41cd8d061a920cac4c10dd50586286841909c6073403a816108321ca42718677032a035c2ee45918d4e104c407456592d610fc4ba44198a1a10642c881610ba2037c2b284c10d061ee22b2c7070ee110660b085d10a1a01d420c85f3083e098421e85648833174438a81610a1a1b8c06f869909821a6c34984190ed51a6e29b87b7174a1a6a2e8c50d0ba21b0438a45d182c2143435d85d10bd2101c35445658ae2159443c45d18ba2098235dc50d0d7617a22b2c74709821b120b0c50d02c2159427181cd839a149a2b2c16100ea15942f9841f18da14343de825d0e8214b2383c9b70a6e1eea2b2c50d0aca2a9c360c6c10982257c20987068d832584209870a8acb058403a850d0aca1ef42f484070a1a05842b286a98d521304460874713c51aa620386a9081e1b02354c81308261aa2360c8bd08261b022b2c1610bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x5fe11685c6801b0a3c0068177928a179c0a5825d1bf214b20b0c4fb0b2501561968935033a24ea006c28f00aa0ebc10681a9051e00340ee82d7035e07ba006c28f001a0b5c16e814b058208c40f5400d841a015400b800d08c209242ff89fd12a6191a006c20d036601540d48161036a0a3c0bb8017068a15bc072855f02fe11f4287826b001a03320bfc017068a15bc072855f08fa01d408780cc82ef083402a8279002e101c0d48161051e0d14124817f13fa05dc050834107020bec06b83ff12ad058600b8161034a1be2106c055002e0a3c2af8d190aaa153c2a4855304e609ec1d787df00ce083414781ec841b083413cc2d304f205642328054882f0cb449c420d851e015400b855f1a32154c2aa827304f615242a783af0fbe019c12486a902fe0b640bb80a1082e0d0410644178702005a1d7c5f11b8a05f413c815908c9080e4e8894b12ce232c4e04055840601540d781a90bb226ea1c1c1eb09620e0a101c28f04061a22092c7450bc204944a543878b8e0fe440f43279752304c07f8bf2845b08b418a84bf1352261a18ac565131d08b611684bf12e508b62b289ac8407080c02a41ad80be155a02ac28f047a09cc02a825d15aa06b40f2405580aa0a3c116823c852325bc4cc4055802e0a4406f828f047a0c542af854f0a92154c1398055064e34ac215840d18fe01d429a4291851e005c18a8067047a153418f85550482005c147823d0a9234ac18a80670a9a0c7c2af854f0aa609cc02a832700d217442aa858f05f20e24148807504d6264c26d89848523005c147823d062a157c2a785490aa609cc02a83271a56101c287857305210c9e19f86c0862b0a3c0f68017051e08f4124831501be1a14193820c8657229c426873913a50c9e2a48d2b067e246218ac28f047a1524695828f002e0c5421583f5070d0c561478249041a08f413980170fae0c7c2e1413d8b0e004423886a2812b00440ab813d039e0252148c26b190509de13b8848841b08f40f481cb84e601620c8c435179504a609481cb06ea0da41b78bba82d705ac0c8835506ce32420b5cc87175a0d6c6424129839604a41b5836317a104a65e083711975036e012832e802f0a3c00b812901b63754532806a802f0cac583801681a7056454b4017825205ac18a832b041a0a4406f842901a604242f8819f02fa1194504871d09ee19b4193867d002d034e14885f102fa1a1411e85550a9e154c24880d3025e0ec41d788d10aee1192106c12901b60cac20b82910be237140be841b041a04bc0a88aa088370a442f88dc502fa08f42a78491041e04bc069c15101a5105e094831501be10a2195c41b062b2c74094841706560a3c275831501a913ae20b80490252037c197869b0e690cae20b812901be1d8c024832b17dd11e625681ec88bb037c19444178252037c3b18bef03971ab40e5836506ce2f4a0e5cbcd06da335a0b5c417025205ac20d845d0522072a0b5cb1d0252037c30484170ec60ca40b58bea882f105c09480df08bb2a0c214441b8252037c2164417963a0a3c30483e18ace1cd2094c28f02510f7e36986c707c61b2a0c8cbaf069e2ec2094c191025219bc12d80bf05b90eae38d883508ba21321d4c447062e2bbc66a43278da61b3c1d586cc862f0f7c37f83e10db1072e2018cf8825306441938129047a153c13986750fae072c1898871178a13ba13bc9d10e7e228c08689a48397064413b8129047a155412084210a9e19d40708553064e07b412e8251082d04a6094825d039607aa110c3a91731072e56a81a9035b106c5f241298322072c0d68327032209dc0e58403035208843eb84ef05d219d40088b2b027a0b4c09441cb83220c5c19382770322038421081b50352072c2648645021e19d420bc4170d0d072e0c881a904ee03843eb81b508020c9c0e581eb049211e40c78687109619d20e5c1cf03960b7416b81770581105e0c784bb123909de0c88277047a09cc3eb841704ee08f40c8855504821aac217441788060b9c4388b3f0d4d09de0c8841714fe2b5412e86911a26052c0d2852d0a320a0413b44178ae2158c27a8c1d036a132420b8bd309d62a4c30746358c6a1b422b8c1910ac609bc0d480d70ae21f5c1738347121d15c60c88563062f069412041ad835a0c5c3eb4327864e0642116c22d05ad158e21784f58ae2064416184f50ac513ae60e850f0cfa337220bc4eb082e1a4a275cc1d09d6111c66d43df87be0f9436e441793e6105a360c1d7119d1aee19688f2897b12f436a46b58d6a126c24e8c728d6b30cc24c8c3e8d431b4c36786d709f61a82204c93f128e259420489ae8d431ad43508add0dad0ea6619835b186d06461d481911baa29fa0c8c19107520a3c5e246ad997a32dc1b98bbc8d570a4458146a980921f7a2a8c049065d06461d4819103be2db42f34191851e064458e83a904ba06d40f5852d0aa21a9e1a387348aa312bc31b4191875210b4148871d03210fe662e8bf1051630ea1d4c3a9051e242c2a8842d07f115461d4828f121634ac38e8b070a9208f40cf855087f30fe463f45518aa2258c0ce89a287f301d41fc46a387720e621d4c3a90ae21d8c2168075051e31fa349ccbd0d262f4a195c32b0d370b9c1a34699804a0074072469386ce335a348c0910136060a23cc479096e234c17c41978972165c0cb892089d7) (q (ReplayFast.packedGroup 6 0x25600681b3047a099404a41b3801a015402c854d00ce06e411e855307ea28c415c81090366068a0dcc58319ee07b20d9c74710ba07b40f4822519ee0c9c2658776813302640d4c1af035207d20cbc5951a52065a0d6c56b032f15a440e416b83460a042c8409980b2015411e83f50a9a019c2a98a31001a0ae42a48185021202643248a4d087210346148c891836328c241840e81331524695842a80b3015402c81a903660264601827a8133015402c816b035206cc601809882d7003402a84230572111c06b885d0522317204cc7d7061e090202cc055047a016418f8a9e80b308f42a98055083e108c20181091462016404c812584a608ac0f24099801a061415c80d710ba1bcc0d18c5f06f608ac06b88cf0a1e065a02cc055083e108c201823d04e6154c2aa816b1bde0dec04c8a67024a075c296823300b2142c3eb839905f1049611e854f001a157c46781e50a4a0ae406b812518be065e35a898c8133066411e80550846107c006816b06f601a40848407119e07941248263013e113c15c8313070e217420c84c5013105ae02a8403047a09cc0b580910fae0e040f4833f00b105ae2018055047a09cc0b5838103d207b41258059067e1f5a0b5c00d03d207b4112826282cb0d3c646405b86b20d4c643405580aa2bac02d8dd5115d02662bc885c81031d443f4823b1099015602a8081001a0ae404c8b07036a0fd4299892901ae143c42e826b0ec6329204cc0810d3201542a88cf90e6a04a402ac081001a101c04c80eb035e06e42a7854d07ea0074020819703022dfc1ce80d700aa2e1c0e286bb057205940b54197835e153400e83f504aa00342168b87021207142ba8196813306b40408099160e16340068583170e060415c8d89027a157c0e3858117b5071e0068b870302070c6c4857511e60e6419641ad81020264583858d01322e1c0d686fb01322e1c0848b07001a0ae40e3829d034618d20e3c099170e04245838081001a0ae40e381a30dde1bac0e5819f1605072e51c84890dc9071e5838109001a07ba0ddc81510ae1f6a0d6c099170e0424583800d01020ae46958549047a067c0d980e5004a07141d782b903de0cc40d186eb09861b6c372419785720b4a0b2c74708320b0423684850c860c0c0dd87ff054a22d2070c85d01b309ac6304099885a020604080e101d609cc2a4854f0aaa06bc2af8231048a227a043c32d02ca1caa040c08100b6003404c805b08d2020602d8421001a0ae420180810302160c6c4813d01ae21740438711036a24a467b823d0396078a043c0d70e6a05ac0c783b5082d0206201805b0842003415c808101ae21741f081110e21020602d84030802038406c8081036a095c49485dd047a2aac232846b0aed020602d81090842003439a8081033e035c15c8277132a187c04386810e8d020602d84210e6a100c070823d01022aaa043c1a30de5020606b857505de07b44d38687076e105a02dc00d01ae016c07585490102065c0e38086832f10a4040c05b01d6153c2aa854906420954139800d030a1f5c04083cf038e155413c408180b603ac2a785550a920c8412a800d057209d420180fb0816111c0408aef0872327464583671765020612680eb001a09d407d840b030a111c1d4405b80b6020400680d719f2021e33382b918b629ec34640818852016e070805b09c2020202dc0e101b2003402d808719f20ae406b81850abe106c0d481b5050229ac6018735155e065c07d81250c92316457581dd012614b462f813d154a0dbc1ac84a51925065e06b80f98d721abc136809581ae10e414d86b8810f06b40d481b30fae009402d800d080602546f780871bda139407c83b30816346c2ba4095835a0a040d481b30fae0094601800d0572016c2af809515d607740e980930a5a04f4552847b08fa065a04ac40314ce0a0401281b50352003415c81850abe03ec205857505de0bcc04a8557088e11f40e1809f00b207bc0d18aef17c20fe426841ef88720b0419341ad847a1524695842e82cb21d449d8b91116d016e006841b033e06a40da81b318061f5c012805b15d6074c04780f9035a2abc0b28cf903dd059615c80d704de1cd40b28c1d0f460eaa0d6c05b15d6106c0d481b30fae074c0da800d035907be06b8735099231ec49f81ee835b023c56c8093033e100c0d6847d0892070c15c8313051e0a720d6c0250572144422781ad0627317c0bf8c5c835b11e414e405b883606a43eb805b035206cc60181b5001a0ae40c288df0c9210e40b2826f0c6a0c4c120405b801a106c0da81a9036611c4205855f080606b42a1847d0b1613bc2ba805b0a96070a23ec56d085d06b6201841b050200340da81a9036611c420587d71806067c15c855f035a11e408885970ae911e63a38419058218520d6c55f08f606b2238c8df0fad106e2af823d0aaa153c2a4819a879f1554438824086270c4c18b84470835059621c80d70d2a1a2c38687010d86059456f4125879e29ec092441b95de3272205c2b9030a0ebe14e81a30d910ea615c874f03460c9c2e384cd0e8d016e1da805b0ae90c862af8aeb0122227a169c29d03461a82160c41909861d1a147c4190e8e130c2054279804a03ec60e842f0c9212f455783a88493026c0478262846311e464c422d8f0e0836306899283df273434089bc834b0c8426284cb136d) (ReplayFast.packedGroup 6 0xe4c0fc86251849095e5cc825593de36bc6074161855a0582126c56d08590226044811a8497100c478401b80362c82124c5050685091628e83e8847b035c426423b88e615b433b4163847a08ea090c163024108f634187f0847700343cb4239897e0c22118cba1174e10d45c4422d801a0a5a115c193001a06f2008c2b9002108965ba8d0e8217156c085420d874e33d42204203869e2a120fbc0b71a9a123c0fc839f007106e66c38d7507961a7443e40db8f9e06e43ea85168033006406d41f5838607140498ada83df101c130840c83d30f4454983b283c7166c1db41c786061e6a023c0470379026e04d809d0a3106d66048d2e836716ec51341af90a60eca0d4cd6b05b106962a1859e8347032451b419f992e128c6214137863217cc20f86f908d204dc6c483b48337011c24080e2830300343d9417f801a1dfa0b5c0b50b95033e02080ce822704cc0894167861e0c920afc0ab0ca904960be875481f7254c4e3406780ce23da07cc995130a12fc4c640eb862e0f7a02ac4cb0d1d003602a80fb0cc2003202ac4e701f50036006805501d60a4c06b885c81d703ec27380d700aa0a4c4cc80550526035c092800d057203ec07c80eb023a05ac272817f1012192c3e9864d10761d4442482c902be059c16384dd0536170411c850704e20e346b8860282ff1ce402a829301ae220a0b5c6750222078429740eb81f2049402a829301ae03ac403871a81d7015414980d7001a0bf407540f980aa0a4c06b800d01f105960e387c90fc104960068055052606d2086c4c50d1d03ee02a829301ae266400680550526035c42e816a81d71c7c35c880710c9038620a899481b303fc5d64081885a04a202dc6370a4d016602c82b3055a215202cc7c305521f6202ac1a90abe015411e85550a9e1524427819a80ab0154226805901d6176202cca1b00b2143c00680d70572038202cc055089a015404080df0212003415c8b870abe035c42e8059066a0bc419f8b350ec610b425284a90f46016a02cc00d010203ac02a823d01f601645c385cf01be035c42e80d90572114c2af810d03a606ca086c111061a298207dc1cf096e2b640d240d985721cd43b1842d03c5020602a844d170e015400680df01b20cfc3b1842d01010366139875d0bd9020615c809918b5016e15c80d710ba21244268cad10a1016602a844d00b217640d7812480b3016402a80270bb206bc0fb4059804e003415c805900b6020408685d9035e036407d823c821b003404c40fb8a9202541bd8a4c8103016c02c8055001a0ae40f4801105e2009c0fa80eb035e020202dc05905e60b9c518805501be003415c833f01ae03ec39a8667084e016a07dc33f03dd016e42e840919350166013805500b603ec08680590bb203ac0d78549012a0df45264059804a009c18880df001a0162086c025004e016c07d831105da015406f800d01ae08944208cc30966217411e85610656067c1068202810f126c24c8c4080b7003415c805b0022015406b8225021a059406f8b0710ba09ac043416580aa117407d410d8abe17b42e780eb14c103ee02d802701f603ac0fa40fb8aaa18ca043c4310cce329202dc08703460ba411282f7010e210402d8381160e009407d816500a9016e11282f7010e2104583805505d2037c006805a81031524190809480b70e2415c80810132016a040c29d057219f4040810d09b6323c18288f4810f015417480df05ee003411281811462016417480df05ee12dc66184b3047a10ac0e981cf0705016606b885d010e01620b2c447001a0ae408e8039013205940bf8c95193a322c6548be1093214741d3894282cb111c6558c97193e32345f18ca717f2014c1e6806d0156127c18a85c7028616cc27f82b480b7059402d8c8506ca32420b2cc9702ca327a0c0c0df1462109c0c0422580aa1dd422641ef81be10a413741e985de11320f1cc9319360d6465141cb805e0e920e3c89311b60a9441b41b98122024c28b418188ba06020dac0d7118d069611482628347286c0754099813222120c0c37f001e1cd204cc5c90566287c42c400f801e266c04c8cbb06ae32c2086c9171236247c3fb88671161003e007862b196e0d64657409986c60d44665408191f623f448088ad10ce1fba033c06701022572043c0d704d621740438d3713a2259c0d2846f129502560f684ad03d1021e06b826b13962394471884280b3225c41d826d00b1020617f83031281019e18083031269016614d889680ab015404c834500b2035c35c86af0e1e1a2c08686f680b3015404c8059068a02040d783f50a9a010466080670d32003415c80d710ba04240d18181072e021a040c0990102003406b885d13321e1c2ca81cb087a13c42968465046e057416588c68103016404a819f036a020437981b9082a1c2433c88f8837317ec2438a6c8367313462f8c2f18b214ac62b416b845a2652040c095036a04240068059033e06e415c816b036607740e980810d7a2fa408082c881030ae43d18c53153602020b5c05500b2003404a819f036a06e4203816b1536074c1bd8999039613c425b89950d7e26320b5c00d012a067c0da805903720ae42038a9b02d6160c67b8995038e26640e5c7870b25071e278875283731d1c42e81b90d7a311c15688f88373121c3bb40d981ae143c06c41a5834a0a220d9c50d18b5))) (q (ReplayFast.packedGroup 6 0x4cc0b684591876225421b8be6800b301c0028be7001a014a002c19506ee30cc1be800517310396042820c81ab30dc0ca834d010a008c0008113186201241be8377173230cc06a80f301ca062461d80c517ce18fc43e40d5986e2e640588c33004604740968bd7005a27bc2d385a91b9e01e4318839f186a0ba43e080d500a62f9c0dc8b0f1875044e0ca834d010a00040898b990b1e30cc61e800d05c20efc073811d025a2f5c01a83a7093e041c0aa85b70882181411c4113804600041c585a71b0e07c40c18149028e044c5f341f18046047409682bb17ad06c63e68490832b06540428665187106562148085987a02140118cf9032701d437940eb912a2f9a042c0eb01090556170860b1b760a3430d8155184a077461680b70a46080a042c193073e02120c9cc37080630c40a983f7004600045758b9900620e2c2d4828d12260c1c61982e302cf063c61a415380020d3c1b38c330b1e2e62075c4070046108c37985e90de902162018c31186e0fdc0118001010a30cc2c7818f173230d41b3803107160e8417180ea810b100c6188c37069e0212075c8290b510216011800115a21b1c21780eb074e2f5c0208b710109044e21b8bfa815f06543794023804630da051c3d51869018603a84d48047008c0518c070fba362427680ae8047008c5678ad10b16088c10381f280a703241254023985a014c6188001159e2b44006806103d600fc54581e50226038c0738023063a082c02341138146301c0298c31031630e41bc8c33077e30f4291800d17ae04740c9816711c2044c624839f071e041a089c48b036207c4089834501c1044e6738cf91329041e05588bf00f10186000834d1515014e02983651879014e5eb805300c208dc5cc83a716be16a46e78349100607f2030c053173230b45eb8061074e16dc30d8349072601940fc8c250c4a30fa029c03b000201ac5eb83a7006a02ac61e811303ba30942418107187e1474029861b1b76181415b86270616135c619841306f630e2083c0a3180e30f4000806b0226047c5eb81dd184a120c006805d074e00d45678ad10e2630ec083860502aa0c2c17083f718660dec25588cc820f0e9c055861b07ce1154083411f87860f0461f87131875044e61e800d17ae30b40f28523074e02ac0518c070002044c328806507d230d461f83c1187608bc31c4113874e00d4055861b0c3218146e7849f00f604740fc80e704560fdc23f830a814700040a98b9902122f9c0808c390b1e091401d8c33186230dc170834f077e003405a8c3d04aa2fec06381f717ae047c1d380fd093e092408980a308b216f41f88c2d054e19420fbc10917ce054c5cc803b0002040461c8245186230dc2c78c3305c20d3c00680b504aa2fec1df8135009e095c0fb80a382122f9c0a98b990002040461c8245186230dc2c78c3305c230f40ee8c2502aa028c300425780020e7c042864f041207920fbc06f187a30b40f2852303ee08646c08c2e84ab032c07180e9023a04ac1fb8bd704930e9c151424586fa00fc64c81dd1515083600680e682bf0034074415380ba05740848c0e81fb0e9c298849e817302e409740bb877a30d2057cacf15a2162a000ca730001028e6ba853c80a70f0c122400388a61122000c001186e30ec22c8c07017e030c0f5400198760004619800317ae014c60380bf0146057c61a40a3817e2e640168c37078209b42228c3701260e7c1d380ba80a7014c61b83c104da028c5cc80c1185a09d430d86191b76373c0578af3186902be61b80af072630940c9875c815f0e7c1d3889905d230c2051cc37078209b40518093015e186c1f3839f07460e9c61a80bb8f8e30c2057c05d02ba09b4047820c80a7014c61b83c104da028c61f80af185a030c60380bb186a0b941d183e70866186c30c80fd07d6092205dcc3f015e30b40608b990186301c029826d186e023c05d815301de186c106cde504a9054e61b83c104da028c04984ff041a30c407e861b07ce045e1cf87c681fb09b46dd8b848177301c0368c3704da023c07e85a704ad02be0368053186e0f0413680a30436129c30b82b5027e050c1324003817a02e40f54001987600040018d1b186901866f28b36800730dc1e0826d011e000c30d86191bca0fac6e78061185a02f406180c104ae2f5a030c26d186e0864617806117ae02bc6188b3710c62e62057c153093e10d408e811717f5018613680b901762e640578db1181d000e1368c3701460f9c1d18bd7017a09c46164001986e30ec1e0826d00022f5c05c80bd017630b41388b99009a301c61b83c104da028c30b8003027e303c6a88bfa8007013430d86171bca03f4001806084eb09b41388c36800330dc61d83c104da028c036800117ce013c0a182b50c2e0f9c139c39f07460e5461a4001986e30ec1e0826d0146024c0488001180e02fc0108b99185a00b403185b1054e09c61628c3c82bf2e640168c37078209b45a7400180da30dc61d83c104da024413880fd009a00045cc80c1185a09cc61a815f03f207ec2e68c2484e701345cc8069031d09c61368c370146024c2d3861707ce0e9c1d18c31186a16fc0c78c3906f22e640168b5084db30dc049834d04da30e41b183571862124c619426d986e024c1368c3d06ca16fc618426d986e30cc1ac8c3c84cb2fec6a88be684c70dd461e42618cb6) (q (ReplayFast.packedGroup 6 0x12e449281cf03ae0f5455889f11646072c58f410d8186038c2ac81b3165a01d404183bb069a26340508001039e075c55889f1031209740c38b2308a617e405885bb021906262ad855900a9028624e849b16360f6459740838a7e14ec12f8a2b0142020c0c441b3829a2ca40ca81750365038e2ac80e2821b15644c6855b021a0fb2042c5590aba02120d9c55901ae0a420c1c183149d067e07f81e1141d06562ae855f01cd027e29f853b013e020a0c4c559044e08a442e826b1681060e4f880ff152105de1b98b4682db27a44fd84a31425054e0a1815282d7059c043c0871149059e00687ab04fa00343d582671039051614a8176810f021c0cf411f83b2047a09ec2bf027901b6036814482bf01b40b5408d80da02320abc06d050d055603682b482a701b46c941498f260c040e3414785b6110a094ca3701cd048e475828314ad04661b6816281e303c4628852318f903c628e851f189d0226261816280e304a40b1406f876204bc065824a80db035c036865300e201bc14f40718cb219cc154865280db051c3388611084a108400b806d02fa02bc03881530402055c474808880db051c338806d023205243088425080e18f45ec80f10cbd046608c820080db051c3388611084201bc03681230c7505263088425002e07e40a4815383fe12420a4c7830401051e335866900e201bc21d867282770e040b140b99baa02e40354129868e2a4c09440f98cda058a02ac05501f1043625f898480ab0154086897e823f11cc08f413580d2150208fc56d0dfa094208aca0f16b60d545a640fd8aea058a055c0ab01f9044e006842301eb208434187b081e7109430840f187fe0bfc0b140eb86c2058a071c2d5045903560a5869115fe1ac205dc039115102be3e888a8814f0104065812b01c5028e23982590b7e2cea013c027003a06f2042c42b081a2dea041c0910452277a011c36702c5004e1b98162801707ec10d851f00ed001603883bd07421f9a000c005002600045f380f708d100060008c31002630e400583691879002e0418bfb002630e4005800508a6008c21b85d3055610741fb820c81073814041801308ce0012041c00b1119000661b800101d60fdc619801318720d5c1df800508a6008c0b1841d068a0c743108c3d1aea02bc19d40018092000405d8c37010a2f5c04182730046004c61c837113de16c415385ad053216a46e780a50016001422983e707820f0c61d8c3f022a09845fd8c2d014e047c6034085802630e40118c37010a2e6405883710366028a042c0490002060a041c0490016001422980230002031406480cb17ce2fec09d808517ae020c61b80d501e2174c15380a300d62e62051c00b186e000404180131872001422980b106e2028a06ac023069a0de45cc80b102bd02160648be701962fec0118085069a0de45cc849513dd02160648be701962fec09d80c5002630e40028453004603c44778d090bbe16b40538c071baa2e6413189ee8027035407a80f3002630c4024840305ce0f2457184e90edd004e61b80f301aa0004002800b00262e6404283bd02cd03d600280010016020c6a280d50226107c20180f48227000400580831a8a2b445bf80e681ab0004002800b00262e642298c3301e630dc11083bf01620214618840302260e7c1f380d50c35044e0428c310162002c0028453004600042d58ae317ae0ba44f78c350b620e8c4ad40f3800a107c075c00b04190216005800508a6008c079838b0b760e42009caeb083e0832005c00508a6008c000811d00162f5c020812d0256301c5fd8133002630c461b80b502da177c6f2838b1732021461c858f02a605246198be7077e044a042c00500162f5c0968ac68027002c5eb812d180e04ac5fd8133023a00142298023186e02d40b685df1bca02140098b990442337a009cc37010a30cc1df800b17ae04b4603800508a6008c08e80b50002091461c846706ae004c075408580162f5c0208001010a02ee0c18b98810b002c5eb812d180e04ac5fd8133000a114c011811d186e02d40b685df1bca021466f40a3873e0eb405d83e6810b30dc1b98c3c8017002c0a38c31023a00145cc8453186e30f401680a500460dcc04289ef073e0e8c2d88c35054e1f1c60a83bb187e14741f6400b828e30c408e8005004600041228c3902aa30dc09a8c07024e37545fd834d06f230f461983bf01ee2f9c09d80c70016342c35982150b4a1ad405185d4826b00140a38c310002091454c4013826a26cc00985da83070de40354147828e05560558c3682932bac20f80e4828f051c0848be6828f04740a385b9093e30da0a3c11d000a114c0118d09053210dc4d98bfb024e301a042c9ef014a015a002c0051872060c0ca8c370292116c6038155187605340428001028e0e120c1cc370292001461c845b180e055461d83d71a01004e6ba8d87066e004c078415f873e0eb461a83bd09b105560028c39186e11540a4c0230dd1051e57f81870c2207ba072c0c90076057a06acb9900460f72002cc37032a0d3404280230002035460380051732163c619800d01ce1c9408e80c917ce03942238c3a822702d401189b301fa178c5eb82a704ae0f9a072c0b508b206e42ed89b2800b001407240f380020e7c1d3808317ad0016011800518620e2c2d682990b4e361c60380b5023a0aec5eb812b17f6) (ReplayFast.packedGroup 6 0x19e23a80278072009a030c005160a27b45b2809f00c216a46e780050ab615742af88e101ce04740338a25005a127c03c8afb073e0c8a033c55d0abe039c0028a33025a032454680ff14950186002855b0aba157c5af8afb00c2167459b8aad144a2bd409188e101ce01fc1914061800a2d7c57d855b0aba16241a6835b06522bf443d876e80b700e40028a0315c22c1455e8b6510c22d5201cc1710072283c002819900b600e424b858916e602045c184af16b62d9c0338b2d03a20182040c53f0a7613c42598081158a074459640818a42086c2ad855d01020d341b38b4d065221ec1cf886b1475020601785590abe14843d7821b0ab60abc0d080d71379019e5b3813a80c3084c5628045005e20ac5b482bd1565016e01c8005161900e602d80050072074457a405b80b6001401c89ed160a0dcc24b8aad0bf216bc150806080b7001401c89ed160a0dcc0b180b1092e162428e8b11095e2bf41c0805b03a22ab401785a316020114109819880b7001457a8039892e00e402d851f0a462ddc2578b5306c2058c1c0800516ca019c017859d0b4616a45b18dcf07aa011451a81170725016e01c849700b60d34040821b01060744030800516ca125c31482b11aea16c4031859d0012019c564834b095e2ada041c0810436125c01c805b069a2c8c0418b2f0c520ac42578d750b622c6c17a80090695020624b803900b607242af800516ca156c04081ed01060adc2fb823f03f2011a041c34d092e0182040c34d000a2d942ac8061056e17dc071824280cf2af40e88b2280b7156c2ae816301860d841b98b53168e0f24257832910f6012c5bb839f146a016c55e40398ab6157450185230072058c061835913f227ec194887b079212bc1cf89d50096284c4f2805b843621aa01cca030a46125c02d80d7140e0d345018523000a156c2ac85890abe13544de86291aea27c40e889e500721efc1bb821313f6011458989fe80b715642ae80e08073279424189f8804f00140f3401d91922d0a00cc49d1319001600285590aba020400e816300ce006401383d9092604544fc401d804e001400c89d7003a311200cc05b00ce0204002855b0a7e14ec2ac84b90992094c04189fb16a6077401c801881070014033808102c60d640418a0280b7020402d4067810202aa013c081004e016e0eb81d513e1009e05a80050ab615642c4806703c2009c02d84c91659009e05a8027000a058c2ad8559014213244648253131a133c3b640a18142019e033808100ea283a033c0b5010200142ac8589131a019c0f4816c816b14fc29d84b5016a2492033c081000a156c2ac855d00cd02d62c480050102156c2ac855d03ae283c03a82050ede019e194806713f1020604080050b12063c05a810d0edd02d62ad855d000a0ca40604081800a058c2ac855d01022d6c1af80b48103157400281630ab20dd41b0842d16ad009e00281630ab614fc29d855d0abe07e4040802703ba25240e789db038a02f208ac369085a281a060c00502c615642ae8763085a2d241b68b7a817b045405e887313f502f61a9836113f1020606080810107078459140818182020c05e800502c60204501812b96a60d845b940c1810602f40fc800502c600e434f8081800a058c2ac855d10f6020201cc0050b1200e4060818f021b21ec1d940c183c22c6c0f0800502c60d6459640bd800a058c2ad855d0b1228d405e8a2d06521dbc1db8a2f05d20d6c197803f13a902f6002816306ca28ea041c073000a058c2ad855d0b12020c05e80190ede0ca406080c302ee27e2061c36d06ca280a060c55b0aba00142c48073010602f400c876f0652058c2ac81e116320da41b2842d16dd00660b1855b0aba16245a9836506e62d1400c89fa817b020c039800502c6156c2ac855d0b122dcc5ad876f06522d341b180b5885a2dea041c00502c60cd4041805d06c22d9a041c0830157283c050c1e11659020e039800502c6156c2ae858906a60d645a38a0300330ca400c8139007e078a002c55d0abe039c061808303c2027c1a685590aba16242af811d021a27840028d5113b2040450380cb025610ac12589d50772114c4fc8381140602ac1ca83bd13fd001604181e103aa04344f48051018627840ed89e5013e02841a6855b0a7e14ec2ac855d0abe277409788e1018204cc05e89d90202281c2158453016a280c232843d029e12e425a837709fa27e44fa8483051608744088825000a0fc20a7c50313f604a624e8166816b02d4501410d8186020c0ed81d5069a04345438a890182290c09480b1153904a60c685590b3a169c6bf81bf152a0b3c116410d8186020c04f810501fe02b408e81db069a15642ae855f0182297c523842b0b3a114c2d485ad1b9e0a6408680cb0256092c50b8a55093e296a086c0ad023a156451f813302de038e161822c818315742af8d51034502862ae855f1546067c5318d510141027e2ac810c8107030c2ac8083013e04342ae855f0306053c050c0c90251027e596853f0a76075c000809f1636127425c8166813f15642ae837b036e2c9a041c559165a030c04f818701c603040eb8001032626340508082832701d459641878ab2064a04fc0c30ab2027c071810d81ae1bca04fc09f0a7e14ec0eb8a6910bd038e6d78182818714fc29d80c301c62cb40d980750106043424b83411636)))) (q (q (ReplayFast.packedGroup 6 0x2b2c07340d797aa06445c740d381a6307c61180eb1729034e06980a701562e5a069cb9300263082068cbdf189e07ec61340cf98f210d45ff40cd828202ac0ad40c3976603ac64a40c1801a1a0c34b40bd801a1e3a05bc0a718f502d6216824d1a5501e61a6807881670d3419c40b1869e058a055c35902c5029e1ad816281430dac0b1409f86ba058a045c36502c502161a98162810710440b1408187ca058a03fc3cb02a5002e019800a80fb019c092400f86fe003c0b1407b81ae044a03cc0d709a501d606b882080df035c3d8406d812604f2031c0590d6d007e30881630b0e17ac0be801f015e018a033c067049e16847094067849e384c26f80d308a101966348c65086a2ff2031c46508420d3400684bb11c21282030c3d90095016e5c584351771015625d816280a3003450e878c8007000c175404d80063042025c0030449011600185388083000c066403980060842017c547005d00c615c809902d500be06b8005006200e4379802f12f500e601c84ed026d00e62718041083e00c400681b48063035c06f80f4805f1cc40908882804f000c2c5401f8006162c0be806e803b042c2a1857e8033131c0b140078606058a002c00d0f4a1a0c40b4003805e000c00f84070ab215742af80e706fe00141a08019036e175420640058006007c203802f0aba0dfc2af88e10ab2103428184608007000c017800706f2249400285890a52007c2ac855d01c2115c00e81d901e22cb200fc007000a162429480070006156c29f853b0ab2007c0138b7b164e076425a8054804f000c01881df004d00c6003800306f624942ad855900aa2cb2013c00306f60df41a680070062009c5c14031800e000c1bd89250311009e0018b5b169a2b140ec821f15d9007e2ac855d085a001c001855b0a7e14ec2ac8b7b099212d40ec8b268033001c29f853b15cd001e001800703be00bc06b8007000600142ad85590b1200c40ec801f16122b045bd801906f214bc5b78b490a46120c4de401995ca2dec29f853b0ab22d5c25c8018803f001c2af80030aba1c94065802f01ca0764002837b06fa007c5a68b0d158a2dcc5768a6315022d6c01b80b7042e063417083bf110d007e2ae85590856001c0178027003e1192018c407005e000c2ac855d0abe00c407388a900d210340ba809708c100c6203802f0ab215742af80cf003e118c206402f805e000c2ae855f015e0652017cdd50005009e001818b000600142ad853f0a7615642c4837b0a5e06ac02a401f800e00145048146800f15642ae800708562c9c2ac855d0819001e001855b0aba2c8c0038163165a0d941ac8b1916962c6a003cb2d000a2bd4591800708a6000c2ad85590a46007c1bd837d16362c64295800103a62ac424180751379007e0028af51646148c00380030ab211a423080bf09fa0b5c58a807511d9000e0018007800a2daa001c003008a009c2ad855d0abe039c0918209157d000e00380030ab6156402a8b72800f000c022801f00ce125c02d800516ca156c2ae855f01ce048c08e812d03f2014451a4003808a000c033816300c200e4002853f0a7615742af8523005e12d425c8341010a079c073817502f608d4003402f80c2000c2908523008a001400f8b6500ce00e40f3855d0abe2bb45c1802f0b4e2cdc03f8a3a805f085c026802f16fa0f04036813f02aa2cf4540814301a2298a017c14d0a120f6c003c55b0ab215742af80e7024608bc123822c8007001401c81eb000e15642af87af000a007c5b2806700c200e4001821708860b0c121823d0bee37942ce8606800700145b28ae108862a2400282c305b600bc03185af0b62363415382430c4603bc0458af115d20fb400184fc805f156c2ae855f005600c4016802f15ae288455480e901ce029c091866300f9001e002801f16ca019c0308039008a012c16182d1000e2b4c10c82430bee379459b8064800f085c12185f71bca379c59b8063000e15742af80e701ee04b450b81bf145101962ae855f00fe2882028c02d0c5a2cda025c559045a0116002803903d5007e022801f13f2018401c89e9042e014450180670aba157c47080e70096282c03c8a13078601941cf83a1142a27fa03cc0450aba156403c80e1140d01e60338a03007227a40288061042e007c4fc80450aba157c073804b141604744f880050ab615640f3842b0246114c22f81f913c202cc50489f480cb27c40228061007227a410b8a03016e019c1f4861d1b1a090c1618442809704741e0815f13c204b44ea83a7006a041a022c061008a280a00fca0300c2007c022c523141d007e0308027009601144ea8079007227a410b8a03016e019c2ad855d047e17f4153801f034e01941cf83a300fa2be44ff4065808a019c5018061016e009c4ea804b00f200e44f48217047e17d46e785fd054e2bdc03d8065077a345c50989ff092e144a00fc5590abe156c2ae801f0eca1de41cf85e507dd01e62ad81f9045501165078079140601144ff83bd004e018401c89e9042e02dc033855b0aba148c57b823f073e17dc5858dbb05ce27ec24e8b1280f3009c2ad855f03f2295c2ae855f0c5d019e01c800503ce0d342ad855d00ce01e44fc8a0312920b9c4fd8359141d01e60338a0306ca283a033c06700f22d1c0618b7280ff04b4073407980ce0d34095855b0aba00e400289330791) (q (ReplayFast.packedGroup 6 0x28c0708043005a009407e804309f1009601680e1000205d422f80a3008601940c781c5000a009408d805a805b038402187d100520034016818b115100b60708043014607d43e88029001a22a40bd800100ba00b2051c0e10052010c05a405d8162022c638402d80ba0384021802d015631aa050c0e10052010c05a80ee811302240038742813f168424640638b42037a016cc6318162e7a004c009157600b202cc06300b2202a022c92f04fe011204cc3d701da112c1f98240802f005c05e406d802e01b2031c01700c500c600b80308023005c008401f8146007a047c23b003d023600b816480ff005c04c4059802e016203ec9b5003d01e6459801e80ef005c3a34073802e06ea037cb33003d01ae00b870280d3005c3e74057924e007a029ca77003d013e3a4801e808f0a1400f4043884a007a01ecd23003d00ee2bd801e807315b400f4037802e22ea01ac017057100ce00b8184805b005c3c8402b9a56007a014c421003d009e0e0801e8043007c0ef811e8017005c0724009802e1dec3be4001803e00241a28001000900260048c77001631bc04f8c7a8017002c01081f517450086005800918ee02845498c668017007c004826e8003000407180ce8013007c00480210e3a002a010c01f001a238438e81c50011002e00f8421000213dc5778c78801331bc0068c7b00fa021401d8c67080600cc125400180162e8c0008009031e03a2004c009181a0004010806f004e117c70280ae804f005c0048c0d030a1f3c68080b6804300ac004c001001a002c5d18105144631dc02980c901fa222c0c78d51015d000600b801f001a002c5d18345000200243e780f717da040c63b842311c21c74076400980162e8c06a8c0c800300340058381070a000460680531445000600b801f18de31ec004849918fa12740008233092e0d140058385084608343e780db0c12270c013802117d9002600f800b070a108c1068c6f070231ec5d1802d08fe0c6c03c8629056235d42d88035016600240148bf517be02b43ee8c0c806b007c0058385084608340168381063631bc1e583c518f22c3c63a402d80160e141c0800d004e014c5f6402b81ee3032013c01f023a002c1c28423001a2e8c07f8c0d025a23842da8bdf073e029401680570051002e00f800d164a002c0158027068a01a41be842306f631ec1068c670e4a286463782e1018a032c01a8bdf036200dc02181d30002127401e847f0072011a021c01f05c231ec1a28c2703ca120c01e8497093231f4119851706660f54057403d80f218a46ba833d019d00de1708c7b03ba075c6138001090600dc24e81570c5201e201ac073003e002c006802b004e108c4554027803e003401d802b004e1084392803381ce032c05c4027805610a42018c6715d6024c0478c7b089e02146378d0f031e0094002811b004d00ae0058c0d18ee04040848bec8017007c05f800b068a2baa005c017030a04b400f80bf17be002c0158035006601ac6338c2706fa0de40e98c7b04de31bc09480008017005c5ef89eb17da013c381814b18b2053463c8131030a047401e800103a6075c63d8c27189e02a406880430016086403b85b318fa146c0aa80db095e17bc1e3403d803e33e400b89eb17da1c0c0a58c59051608743e780bf158619ec5ff80c7029a31e40c58c67011a309c0ee803d01520dec03f8c6e811b0a2c04682df05c2267c63740d580ba042451140cd95261302053c73d0efd014600b8050812b007c2128a77026901d6406800d0d061e8200bc01700bf1a0c13487c4802f007c0a2801f001a005c3ce805f01e61e9c3d783e30f5a01d40b384f3052a143c63e401d82921e5200bc01f002e184400e8937080a00343d687a90f5e007c53888d102cd01d6468801e80bf007c00b8611003b00742144049809220ca014c0a517e9005e00f86110806005a00dc71d003d005e00f8295014e0b7400f86110846096c575801f019a15fc03a8543052a234402f86110846005c36f801b012a066c0148599019600141cd85ff00b5033600f8a3d014f007c14a88d100be184421185eb1a26070c04ecdd501f901d600f88d1052a017c2f5824f0c2603542e2405f803e0a5402f406580ca004c04580ab176d01960328bc101622f1a033c0cd021d016e03a809d00b6029c08c80671719029e65984351801016e009808b00b5027604e801301162efa04ecbcf023232e203ac0d711fe008c03a40658046029c658405f803e03c430884230e3a019402f809d03522a3c1e880fc813b007c07886110846017c38e809d038603f2032c01f1a5603740d2806502e60b6416e8151041e04ba032c1a9003e03c430884230bd637540028447003e108c07e818f024e019405b40f1803e0a5400f861108461c740bc8c0b01df2a4c07c40e980fa03a463840e381c61bd2074c01318dd0396093818481c710fc37440e199f2007a06fc15908a1033e2238c78816f049c057c027000901960328023046101f603e80eb01562e8a03ec0b7175101d66028cd9086a3342037cbed18ee040c0808ba31baa3032033cbc9086a2f3a02fc17915d5009e0678c74803b007400fc00d00ea1a0c037401d8bd60a54006801f0afe1514073847702f20074065807c803f037c07985eb052a0034070817d00ce02bc02f8027003e13ba070c5eb0419037e2f58295001a) (ReplayFast.packedGroup 5 0x161428a40238046034a008c017006e003401a818f0022012c049807f08062bac009401f802e00dc006801f07a20714008804c803f007c00b4023804611640618ca68047324464f80eb1761007e01a8403003200cc575802d0fa200ec04880931386145403f8087003d005e01e8039019a01c4019803b15d6024404989c30a2e00c2007c017011a003c0174017802e003e007802a802f003401788190f4e005c30489730a6e139c3b3401792fa206452e89790c1a25da007c0290016118404c800f002e008a017c02908d10096021804f008203ea00bc30f0016005c076850300fa01a200bc31d05f6002c012803300760034002801700fa01ac04d8030802f00bc005843d029a018c22883db07a614b40228049010e09a43c080170fd61eea024c269001101160b38b31010e01dc02c838d10b62282000c04500010086010800080831904000403b83b2000201bc03b000100ce0f08000805b077c00040258ee6008e0058dd500e100661c08054801700e40058033001a01bc073400b801601e400c401f802a006e00d808b010a324200dcc870156321200acc4317c630ac00a8c548033009c01c800b00ae117c00d8055031e0062009c013003e022c0118bb4803f2ec408c8c9e8033049c00c4013990e2eb40098c8c803700e4005806f003e015c006892e801700940138069005a00dc0058dd5003500de0348d00805b009c012865c8037006c02a402b801a279c3d34025804e01ec203815d000a067403982c9006d007e0008027007211cc006802500a601ec034801f0b0e010423b4025800200e4012806f00560034470402b811e01244944025800200342398609004e00e4034801f0b0e012c500401b831e16fc00cc05b0009000608480510036059c006800113721eca000c0010c12006440f88e30a02264200cc02b00ba0004304802512f2206427d8019055a317c04f8c82805700043048025005625e4433881880570004070807b0c1200ac406886712a900ae0008609149200ac4338a510d4900ae00680010ad218243d7816102fd0006016805100020034012802b0d061e9a015c02b14a60006006877f0002009440c8a51101900b606086a48003000402886a5004a000401586e70fd50006070807b00360094006800100d2070c60c809c8003006c070807b005a07d4000808118e2022c032408181c201ec05580b1080631aa032c0e10806318a016c00d01c201ec60c882d0002022c193402b804a00b4015897d132e0176040800080570094016818101c200ac21485431046261c29b857d0ed100b637a802501c201ec4ac897d0cfe0012012c00d01c200a4073802d0142))) (q (q (ReplayFast.packedGroup 3 0x2401a8c8d0016004c0fa801a8017000c00880350012182400b800f0652007434b800b182e042405d80d917ed00762738010802f005c3d9801980a21a5c3d38169014d005e008809500a6010c012846118da025a000c0030032019c00040158c120046006805f0f5a00243d98a410c1a1eba007c0030039001603a8003801e000c03f8011001606b44e780048023003c03f80148007000c0078011008e10f403f8197002b014469386f48023000c03d800f006a01fc39b40038006175c0074003803e004403f8497001a005c01b800f006a008c01987d1005a00ec0108015096e006c3e8803f18160244049806d0006) (ReplayFast.packedGroup 2 0x1d2005c00b0d060002005c00b002a206a005c005092e0224005800f05f60022007c0110b0a00cc27281ae80172004182800987fa0006004878500a21a5c00087a702d2195c3c540098032000600180e70022182400b800b12e20b342c280370066002401a811100c20002005c0030022182400b800f0652)) (q (ReplayFast.packedGroup 1 0x340008a51039900260b3800d0015001e0068015000d000e001894c800f000c00380750002002c1fd84070106009c3824007800601d400380030012) (ReplayFast.packedGroup 0 0x140058007001a00040048053004e101c1fd80028017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23448 : (runProg 6 (evenMask 217) (s23448,get4 s23448 0) p23448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h84 h85 h91 h93 h94 h104 h107 h109 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z6008,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u74 Z2166 74),(R Z7372 u104 104),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3632⟩,⟨⟨(R Z294 u69 69),(R (R (R Z5556 u43 43) u93 93) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u74 Z1322 74),(R Z6286 u116 116),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2564,(R Z7765 u28 28),Z2564,Z2564⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z553,(R Z5671 u127 127),Z553,Z553⟩,⟨Z1724,Z6510,Z1724,Z1724⟩,Z2836,(R Z4887 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5803 u43 43) u107 107) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6708,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z3120 u128 128),(R Z5322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1149 7),Z6050,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,(R Z7472 u116 116),Z2280,Z2280⟩,Z3725⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5581 u93 93) u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z6340,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2631,Z7791,Z2631,Z2631⟩,(R (R Z4801 u76 76) u91 91)⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z5698 u117 117),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1754,(R Z6548 u28 28),Z1754,Z1754⟩,Z2888,Z4985⟩,⟨⟨Z882,(R (R Z5831 u109 109) u127 127),Z882,Z882⟩,⟨Z1925,(R Z6842 u28 28),Z1925,Z1925⟩,Z3325,(R (R Z5373 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5500 u91 91),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1206,Z6172,Z1206,Z1206⟩,⟨(R Z2423 u43 43),Z7598,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4243⟩,⟨⟨(R u71 Z366 71),(R (R Z5619 u43 43) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6386,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2668,(R Z7818 u104 104),Z2668,Z2668⟩,(R Z4833 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5741,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z6598,Z1797,Z1797⟩,(R u121 Z2953 121),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z5862 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6861 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3384,(R (R Z5418 u91 91) u93 93)⟩⟩,⟨⟨⟨Z163,(R Z5516 u93 93),Z163,Z163⟩,⟨Z1228,Z6224,Z1228,Z1228⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7740 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z4531⟩,⟨⟨(R u74 Z486 74),(R Z5643 u117 117),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u1 Z1663 1),(R Z6430 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R Z4861 u76 76)⟩,⟨⟨Z770,(R Z5782 u127 127),Z770,Z770⟩,⟨Z1828,Z6652,Z1828,Z1828⟩,Z3018,(R Z5257 u127 127)⟩,⟨⟨(R u84 Z1013 84),Z5970,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2042,Z7006,Z2042,Z2042⟩,Z3472,(R Z5436 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5462 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1108 85),Z6016,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2253,(R Z7444 u28 28),Z2253,Z2253⟩,Z3642⟩,⟨⟨(R u7 Z309 7),(R (R Z5561 u93 93) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1353,Z6298,Z1353,Z1353⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7772,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4746 u76 76)⟩,⟨⟨Z599,(R (R Z5675 u43 43) u107 107),Z599,Z599⟩,⟨Z1735,Z6518,Z1735,Z1735⟩,Z2850,(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5807 u43 43) u107 107) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,(R Z6769 u28 28),Z1871,Z1871⟩,(R u126 Z3204 126),(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5484 u91 91) u109 109) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1165 71),Z6066,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7535,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3793⟩,⟨⟨(R u7 Z337 7),(R (R Z5585 u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,Z6350,Z1557,Z1557⟩,⟨Z2655,Z7795,Z2655,Z2655⟩,(R (R Z4807 u76 76) u91 91)⟩,⟨⟨Z680,(R Z5702 u117 117),Z680,Z680⟩,⟨Z1759,(R Z6558 u28 28),Z1759,Z1759⟩,(R (R Z2926 u116 116) u128 128),(R Z5001 u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R Z5836 u109 109) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6846 u28 28) u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3352,(R (R Z5384 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5504 u91 91) u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1213 84),Z6184,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7621 u116 116),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,(R (R Z4355 u91 91) u117 117)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z5624 u43 43) u107 107) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6398,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2674,(R Z7823 u104 104),Z2674,Z2674⟩,(R (R (R Z4840 u43 43) u76 76) u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z5751 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u107 107),Z6614,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2957 121),(R Z5209 u91 91)⟩,⟨⟨(R u84 Z947 84),(R Z5867 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),(R Z6869 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3390,(R (R Z5424 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5523 u43 43) u93 93) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u57 Z1242 57),Z6236,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7745 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R (R Z4591 u43 43) u107 107) u109 109)⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5647 u117 117),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u65 Z1692 65),Z6438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2815 126),(R (R (R Z4869 u43 43) u76 76) u107 107)⟩,⟨⟨Z777,(R (R (R Z5790 u43 43) u107 107) u109 109),Z777,Z777⟩,⟨Z1832,(R Z6666 u116 116),Z1832,Z1832⟩,(R u57 Z3029 57),(R (R (R Z5284 u43 43) u107 107) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5978,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2053,(R Z7248 u28 28),Z2053,Z2053⟩,Z3498,(R Z5441 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5467 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,(R Z6024 u116 116),Z1121,Z1121⟩,⟨Z2257,(R Z7450 u28 28),Z2257,Z2257⟩,Z3649⟩,⟨⟨(R u71 Z321 71),(R (R Z5568 u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1433,(R Z6310 u28 28),Z1433,Z1433⟩,⟨(R Z2610 u116 116),(R Z7777 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R (R Z4775 u43 43) u76 76) u107 107)⟩,⟨⟨Z620,(R (R (R Z5679 u43 43) u107 107) u127 127),Z620,Z620⟩,⟨Z1741,Z6530,Z1741,Z1741⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4952 u91 91) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z6783 u28 28),Z1893,Z1893⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5489 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),Z6076,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2294 u76 76),(R Z7589 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3823⟩,⟨⟨(R u7 Z341 7),Z5592,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1565,(R Z6362 u28 28),Z1565,Z1565⟩,⟨Z2659,(R Z7801 u116 116),Z2659,Z2659⟩,(R (R (R Z4812 u76 76) u91 91) u127 127)⟩,⟨⟨Z705,(R Z5706 u127 127),Z705,Z705⟩,⟨Z1763,(R Z6568 u28 28),Z1763,Z1763⟩,(R u57 Z2939 57),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R u84 Z903 84),(R Z5852 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1969,(R Z6851 u104 104),Z1969,Z1969⟩,Z3359,(R (R Z5388 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5508 u91 91) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1220 84),(R Z6196 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z7696 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u65 Z424 65),(R (R Z5628 u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,(R Z6412 u28 28),Z1638,Z1638⟩,⟨Z2683,(R (R Z7835 u104 104) u116 116),Z2683,Z2683⟩,(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R Z5756 u43 43) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z6632,Z1820,Z1820⟩,(R u121 Z2961 121),(R Z5220 u91 91)⟩,⟨⟨(R u84 Z998 84),(R (R Z5871 u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2016 71),(R (R Z6876 u104 104) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3428,(R (R Z5428 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5537 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1254 57),(R Z6256 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2515 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4615 u43 43) u107 107)⟩,⟨⟨(R Z515 u43 43),(R Z5652 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1700 65),Z6446,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2825,(R (R (R Z4873 u43 43) u76 76) u107 107)⟩,⟨⟨Z783,(R (R (R (R Z5795 u43 43) u107 107) u109 109) u127 127),Z783,Z783⟩,⟨Z1836,(R Z6680 u104 104),Z1836,Z1836⟩,Z3071,(R Z5306 u127 127)⟩,⟨⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R Z5990 u28 28),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u57 Z2089 57),(R Z7254 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3505,(R (R (R Z5445 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z6036,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2261,(R Z7456 u104 104),Z2261,Z2261⟩,Z3690⟩,⟨⟨(R u71 Z329 71),(R (R Z5576 u93 93) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1459,Z6324,Z1459,Z1459⟩,⟨Z2619,Z7781,Z2619,Z2619⟩,(R Z4793 u76 76)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5694 u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1749,(R Z6538 u28 28),Z1749,Z1749⟩,(R (R Z2877 u117 117) u127 127),(R Z4961 u91 91)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z5816 u43 43) u107 107) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6808 u28 28),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z3318,Z5357⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5495 u91 91) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,Z6092,Z1184,Z1184⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7593 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨(R u71 Z361 71),(R Z5607 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),Z6376,(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R Z2663 u116 116),(R Z7809 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R Z5723 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z6584 u104 104),Z1788,Z1788⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5047 u117 117)⟩,⟨⟨Z908,(R Z5857 u117 117),Z908,Z908⟩,⟨(R (R Z1976 u104 104) u110 110),Z6857,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3376,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5512 u43 43) u93 93) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1224,Z6212,Z1224,Z1224⟩,⟨Z2463,(R (R Z7736 u28 28) u104 104),Z2463,Z2463⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨(R u74 Z476 74),Z5633,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6420,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2731,(R (R Z7846 u104 104) u116 116),Z2731,Z2731⟩,(R Z4852 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5760 u43 43) u107 107) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1824,Z6644,Z1824,Z1824⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u84 Z1004 84),Z5962,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2022 71),(R Z6982 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3446,(R Z5432 u91 91)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5542 u43 43) u93 93) u107 107),Z269,Z269⟩,⟨Z1288,Z6272,Z1288,Z1288⟩,⟨(R u121 Z2547 121),(R (R Z7760 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4683⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5663 u43 43) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1706,Z6500,Z1706,Z1706⟩,Z2829,(R (R (R Z4882 u76 76) u109 109) u127 127)⟩,⟨⟨Z798,(R (R Z5799 u43 43) u107 107),Z798,Z798⟩,⟨Z1848,(R Z6688 u104 104),Z1848,Z1848⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5310⟩,⟨⟨Z1076,Z5998,Z1076,Z1076⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7263 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3548,(R (R Z5450 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5456 u91 91) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1103 85),(R Z6010 u104 104),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u74 Z2177 74),(R Z7375 u116 116),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3633⟩,⟨⟨(R Z295 u69 69),(R (R (R Z5557 u43 43) u93 93) u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u74 Z1328 74),(R Z6288 u116 116),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2576,(R (R Z7768 u28 28) u116 116),Z2576,Z2576⟩,(R Z4725 u127 127)⟩,⟨⟨Z555,(R (R (R Z5672 u43 43) u107 107) u109 109),Z555,Z555⟩,⟨Z1726,Z6512,Z1726,Z1726⟩,Z2837,(R (R Z4888 u76 76) u127 127)⟩,⟨⟨(R Z806 u76 76),(R (R Z5804 u43 43) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1868 u116 116),(R Z6710 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z3121 u116 116),(R (R Z5323 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z6052,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2282,(R (R Z7481 u104 104) u116 116),Z2282,Z2282⟩,Z3732⟩,⟨⟨Z334,(R (R Z5582 u93 93) u117 117),Z334,Z334⟩,⟨Z1553,(R Z6342 u116 116),Z1553,Z1553⟩,⟨Z2632,(R Z7792 u116 116),Z2632,Z2632⟩,(R (R Z4802 u76 76) u91 91)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5699,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1755,(R (R Z6550 u28 28) u104 104),Z1755,Z1755⟩,Z2897,Z4986⟩,⟨⟨(R Z885 u20 20),(R (R Z5832 u109 109) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1928,(R (R Z6843 u28 28) u104 104),Z1928,Z1928⟩,Z3326,Z5376⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5501 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1207 u20 20),Z6174,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2425,(R Z7603 u116 116),Z2425,Z2425⟩,(R Z4251 u127 127)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1606,Z6392,Z1606,Z1606⟩,⟨Z2669,Z7820,Z2669,Z2669⟩,(R Z4836 u76 76)⟩,⟨⟨(R u7 Z723 7),Z5744,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),Z6600,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2954 121),(R Z5055 u127 127)⟩,⟨⟨(R Z941 u20 20),(R Z5863 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6864 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3385,(R (R Z5420 u91 91) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5517 u93 93) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1232,(R Z6226 u116 116),Z1232,Z1232⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7741 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z5644,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u1 Z1666 1),(R Z6432 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2809 126),(R Z4862 u76 76)⟩,⟨⟨Z771,(R Z5783 u117 117),Z771,Z771⟩,⟨Z1829,(R Z6654 u104 104),Z1829,Z1829⟩,(R u57 Z3019 57),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u84 Z1017 84),Z5972,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2044,(R Z7007 u116 116),Z2044,Z2044⟩,Z3475,(R Z5437 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5463 u91 91) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 Z1109 85),Z6018,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z2254,(R Z7445 u28 28),Z2254,Z2254⟩,Z3644⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,Z6300,Z1358,Z1358⟩,⟨Z2596,Z7773,Z2596,Z2596⟩,(R Z4749 u76 76)⟩,⟨⟨Z606,(R (R (R Z5676 u43 43) u107 107) u117 117),Z606,Z606⟩,⟨Z1738,Z6524,Z1738,Z1738⟩,Z2857,(R (R Z4897 u76 76) u127 127)⟩,⟨⟨Z811,(R (R Z5808 u43 43) u107 107),Z811,Z811⟩,⟨Z1876,Z6771,Z1876,Z1876⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5485 u91 91) u109 109),Z35,Z35⟩,⟨(R u85 (R u71 Z1167 71) 85),Z6068,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7537 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3795⟩,⟨⟨(R u7 Z338 7),(R (R Z5586 u93 93) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1558,Z6352,Z1558,Z1558⟩,⟨Z2656,(R Z7796 u116 116),Z2656,Z2656⟩,(R (R Z4808 u76 76) u91 91)⟩,⟨⟨(R u74 Z683 74),(R Z5703 u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1760,(R Z6560 u28 28),Z1760,Z1760⟩,(R (R Z2928 u104 104) u128 128),Z5010⟩,⟨⟨(R u84 Z894 84),(R Z5839 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6847 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3353,(R (R Z5385 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1215 84),Z6190,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7622,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,(R Z4361 u91 91)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5625 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6400,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2677,(R (R Z7825 u104 104) u116 116),Z2677,Z2677⟩,(R Z4842 u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5752 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),Z6620,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2958 121),(R Z5210 u91 91)⟩,⟨⟨(R u84 Z950 84),(R Z5868 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1995 7),(R Z6872 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3422,(R (R Z5425 u91 91) u93 93)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5531 u93 93) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1245 57),Z6240,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2507,(R (R Z7746 u28 28) u116 116),Z2507,Z2507⟩,(R (R Z4595 u43 43) u107 107)⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R Z5649 u117 117) u127 127),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u65 Z1694 65),Z6440,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2816 126),(R (R (R Z4870 u43 43) u76 76) u107 107)⟩,⟨⟨Z779,(R (R (R Z5791 u43 43) u107 107) u109 109),Z779,Z779⟩,⟨Z1833,(R Z6668 u116 116),Z1833,Z1833⟩,(R u57 Z3031 57),Z5293⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5980,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2054,(R Z7249 u28 28),Z2054,Z2054⟩,Z3500,(R (R Z5442 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5468 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1128 u94 94),Z6026,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2258,(R (R Z7451 u28 28) u116 116),Z2258,Z2258⟩,Z3651⟩,⟨⟨(R u71 Z322 71),(R (R Z5571 u93 93) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1435 84),(R Z6312 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2611,Z7778,Z2611,Z2611⟩,(R Z4779 u76 76)⟩,⟨⟨Z621,(R (R Z5686 u109 109) u127 127),Z621,Z621⟩,⟨Z1743,Z6532,Z1743,Z1743⟩,(R Z2874 u117 117),(R Z4953 u91 91)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1894,Z6786,Z1894,Z1894⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),Z5352⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5490 u91 91) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),Z6080,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2308,(R Z7590 u28 28),Z2308,Z2308⟩,Z3824⟩,⟨⟨(R u7 Z342 7),(R Z5597 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,(R Z6364 u28 28),Z1566,Z1566⟩,⟨(R Z2660 u116 116),(R Z7803 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5707 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,Z6572,Z1764,Z1764⟩,(R u57 Z2940 57),Z5036⟩,⟨⟨(R u84 Z904 84),Z5854,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6853,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3372,(R (R (R Z5389 u43 43) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5509 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1221 84),Z6200,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2454,Z7701,Z2454,Z2454⟩,(R (R (R Z4387 u43 43) u93 93) u107 107)⟩,⟨⟨(R u65 Z430 65),(R Z5629 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1640,Z6414,Z1640,Z1640⟩,⟨(R Z2690 u20 20),(R Z7842 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z4846 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1821,(R Z6634 u104 104),Z1821,Z1821⟩,(R u121 Z2962 121),(R (R Z5221 u91 91) u127 127)⟩,⟨⟨(R u84 Z999 84),(R Z5872 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2018 71),(R Z6879 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3430,(R (R Z5429 u91 91) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z5538 u93 93) u117 117),Z247,Z247⟩,⟨(R u121 Z1270 121),Z6260,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2535 121),(R Z7753 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R (R Z4619 u43 43) u107 107) u127 127)⟩,⟨⟨(R Z518 u43 43),(R (R Z5654 u43 43) u107 107),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1701 65),Z6448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2826,(R (R (R Z4874 u43 43) u76 76) u107 107)⟩,⟨⟨Z787,(R (R Z5796 u43 43) u107 107),Z787,Z787⟩,⟨Z1837,(R (R Z6682 u104 104) u116 116),Z1837,Z1837⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5307 u117 117)⟩,⟨⟨(R (R (R u85 (R Z1073 u69 69) 85) u93 93) u117 117),(R Z5992 u28 28),(R (R (R u85 (R Z1073 u69 69) 85) u93 93) u117 117),(R (R (R u85 (R Z1073 u69 69) 85) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3545,(R (R Z5446 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z6040,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2262,Z7457,Z2262,Z2262⟩,Z3691⟩,⟨⟨(R u71 Z330 71),(R (R Z5577 u93 93) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),Z6328,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2620,(R Z7787 u104 104),Z2620,Z2620⟩,(R Z4794 u76 76)⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z5695,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1750,(R Z6542 u28 28),Z1750,Z1750⟩,Z2878,(R Z4964 u91 91)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5822 u109 109) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6839 u28 28),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z3319,Z5363⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5497 u91 91),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1197,(R Z6094 u116 116),Z1197,Z1197⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7594 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4083⟩,⟨⟨(R u71 Z362 71),(R (R Z5608 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),Z6380,(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R Z2664 u116 116),(R (R Z7810 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5730 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z6592,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2949 121),Z5048⟩,⟨⟨Z910,(R Z5858 u117 117),Z910,Z910⟩,⟨Z1977,(R Z6858 u104 104),Z1977,Z1977⟩,Z3378,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5513 u93 93) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1225 84),(R Z6214 u104 104),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2472,(R Z7737 u28 28),Z2472,Z2472⟩,(R Z4437 u109 109)⟩,⟨⟨(R u74 Z483 74),(R Z5637 u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6422,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7849 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4854 u76 76)⟩,⟨⟨Z754,Z5768,Z754,Z754⟩,⟨Z1825,(R Z6646 u116 116),Z1825,Z1825⟩,(R u126 (R u121 Z2996 121) 126),(R Z5243 u117 117)⟩,⟨⟨(R u84 Z1007 84),Z5964,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2023 71),(R Z6993 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3469,(R Z5433 u91 91)⟩⟩,⟨⟨⟨Z270,(R (R Z5550 u93 93) u127 127),Z270,Z270⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6276 u104 104),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2548 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4691 u127 127)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5667,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1712,Z6502,Z1712,Z1712⟩,Z2830,(R Z4883 u76 76)⟩,⟨⟨Z799,(R (R Z5800 u43 43) u107 107),Z799,Z799⟩,⟨Z1853,(R Z6694 u116 116),Z1853,Z1853⟩,Z3107,(R (R Z5313 u91 91) u93 93)⟩,⟨⟨Z1088,Z6002,Z1088,Z1088⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z7322 u28 28),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3550,(R Z5451 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5459 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1105 85),(R Z6012 u104 104),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z2183 u110 110),(R (R Z7390 u104 104) u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3635⟩,⟨⟨(R Z296 u69 69),(R (R (R (R Z5558 u43 43) u93 93) u107 107) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1336 u94 94),Z6292,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7769,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4736 u76 76) u91 91)⟩,⟨⟨Z564,(R (R Z5673 u43 43) u107 107),Z564,Z564⟩,⟨Z1729,(R Z6514 u104 104),Z1729,Z1729⟩,Z2838,(R Z4889 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5805 u43 43) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6712 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z3123 u116 116) u128 128),(R (R Z5326 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5482 u91 91) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z6058,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2285,(R Z7491 u28 28),Z2285,Z2285⟩,Z3754⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,(R Z6344 u116 116),Z1554,Z1554⟩,⟨Z2651,Z7793,Z2651,Z2651⟩,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107)⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5700,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1757,(R (R Z6552 u28 28) u104 104),Z1757,Z1757⟩,Z2908,(R Z4990 u127 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z5833 u109 109) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,(R Z6844 u28 28),Z1931,Z1931⟩,Z3328,(R (R (R Z5382 u43 43) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5502 u91 91) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1209 84),Z6176,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2427 u43 43),Z7604,(R Z2427 u43 43),(R Z2427 u43 43)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z387,(R (R Z5622 u43 43) u107 107),Z387,Z387⟩,⟨Z1614,(R Z6394 u116 116),Z1614,Z1614⟩,⟨Z2671,(R Z7821 u116 116),Z2671,Z2671⟩,(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5746 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z6602,Z1814,Z1814⟩,(R u121 Z2955 121),(R Z5056 u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z5864 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),Z6865,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3386,(R (R (R (R Z5422 u43 43) u91 91) u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5519 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,(R Z6228 u116 116),Z1235,Z1235⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7742 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z4543⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5645,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u1 Z1672 1),Z6434,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2812 126),(R Z4863 u76 76)⟩,⟨⟨Z774,Z5786,Z774,Z774⟩,⟨Z1830,(R Z6656 u104 104),Z1830,Z1830⟩,(R u57 Z3020 57),Z5274⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5974,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2047,(R Z7192 u28 28),Z2047,Z2047⟩,Z3488,(R Z5438 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,Z6020,Z1114,Z1114⟩,⟨Z2255,(R (R Z7448 u28 28) u104 104),Z2255,Z2255⟩,Z3645⟩,⟨⟨(R u7 Z317 7),(R (R Z5563 u93 93) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1360,Z6306,Z1360,Z1360⟩,⟨(R Z2607 u116 116),(R Z7774 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨Z609,(R (R Z5677 u43 43) u107 107),Z609,Z609⟩,⟨Z1739,(R Z6526 u116 116),Z1739,Z1739⟩,Z2858,(R Z4901 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5809 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z6774 u104 104),Z1879,Z1879⟩,Z3229,(R (R Z5343 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z6070,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7578 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3799⟩,⟨⟨(R u7 Z339 7),Z5588,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,Z6358,Z1560,Z1560⟩,⟨Z2657,(R Z7798 u104 104),Z2657,Z2657⟩,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨(R u74 Z689 74),(R (R Z5704 u117 117) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1761,(R (R Z6562 u28 28) u116 116),Z1761,Z1761⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨Z899,(R Z5846 u127 127),Z899,Z899⟩,⟨Z1957,Z6848,Z1957,Z1957⟩,Z3355,(R (R (R Z5386 u43 43) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5506 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1217,Z6192,Z1217,Z1217⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7688 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,(R Z4363 u91 91)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5626 u109 109),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6408,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2678,(R Z7828 u116 116),Z2678,Z2678⟩,(R Z4843 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5754 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R Z6622 u116 116),Z1818,Z1818⟩,(R u121 Z2959 121),(R Z5217 u91 91)⟩,⟨⟨(R Z969 u91 91),(R Z5869 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1996 7),(R Z6874 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425,(R (R Z5426 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5532 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z6244,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2509 57),(R Z7747 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨Z493,Z5650,Z493,Z493⟩,⟨(R u65 Z1695 65),(R Z6442 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2818 126),(R (R (R Z4871 u43 43) u76 76) u107 107)⟩,⟨⟨Z780,(R (R (R Z5793 u43 43) u107 107) u109 109),Z780,Z780⟩,⟨Z1834,Z6672,Z1834,Z1834⟩,(R u121 Z3046 121),Z5298⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5986,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2055,(R (R Z7252 u28 28) u104 104),Z2055,Z2055⟩,Z3501,(R Z5443 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5472 u91 91) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,Z6028,Z1129,Z1129⟩,⟨Z2259,(R Z7452 u28 28),Z2259,Z2259⟩,Z3663⟩,⟨⟨(R u71 Z327 71),(R (R Z5573 u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1438 84),Z6314,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2612 u116 116),Z7779,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4782 u76 76)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5692 u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1744,(R Z6534 u28 28),Z1744,Z1744⟩,(R (R Z2875 u117 117) u127 127),(R Z4954 u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R Z5814 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6788 u104 104),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),Z5353⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5492 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z6082 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z7591 u28 28),Z2310,Z2310⟩,Z3854⟩,⟨⟨(R u7 Z343 7),Z5598,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1568,Z6368,Z1568,Z1568⟩,⟨(R Z2661 u116 116),(R Z7806 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4814 u76 76) u93 93)⟩,⟨⟨(R u7 Z710 7),Z5715,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6576,Z1765,Z1765⟩,(R u57 Z2941 57),Z5037⟩,⟨⟨(R u84 Z905 84),Z5855,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6854 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3373,Z5397⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5510 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1222,Z6202,Z1222,Z1222⟩,⟨Z2459,(R Z7703 u116 116),Z2459,Z2459⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u74 Z472 74),(R (R Z5631 u109 109) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1649,Z6416,Z1649,Z1649⟩,⟨(R Z2691 u20 20),(R Z7843 u104 104),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4847 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5758 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R Z6636 u104 104),Z1822,Z1822⟩,(R u121 Z2963 121),(R Z5222 u93 93)⟩,⟨⟨(R u84 Z1001 84),Z5954,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2019 71),(R Z6881 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3443,(R (R (R Z5430 u91 91) u93 93) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5540 u93 93),Z267,Z267⟩,⟨(R u121 Z1271 121),Z6264,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2541 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R Z519 u43 43),(R Z5659 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1703 65),(R Z6494 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2827,(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127)⟩,⟨⟨Z788,(R (R Z5797 u43 43) u107 107),Z788,Z788⟩,⟨Z1838,(R (R Z6684 u104 104) u116 116),Z1838,Z1838⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5308 u117 117)⟩,⟨⟨(R (R (R u85 (R Z1074 u69 69) 85) u93 93) u117 117),Z5994,(R (R (R u85 (R Z1074 u69 69) 85) u93 93) u117 117),(R (R (R u85 (R Z1074 u69 69) 85) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z7256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3546,(R Z5447 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z6044,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2264 u43 43),Z7458,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3694⟩,⟨⟨(R u71 Z331 71),(R Z5578 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6330 u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2623,(R Z7788 u104 104),Z2623,Z2623⟩,(R (R (R Z4799 u76 76) u91 91) u93 93)⟩,⟨⟨Z652,Z5696,Z652,Z652⟩,⟨Z1752,(R Z6544 u28 28),Z1752,Z1752⟩,Z2884,(R (R Z4965 u91 91) u127 127)⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5828 u109 109) u117 117),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z6840 u28 28),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z3321,(R (R Z5364 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5498 u91 91) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1203 u20 20),Z6100,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2401,(R (R Z7595 u28 28) u116 116),Z2401,Z2401⟩,(R (R Z4219 u43 43) u107 107)⟩,⟨⟨(R u71 Z363 71),Z5612,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6382 u104 104),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2665,(R Z7813 u116 116),Z2665,Z2665⟩,(R (R (R Z4829 u43 43) u76 76) u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z5731 u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z6594 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2950 121),(R Z5050 u127 127)⟩,⟨⟨Z915,Z5860,Z915,Z915⟩,⟨(R u7 Z1981 7),Z6859,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3380,(R (R Z5414 u117 117) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5514 u93 93),Z141,Z141⟩,⟨(R u84 Z1226 84),(R Z6216 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7738 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u74 Z484 74),(R Z5639 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6424,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z7851 u116 116),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,(R Z4856 u76 76)⟩,⟨⟨Z758,Z5777,Z758,Z758⟩,⟨Z1826,(R Z6648 u116 116),Z1826,Z1826⟩,(R u126 (R u121 Z2997 121) 126),(R Z5246 u127 127)⟩,⟨⟨(R u84 Z1008 84),Z5966,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2024 u104 104),(R Z6995 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3470,(R (R (R Z5434 u43 43) u91 91) u107 107)⟩⟩,⟨⟨⟨Z271,(R (R (R (R Z5551 u43 43) u93 93) u107 107) u109 109),Z271,Z271⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z6280,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2556 u117 117),(R (R Z7762 u28 28) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4707 u127 127)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5669,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1718,Z6506,Z1718,Z1718⟩,Z2831,(R Z4884 u76 76)⟩,⟨⟨Z800,(R (R (R Z5801 u43 43) u107 107) u127 127),Z800,Z800⟩,⟨Z1859,(R Z6702 u116 116),Z1859,Z1859⟩,(R (R Z3118 u116 116) u128 128),(R Z5314 u91 91)⟩,⟨⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),Z6004,(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z7354 u28 28),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3551,(R (R Z5453 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5460 u91 91) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1106 85),Z6014,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z2242,(R Z7413 u28 28),Z2242,Z2242⟩,Z3641⟩,⟨⟨(R Z298 u69 69),(R (R Z5559 u93 93) u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1352,Z6294,Z1352,Z1352⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7771 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4745 u76 76)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z5674 u43 43) u107 107),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z1734,(R Z6516 u104 104),Z1734,Z1734⟩,Z2839,(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5806 u43 43) u107 107) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6754 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u126 Z3197 126),(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5483 u91 91) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z6060,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2289 u107 107),(R (R Z7526 u28 28) u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3756⟩,⟨⟨(R u7 Z336 7),(R Z5584 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1555,Z6348,Z1555,Z1555⟩,⟨Z2652,(R Z7794 u116 116),Z2652,Z2652⟩,(R (R Z4806 u76 76) u91 91)⟩,⟨⟨(R u74 Z679 74),(R Z5701 u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1758,(R Z6554 u28 28),Z1758,Z1758⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4993 u43 43) u107 107)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1937,(R Z6845 u28 28),Z1937,Z1937⟩,Z3351,(R (R Z5383 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5503 u91 91) u117 117),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1210,Z6178,Z1210,Z1210⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z7612,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,(R Z4319 u91 91)⟩,⟨⟨(R u1 Z398 1),(R (R Z5623 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6396 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2672,Z7822,Z2672,Z2672⟩,(R Z4838 u76 76)⟩,⟨⟨(R u71 Z733 71),Z5750,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),(R Z6610 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2956 121),(R (R Z5208 u91 91) u93 93)⟩,⟨⟨Z943,Z5866,Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z6867 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3388,(R (R (R Z5423 u91 91) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5520 u93 93) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1239 57),Z6232,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7743 u28 28) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R Z4551 u127 127)⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z5646 u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u65 Z1689 65),Z6436,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2813 126),(R (R (R (R Z4868 u43 43) u76 76) u107 107) u109 109)⟩,⟨⟨Z775,(R Z5788 u127 127),Z775,Z775⟩,⟨Z1831,Z6664,Z1831,Z1831⟩,(R u57 Z3022 57),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5976,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2052,(R Z7217 u28 28),Z2052,Z2052⟩,Z3489,(R (R Z5439 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5466 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1118,(R Z6022 u116 116),Z1118,Z1118⟩,⟨Z2256,(R Z7449 u28 28),Z2256,Z2256⟩,Z3647⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1431 84),Z6308,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2608 u116 116),Z7775,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4769 u76 76) u91 91)⟩,⟨⟨Z615,(R (R Z5678 u43 43) u107 107),Z615,Z615⟩,⟨Z1740,(R Z6528 u116 116),Z1740,Z1740⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4903 u76 76) u127 127)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5810 u43 43) u107 107) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,(R Z6777 u116 116),Z1885,Z1885⟩,Z3231,Z5347⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5488 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z6074,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7588 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3800⟩,⟨⟨(R u7 Z340 7),(R (R Z5589 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1564,Z6360,Z1564,Z1564⟩,⟨Z2658,Z7799,Z2658,Z2658⟩,(R (R Z4811 u76 76) u91 91)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5705,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1762,(R Z6566 u28 28),Z1762,Z1762⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z5026 u43 43) u107 107)⟩,⟨⟨(R u84 Z901 84),Z5850,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1960,Z6849,Z1960,Z1960⟩,Z3357,(R (R Z5387 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5507 u91 91) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1219 84),(R Z6194 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7692 u28 28) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5627 u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1637,(R Z6410 u28 28),Z1637,Z1637⟩,⟨Z2680,(R Z7834 u104 104),Z2680,Z2680⟩,(R Z4844 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5755 u43 43) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z6628,Z1819,Z1819⟩,(R u121 Z2960 121),(R (R Z5218 u91 91) u117 117)⟩,⟨⟨(R u84 Z997 84),(R (R Z5870 u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),(R Z6875 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427,(R (R (R Z5427 u91 91) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5534 u93 93) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1253 57),Z6252,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2512 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z4607 u43 43) u107 107) u117 117)⟩,⟨⟨Z514,(R Z5651 u127 127),Z514,Z514⟩,⟨(R u65 Z1698 65),(R Z6444 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2821 u117 117),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117)⟩,⟨⟨Z782,(R (R (R Z5794 u43 43) u107 107) u109 109),Z782,Z782⟩,⟨Z1835,(R Z6674 u104 104),Z1835,Z1835⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z5299 u117 117)⟩,⟨⟨(R (R u85 (R Z1070 u69 69) 85) u93 93),Z5988,(R (R u85 (R Z1070 u69 69) 85) u93 93),(R (R u85 (R Z1070 u69 69) 85) u93 93)⟩,⟨Z2056,(R Z7253 u28 28),Z2056,Z2056⟩,Z3503,(R Z5444 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5473 u43 43) u91 91) u107 107) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),Z6034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2260,Z7453,Z2260,Z2260⟩,Z3689⟩,⟨⟨(R u71 Z328 71),(R Z5575 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6316,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2613,(R Z7780 u116 116),Z2613,Z2613⟩,(R (R (R Z4790 u43 43) u76 76) u107 107)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z5693,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1746,(R Z6536 u28 28),Z1746,Z1746⟩,(R Z2876 u127 127),(R Z4960 u91 91)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5815 u43 43) u107 107) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6791 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3317,(R (R Z5354 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5493 u91 91) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R Z6084 u104 104),Z1182,Z1182⟩,⟨Z2313,(R (R Z7592 u28 28) u104 104),Z2313,Z2313⟩,Z3866⟩,⟨⟨(R u7 Z344 7),Z5606,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1569,Z6374,Z1569,Z1569⟩,⟨(R Z2662 u116 116),(R Z7808 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5717 u43 43) u107 107) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),Z6580,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2947 57),(R Z5041 u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z5856 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6856,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3375,Z5398⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5511 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1223,Z6208,Z1223,Z1223⟩,⟨Z2461,(R Z7734 u28 28),Z2461,Z2461⟩,(R Z4409 u93 93)⟩,⟨⟨(R u74 Z473 74),Z5632,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6418,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2692 u20 20),(R (R Z7844 u104 104) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4848 u76 76) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5759 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,Z6638,Z1823,Z1823⟩,(R u121 Z2964 121),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u84 Z1002 84),Z5956,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2021 71),(R Z6961 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3445,(R Z5431 u91 91)⟩⟩,⟨⟨⟨Z268,(R (R Z5541 u93 93) u127 127),Z268,Z268⟩,⟨(R (R Z1282 u91 91) u93 93),Z6268,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u121 Z2542 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4679 u117 117)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5661,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1704 65),(R Z6496 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2828,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨Z794,(R (R (R Z5798 u43 43) u107 107) u117 117),Z794,Z794⟩,⟨Z1846,(R Z6686 u104 104),Z1846,Z1846⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R (R (R u85 (R Z1075 u69 69) 85) u93 93) u117 117),Z5996,(R (R (R u85 (R Z1075 u69 69) 85) u93 93) u117 117),(R (R (R u85 (R Z1075 u69 69) 85) u93 93) u117 117)⟩,⟨Z2136,Z7257,Z2136,Z2136⟩,Z3547,(R Z5448 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),Z6048,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2279,(R Z7469 u104 104),Z2279,Z2279⟩,Z3696⟩,⟨⟨(R u71 Z332 71),(R (R Z5580 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R Z6332 u104 104),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2626,(R (R Z7789 u104 104) u116 116),Z2626,Z2626⟩,(R (R Z4800 u76 76) u91 91)⟩,⟨⟨Z654,(R Z5697 u127 127),Z654,Z654⟩,⟨Z1753,(R Z6546 u28 28),Z1753,Z1753⟩,Z2885,(R Z4977 u93 93)⟩,⟨⟨Z864,(R Z5829 u109 109),Z864,Z864⟩,⟨Z1924,(R Z6841 u28 28),Z1924,Z1924⟩,Z3322,Z5367⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5499 u91 91) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1205 u20 20),Z6170,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2404,(R Z7596 u28 28),Z2404,Z2404⟩,(R Z4239 u117 117)⟩,⟨⟨(R u71 Z365 71),(R Z5616 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6384 u104 104),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2667,(R Z7815 u116 116),Z2667,Z2667⟩,(R Z4832 u76 76)⟩,⟨⟨(R u7 Z720 7),Z5736,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R Z6596 u116 116),Z1794,Z1794⟩,(R u121 Z2951 121),(R Z5052 u117 117)⟩,⟨⟨(R Z938 u20 20),(R Z5861 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),Z6860,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3382,Z5415⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5515 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1227 84),Z6218,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2487,(R (R Z7739 u28 28) u116 116),Z2487,Z2487⟩,(R (R Z4519 u43 43) u107 107)⟩,⟨⟨(R u74 Z485 74),(R Z5642 u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1659,Z6428,Z1659,Z1659⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R Z7852 u116 116),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,(R (R (R Z4859 u43 43) u76 76) u107 107)⟩,⟨⟨Z764,(R Z5778 u127 127),Z764,Z764⟩,⟨Z1827,Z6650,Z1827,Z1827⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R u84 Z1010 84),Z5968,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2041,(R (R Z6996 u28 28) u104 104),Z2041,Z2041⟩,Z3471,(R (R Z5435 u91 91) u109 109)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5553 u43 43) u93 93) u107 107),Z293,Z293⟩,⟨(R u74 Z1317 74),Z6284,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2560,(R (R Z7764 u28 28) u116 116),Z2560,Z2560⟩,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨Z551,Z5670,Z551,Z551⟩,⟨Z1723,Z6508,Z1723,Z1723⟩,Z2832,(R Z4886 u76 76)⟩,⟨⟨Z804,(R (R Z5802 u43 43) u107 107),Z804,Z804⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6704 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z5318 u43 43) u91 91) u107 107)⟩,⟨⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),Z6006,(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R Z7357 u28 28) u104 104),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3613,(R Z5454 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23448 ok23448)
