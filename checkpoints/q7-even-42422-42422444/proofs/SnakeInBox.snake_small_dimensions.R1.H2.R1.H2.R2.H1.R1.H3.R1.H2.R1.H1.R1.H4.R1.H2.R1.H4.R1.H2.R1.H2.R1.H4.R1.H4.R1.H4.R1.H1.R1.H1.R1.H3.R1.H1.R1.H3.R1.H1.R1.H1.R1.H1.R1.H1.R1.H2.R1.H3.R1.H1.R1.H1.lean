import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035944469373550603) (lf 8781532989073698357310) (lf 90117)) (node (lf 53328528777241) (lf 98962489540660) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 1103458883646619656) (lf 14161584323) (lf 14161584323)) (node (lf 7449960551) (lf 7231844327605877866504) (lf 7449960551) (lf 7449960551))) (node (node (lf 24740152582149) (lf 7527136356769936703512) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416508069) (lf 119860458373196) (lf 12416508069) (lf 12416508069)) (node (lf 119860593524939) (lf 1130507970007253012) (lf 119860593524939) (lf 119860593524939)) (node (lf 141303956054201) (lf 666609715362562060) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1116994970223198266) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070630109332) (lf 1130507971080994852) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162395) (lf 747678906701889556) (lf 3162395) (lf 3162395))) (node (node (lf 101715094462601) (lf 7527136367765052981292) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 131948912394312) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 138001460822078) (lf 15504007363) (lf 15504007363)) (node (lf 83571944194072) (lf 101165808025632) (lf 83571944194072) (lf 83571944194072)))) (node (node (node (lf 1204359) (lf 1117018060974129252) (lf 111057654333510) (lf 1204359)) (node (lf 864779649745649816) (lf 9150539922645040398388) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926681079912863791333380) (lf 1103486371437723656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584153648) (lf 747672311913824264) (lf 7584153648) (lf 7584153648))) (node (node (lf 918828892453732493) (lf 7822338305145354944536) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 25841543503907) (lf 14630600794) (lf 25841543503907) (lf 25841543503907)) (node (lf 13758931085) (lf 1130507970141470742) (lf 13758931085) (lf 13758931085)) (node (lf 7986733119) (lf 909804095509053452) (lf 7986733119) (lf 7986733119))) (node (node (lf 117108525670547) (lf 85769021095964) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446929) (lf 9150539929242110165056) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287332425) (lf 1130522264866586662) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 999880488116797460) (lf 3326247) (lf 3326247))) (node (node (lf 7969822190145161576584) (lf 8043735273822407524396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34088820228122) (lf 8412697198885266473044) (lf 34088820228122) (lf 34088820228122)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (node (lf 1116987274648551468) (lf 855785095410728998) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 4630814725) (lf 94568200896536) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 1080962874132480052) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1130485979237498892) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056437) (lf 7231979435594699227144) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 83569998037016) (lf 1433735) (lf 1433735)) (node (lf 102266259726498) (lf 16643981418) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040845519) (lf 138000520839194) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 792710507210866700) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957683957892) (lf 85769021292572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460881) (lf 1035933474525855808) (lf 12953460881) (lf 12953460881)) (node (lf 136354006204568) (lf 1130534359763107882) (lf 136354006204568) (lf 136354006204568)) (node (lf 3227973) (lf 972878684648833046) (lf 3227973) (lf 3227973))) (node (node (lf 17594132414484) (lf 9150611975841031946284) (lf 17594132414484) (lf 17594132414484)) (node (lf 105565935583390) (lf 1117009263874359380) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731273498697) (lf 6051162634893771505672) (lf 57731273498697) (lf 57731273498697)) (node (lf 786443) (lf 792726999885283370) (lf 786443) (lf 786443)))) (node (node (node (lf 1122439) (lf 8855247886883911794712) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 119859653066816) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1130514566540247052) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 7969903241739952013320) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 98966515908636) (lf 1187981) (lf 1187981)) (node (lf 792728653582860428) (lf 954865382027067450) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 138001058627616) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 675621314945531924) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 105564659515436) (lf 18143619768329) (lf 18143619768329)) (node (lf 837768498751226002) (lf 119853210615880) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12913153249393756454942) (lf 16443179078) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3318163) (lf 118759604551706) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 136351522422836) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1080989262411497568) (lf 106115288670369) (lf 106115288670369)) (node (lf 60480320978986) (lf 7453151213295266594824) (lf 60480320978986) (lf 60480320978986)) (node (lf 1080969471201902599) (lf 972881985465417790) (lf 1080969471201902599) (lf 1080969471201902599))))) (node (node (node (node (lf 548871) (lf 1035947770123173978) (lf 909831585313407038) (lf 548871)) (node (lf 87045020344130017658339344) (lf 1116991671688036404) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1017928978064244931) (lf 1103464381204840456) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 132507192058031) (lf 720650714149552136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017446539126980612) (lf 864774698452910104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 131955086458956) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 1130525562193559572) (lf 42336231399437) (lf 42336231399437)) (node (lf 1121531563521802424) (lf 666609717644263436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004465171) (lf 837755299711893532) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 981890277923422272) (lf 11745452199) (lf 11745452199)) (node (lf 14564352151) (lf 134701181108260) (lf 14564352151) (lf 14564352151)) (node (lf 3293467) (lf 765693307493105684) (lf 3293467) (lf 3293467))) (node (node (lf 101715631349909) (lf 864785693569187884) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614280857) (lf 9150539935839179931724) (lf 136901614280857) (lf 136901614280857)) (node (lf 57731139018789) (lf 1103500669115629636) (lf 57731139018789) (lf 57731139018789)) (node (lf 1080947482513244184) (lf 87967910117408) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1597587) (lf 1117019160485757030) (lf 972888577166475338) (lf 1597587)) (node (lf 1335331) (lf 8855419039062914973748) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 134699301781512) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175194289) (lf 765686708141637640) (lf 16175194289) (lf 16175194289))) (node (node (lf 385041) (lf 8043735262827291246616) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 15435874400) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 137998776188950) (lf 1695823) (lf 1695823)) (node (lf 7919616062) (lf 828750301761896460) (lf 7919616062) (lf 7919616062))) (node (node (lf 117108525703317) (lf 9150503880653881835548) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124835161333678096) (lf 981890278997311552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972287513) (lf 1103512761730449446) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260715) (lf 720658408449245206) (lf 3260715) (lf 3260715))) (node (node (lf 50031738724379) (lf 981879283209945132) (lf 50031738724379) (lf 50031738724379)) (node (lf 137451705688242) (lf 1026937269984690260) (lf 137451705688242) (lf 137451705688242)) (node (lf 56631493189671) (lf 1103503968992739416) (lf 56631493189671) (lf 56631493189671)) (node (lf 918833285130780683) (lf 972878685722574886) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 13221568645) (lf 774702705234247704) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 12482838586) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106405347334) (lf 1130493675819008012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2056439) (lf 855758702970912776) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 1026904285038542872) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 8043645209526441345082) (lf 24741897609229) (lf 24741897609229)) (node (lf 13826097296) (lf 16844898330) (lf 13826097296) (lf 13826097296)) (node (lf 3350935) (lf 8191210129628363997196) (lf 3350935) (lf 3350935))) (node (node (lf 10256524826167014998022) (lf 1026906484061798428) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855301943827497320592) (lf 9150666030031676768320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083914) (lf 1130511270421233712) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227975) (lf 972859988790263830) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 1116987273641803820) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1080983764853325914) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 7231754255613330292744) (lf 66528037642341) (lf 66528037642341)) (node (lf 16643981323) (lf 7231979454286396899370) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 9739988966106397196292) (lf 10201137176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 12885770304) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1130534357749841932) (lf 58829979639883) (lf 58829979639883)) (node (lf 991351) (lf 8781623031379431981064) (lf 991351) (lf 991351))) (node (node (lf 11879587985) (lf 810733701947621404) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 8412697184591615311930) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369429) (lf 1130514567882424352) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 81368558288916) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233365) (lf 11543511084) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557179412) (lf 1117012562409111624) (lf 3557179412) (lf 3557179412)) (node (lf 53332690018337) (lf 134704671424600) (lf 53332690018337) (lf 53332690018337)) (node (lf 3285391) (lf 828753601639006240) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 9150422829054728552500) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 136347495776352) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175177933) (lf 6124994647185017716744) (lf 16175177933) (lf 16175177933)) (node (lf 116553870278663) (lf 972885284000301124) (lf 116553870278663) (lf 116553870278663))))) (node (node (node (node (lf 286739) (lf 126452897726560) (lf 909834881834991684) (lf 286739)) (node (lf 106113677910173) (lf 8855355988668131672116) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042021443) (lf 1130491476527284232) (lf 55531042021443) (lf 55531042021443)) (node (lf 131957436039342) (lf 7969732104954111623176) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112711552868493) (lf 954846689523990552) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589961) (lf 125358553464916) (lf 12416589961) (lf 12416589961)) (node (lf 5167939596) (lf 137998775828502) (lf 5167939596) (lf 5167939596)) (node (lf 2105595) (lf 6493929530858903093260) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 8043645193033766928412) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 1116998268757803072) (lf 16040452263) (lf 16040452263)) (node (lf 16577716375) (lf 1130500274633703462) (lf 16577716375) (lf 16577716375)) (node (lf 3277089) (lf 972878684514615316) (lf 3277089) (lf 3277089))) (node (node (lf 119309428007061) (lf 954857684640268332) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622809) (lf 1117004865827766348) (lf 16711622809) (lf 16711622809)) (node (lf 57181383196708) (lf 1130534361507938372) (lf 57181383196708) (lf 57181383196708)) (node (lf 1026906486007955484) (lf 765702103586127908) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 872488965) (lf 1117024657037197323) (lf 872488965) (lf 872488965)) (node (lf 3422904355) (lf 98963160825908) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182341) (lf 1103500665089097736) (lf 125908377182341) (lf 125908377182341)) (node (lf 974947) (lf 7969786148149640167432) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 954846691000483864) (lf 647199) (lf 647199)) (node (lf 90068884532267569981440010) (lf 126459138850916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 1130525562327777302) (lf 6375989319) (lf 6375989319)) (node (lf 17248952513) (lf 8191075021639542636556) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516339626117) (lf 8855392004271011168284) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460911) (lf 1035933474257371200) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 138001058709546) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 6493992586751244533782) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 8855419034664868462636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 1117009263874277460) (lf 35738356244527) (lf 35738356244527)) (node (lf 135255904018658) (lf 138003608305758) (lf 135255904018658) (lf 135255904018658)) (node (lf 98963160465419) (lf 855775193363628070) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 11074183301) (lf 9150359763266782461976) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 12483035194) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 1103478675124649996) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 7969876220142187741192) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 9150620972045170425880) (lf 2214731789) (lf 2214731789)) (node (lf 24741830492172) (lf 9150449853951027707962) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728595) (lf 138003608223770) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 972854491232124940) (lf 3260681) (lf 3260681))) (node (node (lf 10268893331) (lf 8855473069064303984668) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 112157300195400) (lf 3557187603) (lf 3557187603)) (node (lf 137453853434066) (lf 1103500667773452336) (lf 137453853434066) (lf 137453853434066)) (node (lf 3162443) (lf 101165807435802) (lf 3162443) (lf 3162443))) (node (node (lf 10537304204) (lf 112162266251316) (lf 10537304204) (lf 10537304204)) (node (lf 35738289045536) (lf 9150612001129799385178) (lf 35738289045536) (lf 35738289045536)) (node (lf 13282196226605860044900) (lf 630578721601978376) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 102261695397899) (lf 972878686393663536) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 9740205143287027277830) (lf 10201333784) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 14630469704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 1103472078591655956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040055) (lf 5903624713299868942348) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 9150566947541339553850) (lf 4228259887) (lf 4228259887)) (node (lf 48384216547348) (lf 137999447556128) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227925) (lf 7231844334202947633172) (lf 3227925) (lf 3227925))) (node (node (lf 396334361072533512) (lf 136350985551916) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 99517816152213) (lf 136347495694408) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510280736) (lf 16845832296) (lf 6510280736) (lf 6510280736)) (node (lf 3219847) (lf 828759099197227040) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 864790090944610356) (lf 12819095703) (lf 12819095703)) (node (lf 1153027619828400288) (lf 9150621013826612281444) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906480301) (lf 675614715594063880) (lf 15906480301) (lf 15906480301)) (node (lf 9060565064) (lf 130854232637510) (lf 9060565064) (lf 9060565064))))) (node (node (node (node (lf 1106053) (lf 1035953267681312868) (lf 1071964470836248644) (lf 1106053)) (node (lf 106113677893777) (lf 8412670159695316156468) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 1103478674856214536) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856913457) (lf 7231871349203642138632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552966797) (lf 1035911484024619032) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166211170440) (lf 136353669906516) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871749) (lf 1130496975025029142) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007277) (lf 101164465209356) (lf 2007277) (lf 2007277))) (node (node (lf 86321931657363) (lf 8855301932278463594524) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622125) (lf 9150503900445091135552) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254427451542) (lf 1130511269750145062) (lf 135254427451542) (lf 135254427451542)) (node (lf 3211559) (lf 882786897804951572) (lf 3211559) (lf 3211559))) (node (node (lf 119309428007049) (lf 1080958476085690412) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820260004) (lf 16442523718) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1116978477548142603) (lf 828755801064947750) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1409392645) (lf 8412417942723020161048) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 8855464075059188760628) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 137997836943368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811059) (lf 101164197134344) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 8486484142194890063896) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 15435907174) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1827023) (lf 137999446966298) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 747674508655378444) (lf 3195139) (lf 3195139))) (node (node (lf 6641530511650192507012) (lf 8486484144393913319452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 8486529200181396406336) (lf 16174686381) (lf 16174686381)) (node (lf 16711885013) (lf 1130514568553513002) (lf 16711885013) (lf 16711885013)) (node (lf 3309887) (lf 6494019608349008805910) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236565) (lf 94565114314796) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405487) (lf 1035944469642133588) (lf 106115691405487) (lf 106115691405487)) (node (lf 135255904018598) (lf 5460866824533992112136) (lf 135255904018598) (lf 135255904018598)) (node (lf 12482723851) (lf 972868784883286054) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 73735) (lf 8043591147639215128600) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 131953878499386) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 1130507969470382092) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859763) (lf 972852292208869384) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 774704902646890524) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 102261695512634) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1130494776672829472) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 6493929535256949604372) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 8043591158634331406380) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 1026937269984591944) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 138000521297968) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 999887084514967578) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 1117012562409242714) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076801099) (lf 6493920521460625080328) (lf 61030076801099) (lf 61030076801099)) (node (lf 105562176553024) (lf 972874282441424944) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 221195) (lf 131951596797976) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 868424) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121139304) (lf 6493920523659648335884) (lf 8121139304) (lf 8121139304))) (node (node (lf 5570256915) (lf 10469769244) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 8855464078357723643962) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 1130496975964553252) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227927) (lf 720657311219318804) (lf 3227927) (lf 3227927))) (node (node (lf 119307280507029) (lf 8486340038001930223660) (lf 119307280507029) (lf 119307280507029)) (node (lf 9002839869819446395028) (lf 1117018059967332424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7181492323) (lf 138001460543550) (lf 7181492323) (lf 7181492323)) (node (lf 864774700399067160) (lf 882806692772347936) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 1318945) (lf 9150449850652492824628) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1080990361923174502) (lf 5033746499) (lf 5033746499)) (node (lf 7584211051) (lf 74771488522248) (lf 7584211051) (lf 7584211051)) (node (lf 112157300195339) (lf 118759604682840) (lf 112157300195339) (lf 112157300195339)))))) (node (node (node (node (node (lf 155653) (lf 1117009264881107028) (lf 972881979022819390) (lf 155653)) (node (lf 53330676293661) (lf 1035926877187407924) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 7449960527) (lf 720650711867850760) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 7822284261949826400280) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 13690994764) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 1103489670777962516) (lf 119860459299010) (lf 119860459299010)) (node (lf 1153058410315284696) (lf 7453151215494289850380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161207443) (lf 837755297430192156) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 9150666026733141884986) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 134701180829732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 747678908983590932) (lf 3195163) (lf 3195163))) (node (node (lf 119307280507017) (lf 7822284272944942678060) (lf 119307280507017) (lf 119307280507017)) (node (lf 136902151184565) (lf 136347495776328) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 1130534361105285182) (lf 15504007331) (lf 15504007331)) (node (lf 1026904286984699928) (lf 7969849211738563002400) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1335431) (lf 1117018059967332363) (lf 999917870841004102) (lf 1335431)) (node (lf 864779649745649808) (lf 981883681256456244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926681115941660810297348) (lf 1130507969201946632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194349) (lf 8781397851398063046664) (lf 16175194349) (lf 16175194349))) (node (node (lf 918828892453707908) (lf 918817893310365720) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 32438747504683) (lf 131956025983066) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480269) (lf 1103489670912180246) (lf 15906480269) (lf 15906480269)) (node (lf 7449862207) (lf 999876089398640652) (lf 7449862207) (lf 7449862207))) (node (node (lf 117110136283283) (lf 1080949679992668188) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 981890278326222912) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 1130525563401519142) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 1071938082557460500) (lf 3162411) (lf 3162411))) (node (node (lf 7969822190145161560200) (lf 954857685445673004) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 32438948806682) (lf 981901274113589332) (lf 32438948806682) (lf 32438948806682)) (node (lf 61029942616135) (lf 134703731245130) (lf 61029942616135) (lf 61029942616135)) (node (lf 1116987273641295883) (lf 882806693175001126) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 9463472261) (lf 7084324427007554584600) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1116991671688314932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027628456416746422278) (lf 137998104739852) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2007267) (lf 855758700689211400) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 1080947480969609240) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (node (lf 16174932173) (lf 16845832218) (lf 16174932173) (lf 16174932173)) (node (lf 3285391) (lf 101164465569804) (lf 3285391) (lf 3285391))) (node (node (lf 7822230220957885309060) (lf 1080949679992864796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 8855473088855513284672) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 134702523875376) (lf 1794139) (lf 1794139)) (node (lf 3342661) (lf 101165136936982) (lf 3342661) (lf 3342661))) (node (node (lf 17594132414476) (lf 1035922479409578028) (lf 17594132414476) (lf 17594132414476)) (node (lf 864796144299262110) (lf 9150666041026793046100) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66528037642343) (lf 6124949611188743929864) (lf 66528037642343) (lf 66528037642343)) (node (lf 1106026) (lf 972878685991010346) (lf 1106026) (lf 1106026)))) (node (node (node (lf 1237127) (lf 9150395792063801491480) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 12885688384) (lf 15369281669) (lf 15369281669)) (node (lf 58829174317131) (lf 1130525561656688652) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007253) (lf 909801898499457032) (lf 2007253) (lf 2007253))) (node (node (lf 10805715081) (lf 810733699665920028) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 8412670162993851039802) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 1130507970812559392) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 101165002080276) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233367) (lf 11543314476) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 1035947767908483144) (lf 1482805) (lf 1482805)) (node (lf 14967070927) (lf 16845832262) (lf 14967070927) (lf 14967070927)) (node (lf 3228009) (lf 828752502127362080) (lf 3228009) (lf 3228009))) (node (node (lf 6375596059) (lf 7084387492795500675124) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 1117018059967332448) (lf 141300197695665) (lf 141300197695665)) (node (lf 60480320782378) (lf 7969660047360073564168) (lf 60480320782378) (lf 60480320782378)) (node (lf 1080969471201902603) (lf 104465953521726) (lf 1080969471201902603) (lf 1080969471201902603))))) (node (node (node (node (lf 155659) (lf 1035947767908483083) (lf 972881980096708670) (lf 155659)) (node (lf 87046200935750735069642768) (lf 7822338320538517733428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 131957436235982) (lf 6272631650169745866760) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000834017453136398098442) (lf 8855301930079440338968) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589989) (lf 136353133035596) (lf 12416589989) (lf 12416589989)) (node (lf 5167988804) (lf 134700107366420) (lf 5167988804) (lf 5167988804)) (node (lf 1153058410180837560) (lf 8781316788803793485836) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 29139004497941) (lf 9150422815860589019164) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 105559559307328) (lf 12819226795) (lf 12819226795)) (node (lf 16577716441) (lf 137999715991588) (lf 16577716441) (lf 16577716441)) (node (lf 3326235) (lf 792714902975676436) (lf 3326235) (lf 3326235))) (node (node (lf 119307817394325) (lf 8855301941074556616748) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953526425) (lf 8855419052257054507084) (lf 12953526425) (lf 12953526425)) (node (lf 57181383442500) (lf 1130525565414785092) (lf 57181383442500) (lf 57181383442500)) (node (lf 1116976279532273688) (lf 1071944679627227168) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1597603) (lf 1117019159478976523) (lf 999917871512141912) (lf 1597603)) (node (lf 2617548835) (lf 9150566944242804670516) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 137997836664840) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177905) (lf 765686710423339016) (lf 16175177905) (lf 16175177905))) (node (node (lf 647185) (lf 954846690329395224) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 868448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1130514567211335702) (lf 5302214727) (lf 5302214727)) (node (lf 7382745150) (lf 7010483400919983849484) (lf 7382745150) (lf 7382745150))) (node (node (lf 99516071190661) (lf 8412670146501176623132) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333661712) (lf 8855419045659984740416) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426865689) (lf 1130534359494672422) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 7969714098252183502870) (lf 3309867) (lf 3309867))) (node (node (lf 50031738740763) (lf 8412697176895033917484) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451705688234) (lf 1035944469373648980) (lf 137451705688234) (lf 137451705688234)) (node (lf 61029808136231) (lf 134704670769240) (lf 61029808136231) (lf 61029808136231)) (node (lf 981883680853491723) (lf 999900283486847014) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 10000375941) (lf 8412490000317058220056) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 112162668904506) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736546106338197510) (lf 1130494775330652172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023651) (lf 8781505937789120135176) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354318982) (lf 8855464059666025971736) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055082509) (lf 864793389479493690) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955221430416) (lf 134703730999322) (lf 131955221430416) (lf 131955221430416)) (node (lf 3178761) (lf 855760901994168332) (lf 3178761) (lf 3178761))) (node (node (lf 1252017190694215698) (lf 8855464061865049227292) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1466419) (lf 954875276826345544) (lf 1466419) (lf 1466419)) (node (lf 51683154083866) (lf 134701986136112) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260743) (lf 82470351978518) (lf 3260743) (lf 3260743))) (node (node (lf 87971467526284) (lf 9150666019036560490540) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356162593) (lf 1117012562409160794) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454227529) (lf 630578719320277000) (lf 62129454227529) (lf 62129454227529)) (node (lf 102263641669690) (lf 855777394668585002) (lf 102263641669690) (lf 102263641669690)))) (node (node (node (lf 79791760533807327459983364) (lf 112160387203096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 136352327729216) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 1130485979774369812) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147495) (lf 1071931485487693832) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319057) (lf 8855247889082935050268) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 8486484160886587736122) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1103500666699710496) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 6493974571253223391252) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 126455380754476) (lf 48929945329673) (lf 48929945329673)) (node (lf 29140413874196) (lf 125351037239368) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510329944) (lf 134705074077790) (lf 6510329944) (lf 6510329944)) (node (lf 3309935) (lf 747685503771656224) (lf 3309935) (lf 3309935))) (node (node (lf 10805829783) (lf 864790089333997620) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119024) (lf 1117024657037197408) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175177901) (lf 6493929528659879837704) (lf 16175177901) (lf 16175177901)) (node (lf 116557292929096) (lf 107764488405060) (lf 116557292929096) (lf 116557292929096))))) (node (node (node (node (lf 548883) (lf 126450683084811) (lf 972885277557702724) (lf 548883)) (node (lf 106113677910169) (lf 9150503893848021368884) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734412161093) (lf 1130493675550572552) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080995317645164718) (lf 738665112659066888) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293049477) (lf 981868287690866712) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 126458065109076) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980293) (lf 1130491477466808342) (lf 13758980293) (lf 13758980293)) (node (lf 2056429) (lf 675616914617319436) (lf 2056429) (lf 2056429))) (node (node (lf 83417800140907063963435012) (lf 8412580074508629049372) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 8043699256020504772672) (lf 16040583343) (lf 16040583343)) (node (lf 135254830153938) (lf 134702523793446) (lf 135254830153938) (lf 135254830153938)) (node (lf 3178789) (lf 101165002719252) (lf 3178789) (lf 3178789))) (node (node (lf 101715631349897) (lf 981879282807144492) (lf 101715631349897) (lf 101715631349897)) (node (lf 1116998273120764056) (lf 8486529206778466173004) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 125909316706469) (lf 138002265882694) (lf 125909316706469) (lf 125909316706469)) (node (lf 1035913685262712860) (lf 792723701350400036) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (node (lf 6644129827) (lf 1080962874132398132) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276964839618) (lf 1130522262853320712) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 974931) (lf 792708308187611144) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 8855392002071987912728) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 15301689444) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 134700241584150) (lf 7449731143) (lf 7449731143)) (node (lf 141303889133760) (lf 720652913172807692) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 117108525670533) (lf 9150539909450900865052) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686383) (lf 105560230592576) (lf 16174686383) (lf 16174686383)) (node (lf 66526426767385) (lf 1130507971483648042) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260721) (lf 828753600967917590) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897477251082) (lf 9150566939844758159404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 1026937270387376212) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846502) (lf 1130534363252768862) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116991672695062580) (lf 855775195645329446) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 125356808634426) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 1130500272888872972) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056403) (lf 882780300735184904) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 1080947480969691160) (lf 3288473613) (lf 3288473613)) (node (lf 26391299260428) (lf 954865381221662778) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107603027) (lf 16845176858) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 76972793839628) (lf 3293449) (lf 3293449))) (node (node (lf 10671562903) (lf 1116978477548781596) (lf 10671562903) (lf 10671562903)) (node (lf 3959840803) (lf 1117004865827602504) (lf 3959840803) (lf 3959840803)) (node (lf 137453853434058) (lf 1130522265537675312) (lf 137453853434058) (lf 137453853434058)) (node (lf 3195211) (lf 855771894291628058) (lf 3195211) (lf 3195211))) (node (node (lf 87971467526284) (lf 116560312827956) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362469408) (lf 1035947768177016922) (lf 4362469408) (lf 4362469408)) (node (lf 13282160193960349040712) (lf 666607513386516488) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1080966172666970123) (lf 101166881767472) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 10268844169) (lf 125354526933016) (lf 10268844169) (lf 10268844169)) (node (lf 1324114368157466630) (lf 786504) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291233317385788735498) (lf 1130493676355878932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023655) (lf 6051198665889813790732) (lf 2023655) (lf 2023655))) (node (node (lf 1812111379) (lf 10469572636) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1026922976333529146) (lf 7449485359) (lf 7449485359)) (node (lf 396363501956268052) (lf 1130534359092019232) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3326229) (lf 720657308937617428) (lf 3326229) (lf 3326229))) (node (node (lf 88520954929301) (lf 7084387488397454164012) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 1035953265466703944) (lf 101716973625493) (lf 101716973625493)) (node (lf 1859683) (lf 134706147819630) (lf 1859683) (lf 1859683)) (node (lf 83571943604235) (lf 792721500045443104) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 14966579351) (lf 8486367063997741006900) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 1080989262411546724) (lf 1597507) (lf 1597507)) (node (lf 1080994217999302828) (lf 7969669054559328321544) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 131950455947336) (lf 972888582535184458) (lf 131950455947336) (lf 131950455947336))))) (node (node (node (node (lf 1204357) (lf 1035953265466703883) (lf 909834883848290372) (lf 1204357)) (node (lf 106113677861009) (lf 8486457135990288580660) (lf 106113677861009) (lf 106113677861009)) (node (lf 55530505150469) (lf 1130500272620437512) (lf 55530505150469) (lf 55530505150469)) (node (lf 7584202856) (lf 747672309632122888) (lf 7584202856) (lf 7584202856))) (node (node (lf 774704907479523460) (lf 83569997840408) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101166882275464) (lf 14630518874) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713566560397) (lf 1130500273559961622) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754267570412) (lf 855760899175301132) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 99516071190675) (lf 9150449837458353291292) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605713) (lf 8043735284817523802176) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254830153878) (lf 134701315047462) (lf 135254830153878) (lf 135254830153878)) (node (lf 3227943) (lf 909808493555925012) (lf 3227943) (lf 3227943))) (node (node (lf 6789122479188201341064) (lf 1116987273641525292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 32439015923739) (lf 1117004865827848268) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099004218327990436) (lf 16845176902) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 837764092583575559) (lf 7010528451209908797478) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 2483134469) (lf 8486204919017992585240) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 1035926877456089140) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1130534357481406472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 679987) (lf 972878683709308936) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 981868288764755992) (lf 1433745) (lf 1433745)) (node (lf 95669055742114) (lf 131956831289446) (lf 95669055742114) (lf 95669055742114)) (node (lf 1958095) (lf 137999715434522) (lf 1958095) (lf 1958095)) (node (lf 3219847) (lf 828755799320117260) (lf 3219847) (lf 3219847))) (node (node (lf 7822122132367603810436) (lf 981870487788011548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 1026926275271098432) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368537) (lf 1130522265135022122) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 7010528442413815775254) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1080958476085887020) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405471) (lf 8855473099850629562452) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108016365720846502) (lf 5534653800828964536328) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 12885426187) (lf 91266445000742) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 188423) (lf 810731502253277208) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 136351925076026) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1130511268005314572) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 999873890375745544) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 8486276978811053899804) (lf 9731940489) (lf 9731940489)) (node (lf 130303739125901) (lf 1116994970222919738) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 1130496975696117792) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 828744804740546580) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 810742497369554988) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170899) (lf 116555346772040) (lf 12148170899) (lf 12148170899)) (node (lf 6510338139) (lf 1130534360165761072) (lf 6510338139) (lf 6510338139)) (node (lf 3178841) (lf 87967909806106) (lf 3178841) (lf 3178841))) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 9150666044325327929434) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459)) (node (lf 954868679756480523) (lf 96764003139632) (lf 954868679756480523) (lf 954868679756480523)))) (node (node (node (lf 352267) (lf 136349643374616) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 16107044936) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 1130500273425743892) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121139288) (lf 828743704692031500) (lf 8121139288) (lf 8121139288))) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 9150611983537613340730) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1103478676735262756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 6272631656766815633428) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929289) (lf 837764095804915756) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098977826827436180) (lf 126450951569480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504023779) (lf 1130514569895690302) (lf 15504023779) (lf 15504023779)) (node (lf 83571943997464) (lf 101165807747104) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 53328528793629) (lf 918833285130944564) (lf 53328528793629) (lf 53328528793629)) (node (lf 5570650179) (lf 1117019159479009382) (lf 5570650179) (lf 5570650179)) (node (lf 7584211047) (lf 6125039683181291503624) (lf 7584211047) (lf 7584211047)) (node (lf 1080976068271767563) (lf 130854232637544) (lf 1080976068271767563) (lf 1080976068271767563)))))) (node (node (node (node (node (lf 286725) (lf 1117009263874179083) (lf 104460584534078) (lf 286725)) (node (lf 53328528744465) (lf 98963160629300) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161633475) (lf 1103463281693196296) (lf 14161633475) (lf 14161633475)) (node (lf 110620845065368920025317422) (lf 7453205256490795139080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 80999653353768227677749252) (lf 8043645190834743672856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 125358016593996) (lf 12416589991) (lf 12416589991)) (node (lf 119860593516738) (lf 1103500665894404116) (lf 119860593516738) (lf 119860593516738)) (node (lf 1153058410315284664) (lf 7969660049559096819724) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 945853788350218387) (lf 7527109337371195686940) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12819243183) (lf 918839882200711232) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 1130514568150859812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244315) (lf 6494019607249497178132) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007063) (lf 8043645201829859950636) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622745) (lf 1117024657037197384) (lf 12416622745) (lf 12416622745)) (node (lf 1035953273856082082) (lf 134703328313412) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1035911486239457304) (lf 882793492593016864) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1597575) (lf 126450951569419) (lf 118754235842630) (lf 1597575)) (node (lf 864779649745617040) (lf 8412697181293080428596) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248952559) (lf 6494019600652427411464) (lf 17248952559) (lf 17248952559))) (node (node (lf 139275) (lf 8412634115505134338072) (lf 139275) (lf 139275)) (node (lf 58827026571307) (lf 136354072559706) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 7919747166) (lf 1071933684510310412) (lf 7919747166) (lf 7919747166))) (node (node (lf 86321931657349) (lf 1116978477548503068) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124826914795126800) (lf 8412697187890150195264) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 134701315325990) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 6493974572352735019030) (lf 3195179) (lf 3195179))) (node (node (lf 32437539397651) (lf 954857686116761644) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276715) (lf 8855419056655101018196) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616103) (lf 138002266128458) (lf 61029942616103) (lf 61029942616103)) (node (lf 864790088797028363) (lf 101166210400294) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 10000343173) (lf 774702703623634968) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 9150666023434607001652) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1130491476795719692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007251) (lf 7969849198544423469064) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 1116976278525444120) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 864793387868880954) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915729) (lf 138001460477978) (lf 16174915729) (lf 16174915729)) (node (lf 3293443) (lf 972878683977744396) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 1116978477548699676) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 1080969471202246720) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 138001058758704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 882787995034877974) (lf 3162439) (lf 3162439))) (node (node (lf 15944663597068) (lf 8855473077860397006892) (lf 15944663597068) (lf 15944663597068)) (node (lf 105565935485086) (lf 1026940568519573594) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129454243913) (lf 6272523563778688778248) (lf 62129454243913) (lf 62129454243913)) (node (lf 16107044871) (lf 101166479114282) (lf 16107044871) (lf 16107044871)))) (node (node (node (lf 1368199) (lf 102264782405656) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 125357211287616) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 134699570495500) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007221) (lf 8191327221019652587528) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 8412526031313100505116) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907596) (lf 954865382698156090) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 1130511269347491872) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 855765297221812244) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 116559775957036) (lf 48929945346057) (lf 48929945346057)) (node (lf 29140480991253) (lf 119853881704520) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070879) (lf 134703731900490) (lf 14967070879) (lf 14967070879)) (node (lf 3309929) (lf 738678304516898848) (lf 3309929) (lf 3309929))) (node (node (lf 4228112407) (lf 8412553066105004310580) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 1117019159478976608) (lf 141300197695649) (lf 141300197695649)) (node (lf 58830449360938) (lf 666607518621007880) (lf 58830449360938) (lf 58830449360938)) (node (lf 1116998269764829248) (lf 1071961177267748926) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 286731) (lf 1117012562409111563) (lf 999903577860980798) (lf 286731)) (node (lf 87046201075363972919787536) (lf 918833286473154612) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 42336097181763) (lf 137997836304392) (lf 42336097181763) (lf 42336097181763)) (node (lf 131957436235950) (lf 6493992579054663139336) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293082253) (lf 9150449835259330035736) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 119860995244116) (lf 11879620745) (lf 11879620745)) (node (lf 5167988748) (lf 137998642249748) (lf 5167988748) (lf 5167988748)) (node (lf 2056411) (lf 6051207673089068548108) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 864776895194464284) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 1035933474257174592) (lf 16040452267) (lf 16040452267)) (node (lf 14967054487) (lf 1130534359360454692) (lf 14967054487) (lf 14967054487)) (node (lf 3178785) (lf 792714905257377812) (lf 3178785) (lf 3178785))) (node (node (lf 101715094446217) (lf 9150449846254446313516) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 1035940071327137868) (lf 16711688377) (lf 16711688377)) (node (lf 57181383442468) (lf 134703328591940) (lf 57181383442468) (lf 57181383442468)) (node (lf 10469212171) (lf 828753601907441700) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 873787397950718084) (lf 136347495776267) (lf 1071975465952804952) (lf 873787397950718084)) (node (lf 2885984291) (lf 1026919677798645812) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1103492968507588616) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248952497) (lf 7231916385199915925512) (lf 17248952497) (lf 17248952497))) (node (node (lf 385031) (lf 8412670144302153367576) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 16107044960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1103500666028621846) (lf 6375989323) (lf 6375989323)) (node (lf 17249018097) (lf 7231844329804901122060) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108257235077) (lf 8486457122796149047324) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 9150566950839874437184) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 1103478677137915946) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 720658410730946582) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 8486484153190006341676) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451504287914) (lf 116555346870356) (lf 137451504287914) (lf 137451504287914)) (node (lf 131407143526567) (lf 1103512765085892696) (lf 131407143526567) (lf 131407143526567)) (node (lf 98965106982964) (lf 101166210678822) (lf 98965106982964) (lf 98965106982964)))) (node (node (node (lf 11074117765) (lf 774702705905336344) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 116560715481146) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 1103475376589717516) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 882780298453483528) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 9150611964845915668504) (lf 1187857) (lf 1187857)) (node (lf 26391299309604) (lf 864793390150582330) (lf 26391299309604) (lf 26391299309604)) (node (lf 16107815056) (lf 138002265882650) (lf 16107815056) (lf 16107815056)) (node (lf 3211529) (lf 882782497476739084) (lf 3211529) (lf 3211529))) (node (node (lf 1252017190694215686) (lf 9150611967044938924060) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 3959857203) (lf 112156629106760) (lf 3959857203) (lf 3959857203)) (node (lf 51683154018330) (lf 138000521019440) (lf 51683154018330) (lf 51683154018330)) (node (lf 3293511) (lf 972859989864153110) (lf 3293511) (lf 3293511))) (node (node (lf 10738704532) (lf 105565196386356) (lf 10738704532) (lf 10738704532)) (node (lf 4362584112) (lf 1026940568922259546) (lf 4362584112) (lf 4362584112)) (node (lf 66527500738633) (lf 7453115184498247565320) (lf 66527500738633) (lf 66527500738633)) (node (lf 981886982408585274) (lf 8781505956480817807402) (lf 981886982408585274) (lf 981886982408585274)))) (node (node (node (lf 9740205138888510980100) (lf 116558433779736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 13690830920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 137998641610772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974951) (lf 5534689831825006821388) (lf 974951) (lf 974951))) (node (node (lf 1450129) (lf 9150395794262824747036) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 981886980462428218) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1130525562998865952) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 828750302298767380) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233353) (lf 11543593004) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557064724) (lf 7114326088) (lf 3557064724) (lf 3557064724)) (node (lf 53332622901280) (lf 138003608961118) (lf 53332622901280) (lf 53332622901280)) (node (lf 3252619) (lf 747685506053357600) (lf 3252619) (lf 3252619))) (node (node (lf 12819112095) (lf 7822284277342989189172) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119008) (lf 1035953265735155812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676941) (lf 828744803935240200) (lf 15906676941) (lf 15906676941)) (node (lf 126452897726536) (lf 118759604551750) (lf 126452897726536) (lf 126452897726536))))) (node (node (node (node (lf 548899) (lf 136348502524000) (lf 999906875724578884) (lf 548899)) (node (lf 88521223381137) (lf 8043735278220454035508) (lf 88521223381137) (lf 88521223381137)) (node (lf 55530505183301) (lf 1130494775062216712) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407076245678) (lf 828753600028393480) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 83569326751768) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275492) (lf 14227947604) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906480331) (lf 1130493676490096662) (lf 15906480331) (lf 15906480331)) (node (lf 2105589) (lf 675616916899020812) (lf 2105589) (lf 2105589))) (node (node (lf 83418980732527781374738436) (lf 8486367050803601473564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 918839884214009920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122060287918230) (lf 138001058676774) (lf 122060287918230) (lf 122060287918230)) (node (lf 3195173) (lf 882786895523250196) (lf 3195173) (lf 3195173))) (node (node (lf 119307817394313) (lf 94564443029548) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 130307497435301) (lf 134704670638150) (lf 130307497435301) (lf 130307497435301)) (node (lf 1035913683047514123) (lf 855785095276511268) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 2483101701) (lf 7084252369413516525592) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 1116991671688233012) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 1130525561388253192) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974899) (lf 855785093397463048) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 9150539907251877609496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 738667311682322444) (lf 3162371) (lf 3162371))) (node (node (lf 117110136348821) (lf 981870487116922908) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 1080969471202164800) (lf 132504104607919) (lf 132504104607919)) (node (lf 12691792317210304249880) (lf 1130511270018580522) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309873) (lf 747680006213517334) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 1026915279752134700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592303) (lf 8855464092651374805076) (lf 4362592303) (lf 4362592303)) (node (lf 130857387704486) (lf 134706147213416) (lf 130857387704486) (lf 130857387704486)) (node (lf 1116991671687872523) (lf 882796791127900198) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 13221798021) (lf 810731500642664472) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 134702523580428) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056371) (lf 8781532959386884407304) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 1116976278525526040) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 102261024423994) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 138004682096666) (lf 1745107) (lf 1745107)) (node (lf 3326217) (lf 1071933684510670860) (lf 3326217) (lf 3326217))) (node (node (lf 10671546515) (lf 9150666010240467468316) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 981901273039798344) (lf 3959840787) (lf 3959840787)) (node (lf 137453652033738) (lf 1130525564072607792) (lf 137453652033738) (lf 137453652033738)) (node (lf 3260747) (lf 882793492458504218) (lf 3260747) (lf 3260747))) (node (node (lf 1302559) (lf 119858847760436) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8855473103149164445786) (lf 106115691389105) (lf 106115691389105)) (node (lf 13282196226605860044872) (lf 5903624711100845686792) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1116994970222804999) (lf 855780693203468336) (lf 1116994970222804999) (lf 1116994970222804999)))) (node (node (node (lf 684626317392527492) (lf 126454038577176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1324114368627269638) (lf 15301640264) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 113813212455107) (lf 1130494775867523092) (lf 113813212455107) (lf 113813212455107)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 116558702215196) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 1116994970223116346) (lf 3154468903) (lf 3154468903)) (node (lf 46734747664404) (lf 1130494776941264932) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162391) (lf 7969714097152671875092) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 837764093523214380) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098979476296319140) (lf 125351439925320) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6913040483) (lf 138004682702958) (lf 6913040483) (lf 6913040483)) (node (lf 126452897726475) (lf 792721502327144480) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 14966841503) (lf 864790091615698996) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 1117018059967381604) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 675614717875765256) (lf 1957999) (lf 1957999)) (node (lf 136348502523976) (lf 111063023288394) (lf 136348502523976) (lf 136348502523976))))) (node (node (node (node (lf 1335429) (lf 125351439925259) (lf 972885278631592004) (lf 1335429)) (node (lf 7084274890716363292816) (lf 954862084163272756) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55531042021381) (lf 134702523547656) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129789796400) (lf 7453232278088559411208) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 918820095555379332) (lf 1080947480969412632) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882259080) (lf 125358956118106) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871693) (lf 134702523662358) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986864223) (lf 882782497342177292) (lf 7986864223) (lf 7986864223))) (node (node (lf 117108257235091) (lf 981870486714122268) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446957) (lf 954868681233039424) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254830104726) (lf 137999849930790) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260711) (lf 81370840350740) (lf 3260711) (lf 3260711))) (node (node (lf 7969714099905612644488) (lf 918828888426643500) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34088820293674) (lf 9150666036628746534988) (lf 34088820293674) (lf 34088820293674)) (node (lf 9003074083391570215076) (lf 134706147213382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 981879282806915079) (lf 828759099599880230) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 4630618117) (lf 8855139800492854706200) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 8855473082258443518004) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1103463281961631756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 64877763379250) (lf 101164197412872) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695889) (lf 9150566928849641881624) (lf 1695889) (lf 1695889)) (node (lf 102266259734699) (lf 136354877866086) (lf 102266259734699) (lf 102266259734699)) (node (lf 14966972619) (lf 137999849668634) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 765688909446594572) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957885309074) (lf 8855419025868775440412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 8855464081656258527296) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711884953) (lf 1130525563669954602) (lf 16711884953) (lf 16711884953)) (node (lf 3178821) (lf 855785094336987158) (lf 3178821) (lf 3178821))) (node (node (lf 15944730714125) (lf 1116987273641721900) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 9150621005030519259220) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 62129454243941) (lf 630578716367486984) (lf 62129454243941) (lf 62129454243941)) (node (lf 589831) (lf 972868785957175334) (lf 589831) (lf 589831)))) (node (node (node (lf 319495) (lf 8412526029114077249560) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 12885491776) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 134699570216972) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056518695862450) (lf 74773770584072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 8855211860285916020764) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 918836585679126586) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 1130500274231050272) (lf 1794259) (lf 1794259)) (node (lf 3260685) (lf 675621312663830548) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 9150395803058917769260) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 1080980466318344264) (lf 12550824099) (lf 12550824099)) (node (lf 6510338127) (lf 138001461477438) (lf 6510338127) (lf 6510338127)) (node (lf 3277145) (lf 101166210138138) (lf 3277145) (lf 3277145))) (node (node (lf 6375612447) (lf 12080463924) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 1035953265466703968) (lf 141300197744817) (lf 141300197744817)) (node (lf 58830516477995) (lf 7231790284410349322248) (lf 58830516477995) (lf 58830516477995)) (node (lf 1035933476472012864) (lf 882809992917844030) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 614411) (lf 9150422813661565763608) (lf 614411) (lf 614411)) (node (lf 1035923583015338118) (lf 16643981384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300482) (lf 134702523645972) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121024600) (lf 7010429357724455305228) (lf 8121024600) (lf 8121024600))) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 1035930175990972474) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1130500274499485732) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349911) (lf 9150422824656682041388) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098979476296204436) (lf 1080990361923141704) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15369789635) (lf 1130525565012131902) (lf 15369789635) (lf 15369789635)) (node (lf 954846692946640920) (lf 909828290536620064) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 18143888220177) (lf 954862082686779444) (lf 18143888220177) (lf 18143888220177)) (node (lf 6644392003) (lf 9150666050922397696102) (lf 6644392003) (lf 6644392003)) (node (lf 62129856897103) (lf 6493974564656153624584) (lf 62129856897103) (lf 62129856897103)) (node (lf 1117004865827602443) (lf 882809985267433534) (lf 1117004865827602443) (lf 1117004865827602443)))))) (node (node (node (node (node (lf 548869) (lf 119853210615819) (lf 1071961172301365310) (lf 548869)) (node (lf 53330676293657) (lf 1080962874132201524) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 132507192058063) (lf 7969714090555602108424) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000833945388945089052676) (lf 8412580072309605793816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 126457528238156) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1130522263658627092) (lf 1679437) (lf 1679437)) (node (lf 9445854497302812229816) (lf 8191020978444014092300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 8043618171436002656284) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 954868679756546112) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070629994644) (lf 1130525563267301412) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3277083) (lf 7010528441314304147476) (lf 3277083) (lf 3277083))) (node (node (lf 88520954912905) (lf 8412580083304722071596) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622837) (lf 8486457149184428113996) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 138001863196740) (lf 1876069) (lf 1876069)) (node (lf 1035911484024225803) (lf 882793494874718240) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 1335443) (lf 1080990361923141643) (lf 130849266532422) (lf 1335443)) (node (lf 864779649611399312) (lf 981883681927544884) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125907840311491) (lf 1130511267736879112) (lf 125907840311491) (lf 125907840311491)) (node (lf 141303419363505) (lf 7010528434717234380808) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 253969) (lf 9150503878454858579992) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 15301640288) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 134700241305622) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7919747134) (lf 6493974566855176880140) (lf 7919747134) (lf 7919747134))) (node (node (lf 99516339658901) (lf 8412634117704157593628) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645491191824) (lf 8486484164185122619456) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865737) (lf 137999850209318) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 828750302432985110) (lf 3244331) (lf 3244331))) (node (node (lf 50029725442067) (lf 9150539918246993887276) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078634) (lf 9150566961834990714964) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731273252903) (lf 1130534361910591562) (lf 57731273252903) (lf 57731273252903)) (node (lf 98965106786356) (lf 909828290939273254) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 11074084997) (lf 8043555118842196099096) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 105565599039546) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736542807803314182) (lf 1103472078054785036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007219) (lf 8191210127429340741640) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 8486529178191163850776) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 7527136375461634375738) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107815116) (lf 138001863180314) (lf 16107815116) (lf 16107815116)) (node (lf 3318163) (lf 101164465848332) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 8486529180390187106332) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607889) (lf 1116998268758081600) (lf 132504104607889) (lf 132504104607889)) (node (lf 50033349713947) (lf 1130507971886301232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 882787997316579350) (lf 3211591) (lf 3211591))) (node (node (lf 17594132365324) (lf 1080958476085968940) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015844126878) (lf 119853881753690) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755017) (lf 6493884492663606050824) (lf 66527500755017) (lf 66527500755017)) (node (lf 16643981319) (lf 1071957877793341482) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 126456722931776) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 137998105378828) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023543) (lf 972852293282758664) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 8486313007608072929308) (lf 1187977) (lf 1187977)) (node (lf 1062944631225090188) (lf 9150539925943575281722) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 137999447277600) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 882786895388688404) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 119858310889516) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557179428) (lf 1080983764853276744) (lf 3557179428) (lf 3557179428)) (node (lf 122610177917086) (lf 138002266783818) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342697) (lf 738678306798600224) (lf 3342697) (lf 3342697))) (node (node (lf 6375596055) (lf 837768493851426868) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 131948912394336) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175177957) (lf 5903633718300100444168) (lf 16175177957) (lf 16175177957)) (node (lf 1116998268757737483) (lf 107764488126532) (lf 1116998268757737483) (lf 1116998268757737483))))) (node (node (node (node (lf 548875) (lf 125353386082400) (lf 1071961172301643838) (lf 548875)) (node (lf 88521357631641) (lf 918833287144243252) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505150531) (lf 1103469878763061256) (lf 55530505150531) (lf 55530505150531)) (node (lf 1080995317645164718) (lf 7231862342004387381256) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479126669) (lf 918817891968155672) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416491657) (lf 14227865684) (lf 12416491657) (lf 12416491657)) (node (lf 42336164282380) (lf 1130534358286712852) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056379) (lf 6272568601973985820684) (lf 2056379) (lf 2056379))) (node (node (lf 46732801155093) (lf 7822284264148849655836) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 105560230395968) (lf 12819226791) (lf 12819226791)) (node (lf 16577667223) (lf 1130496976098770982) (lf 16577667223) (lf 16577667223)) (node (lf 3244321) (lf 855785094202769428) (lf 3244321) (lf 3244321))) (node (node (lf 119307280490633) (lf 918828887084433452) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184537) (lf 1080976068271931468) (lf 136902151184537) (lf 136902151184537)) (node (lf 55531914428452) (lf 138001863475268) (lf 55531914428452) (lf 55531914428452)) (node (lf 864776894657298443) (lf 828755800930730020) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1089541) (lf 1117024658043895920) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 1035926877187604532) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1130514566271811592) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153054011731837104) (lf 792708305905909768) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385055) (lf 8486457120597125791768) (lf 385055) (lf 385055)) (node (lf 90068884532267570048622602) (lf 16643981408) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1130522263792844822) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 720652910891106316) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136316053) (lf 954848890023739420) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 1026926274868412480) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287234073) (lf 1130500274902138922) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211569) (lf 6272631657866327261206) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 981879283881033772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1080980466318442580) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 1130534362850115672) (lf 135805726941351) (lf 135805726941351)) (node (lf 1026919677798285323) (lf 1071957877524906022) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 13221601413) (lf 8855211858086892765208) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 119859250413626) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1130496974353940492) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 8855473066865280729112) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309580) (lf 8855301948771138011194) (lf 26391299309580) (lf 26391299309580)) (node (lf 16107798672) (lf 138003205521434) (lf 16107798672) (lf 16107798672)) (node (lf 3227913) (lf 909804095509413900) (lf 3227913) (lf 3227913))) (node (node (lf 1252017190627065862) (lf 1035913683316555804) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187619) (lf 1035940071326974024) (lf 3557187619) (lf 3557187619)) (node (lf 50033282596890) (lf 1130514568956166192) (lf 50033282596890) (lf 50033282596890)) (node (lf 3342663) (lf 1071939182069088278) (lf 3342663) (lf 3342663))) (node (node (lf 10738704524) (lf 12080185396) (lf 10738704524) (lf 10738704524)) (node (lf 4362584096) (lf 8855464095949909688410) (lf 4362584096) (lf 4362584096)) (node (lf 66528037642313) (lf 7969624018563054534664) (lf 66528037642313) (lf 66528037642313)) (node (lf 981886979388424203) (lf 882798992432857130) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 9740205143286557491204) (lf 119856968712216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1324083581831888902) (lf 14227767368) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99740291179273090748661770) (lf 1130491477332590612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 666609712409772044) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 8855419042361449857082) (lf 3288719399) (lf 3288719399)) (node (lf 48384216547396) (lf 134700912672800) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195157) (lf 7010483405318030360596) (lf 3195157) (lf 3195157))) (node (node (lf 396334361072549908) (lf 131952938975276) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 101716973740181) (lf 131948912312392) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510329888) (lf 16443179112) (lf 6510329888) (lf 6510329888)) (node (lf 3187075) (lf 7010528447911373914144) (lf 3187075) (lf 3187075))) (node (node (lf 14966595743) (lf 8043645206227906461748) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231053472) (lf 8855473108646722584676) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906676909) (lf 7231799291609604079624) (lf 15906676909) (lf 15906676909)) (node (lf 126450682888203) (lf 12348883014) (lf 126450682888203) (lf 126450682888203))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495694347) (lf 107759119417412) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 954862083492184116) (lf 106113677893785) (lf 106113677893785)) (node (lf 55531042054213) (lf 1130496974085505032) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974385) (lf 7010510420318724866056) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 1026904284635660312) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768164659336) (lf 131955623329876) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758980237) (lf 1130494776001740822) (lf 13758980237) (lf 13758980237)) (node (lf 2105581) (lf 765688905285713932) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840614172431630340) (lf 864776897476165660) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 8855355995265201438784) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060246) (lf 1130507971215212582) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162407) (lf 8191237155624174780436) (lf 3162407) (lf 3162407))) (node (node (lf 119309428072601) (lf 1035922479140896812) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576115739) (lf 1035940071595622476) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099008066820260036) (lf 138003608223814) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1116978478555529244) (lf 101166076461092) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 4630585349) (lf 702645109585575960) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 1026919678201331764) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 134699302060040) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811091) (lf 882806691161735176) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 981868288093667352) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 136354743648356) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695947) (lf 1130534358420930582) (lf 1695947) (lf 1695947)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 8412697168098940895260) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460909) (lf 1116998268757999680) (lf 12953460909) (lf 12953460909)) (node (lf 12691900403601361141784) (lf 138000118366250) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244351) (lf 747680008495218710) (lf 3244351) (lf 3244351))) (node (node (lf 1286173) (lf 1035922479141093420) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 9150611997831264501844) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135255434215590) (lf 138004682096744) (lf 135255434215590) (lf 135255434215590)) (node (lf 12482723847) (lf 882796793409601574) (lf 12482723847) (lf 12482723847)))) (node (node (node (lf 1105927) (lf 7822230218754297856024) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 12483117114) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 138001058463756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859795) (lf 909801896486158344) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 9150666008041444212760) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 1035930175722291258) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1130493677161185312) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 7822230229749414133804) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550840499) (lf 116554675683400) (lf 12550840499) (lf 12550840499)) (node (lf 1126021967331868874) (lf 134701986414640) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293515) (lf 87965628104730) (lf 3293515) (lf 3293515))) (node (node (lf 2214846491) (lf 12080382004) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1080983764853407834) (lf 106115691389089) (lf 106115691389089)) (node (lf 13282196226605860028488) (lf 6124985639985762959368) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1116994970222805003) (lf 882802290967740464) (lf 1116994970222805003) (lf 1116994970222805003)))) (node (node (node (lf 106507) (lf 10201415704) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 15435874376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 1130496974890811412) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528373178456) (lf 6272559594774731063308) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 3422773267) (lf 119857237147676) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 1026922976736215098) (lf 4228243499) (lf 4228243499)) (node (lf 48384216432660) (lf 1103475378200330276) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211543) (lf 8191075026037589147668) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 8043618180232095678508) (lf 101715094462613) (lf 101715094462613)) (node (lf 1098979476296319124) (lf 1080989262411497544) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (node (lf 702645113813434392) (lf 855785095008075808) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 999903581619609750) (lf 8855301945472603127860) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 720650709317664776) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026932871938015243) (lf 999917876880851032) (lf 1026932871938015243) (lf 1026932871938015243))))) (node (node (node (node (lf 1597573) (lf 1080989262411497483) (lf 1071964470836527172) (lf 1597573)) (node (lf 725166411895472272) (lf 8855392017465150701620) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926090784102505085681668) (lf 138001058430984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584202800) (lf 7969741112153366380552) (lf 7584202800) (lf 7584202800))) (node (node (lf 918828891648401540) (lf 1116976278525247512) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 138001058545686) (lf 15906480325) (lf 15906480325)) (node (lf 7986864191) (lf 76970511777804) (lf 7986864191) (lf 7986864191))) (node (node (lf 99516339626131) (lf 85768350007324) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672337) (lf 8855392024062220468288) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 1130514568285077542) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 909808495569223700) (lf 3309863) (lf 3309863))) (node (node (lf 7969822190145161576596) (lf 9150503889449974857772) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34088820293658) (lf 981901273442500692) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099008066820014244) (lf 138004682096710) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 94565113888779) (lf 8781442903887011250214) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 4630683653) (lf 9150287705672744402968) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 9150620987438333214772) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 1130484879725854732) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023669) (lf 1071957875511640072) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 1026904284635856920) (lf 1302663) (lf 1302663)) (node (lf 102266125508770) (lf 16107044970) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040714443) (lf 138000118136858) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 792710504929165324) (lf 3252619) (lf 3252619))) (node (node (lf 7822230218758660702340) (lf 1026906483659112476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 9150611986836148224064) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026649) (lf 138000118644778) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195205) (lf 101165136658454) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 1026915280154820652) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583406) (lf 1080980466318524500) (lf 105565935583406) (lf 105565935583406)) (node (lf 66527500755045) (lf 5903588682303826657288) (lf 66527500755045) (lf 66527500755045)) (node (lf 1105992) (lf 828759099868315690) (lf 1105992) (lf 1105992)))) (node (node (node (lf 581639) (lf 8486313005409049673752) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 116561118134336) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 137998105100300) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040053) (lf 1071931485487415304) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 9150359765465805717532) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 9150503897146556252218) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 134702523744288) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 7969669061156398088212) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 102266124582956) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550824083) (lf 1117009263874179144) (lf 12550824083) (lf 12550824083)) (node (lf 6376087631) (lf 134703329247300) (lf 6376087631) (lf 6376087631)) (node (lf 3211615) (lf 12348604442) (lf 3211615) (lf 3211615))) (node (node (lf 2080595991) (lf 131953475846196) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 125351439925344) (lf 141300197744801) (lf 141300197744801)) (node (lf 60480320979018) (lf 666607516339306504) (lf 60480320979018) (lf 60480320979018)) (node (lf 105560230330379) (lf 104465953243198) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 1155085) (lf 864774696171208728) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 116561923440716) (lf 11879637157) (lf 11879637157)) (node (lf 113263389532354) (lf 138001058529300) (lf 113263389532354) (lf 113263389532354)) (node (lf 136905775325369) (lf 7231790286609372577804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 10469851164) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 8855473085556978401338) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109380) (lf 138001058660388) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394327) (lf 864785691287486508) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953526453) (lf 1117019159478976584) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 134702925938750) (lf 15369789603) (lf 15369789603)) (node (lf 981868290710913048) (lf 972878685319921696) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 35736342732825) (lf 981883680853655604) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 1117024657037197418) (lf 13624713411) (lf 13624713411)) (node (lf 7584211023) (lf 828750301493461000) (lf 7584211023) (lf 7584211023)) (node (lf 116557293027412) (lf 882809987549134910) (lf 116557293027412) (lf 116557293027412)))))))
set_option maxRecDepth 524288 in
private def p37752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176c2a289aea1ef016c87b85db21fe271c2fd89c2a1ff176c257868d21fe0b1465d8d071a16151430c8bd6a1ff33746608c1b1aaa058406a90fea1ab435464c50f785f201ec6a78d0519d2368416280d9096a434286accdb1a5e32fc69e8d3901b20bcc03c80f5096a151400444418d1e4482154c6930d1e0aa422090d5061e43dc1719121847a0b0288ec5a1089544263479108a1ab110415486930d1e44740ea90d519e64414171911f86160f1a88ed11d1ab643de34790f7077d44762208d2b05520b0c349831705c60c2c66a8079223a444406c8cf3220e35d288ec68f06160b0401190bf0952430c06581f51b654446177805d0d1e446486844418882075488882a905b2350403d82dd1ab60bb40fa8db3218607c465b805b03da33cc06c80b50dc21adc39682c30646446e347911987920efa220c68f0882445e18783c68883444415482dd1ab6445c61d80d705b23504695822f00ba11040db8cd5009a42fc04e82ed00f60b0c34783bf07920c8c39686b70942125c35a87231b22369c155803707ee069400b50c9a1921c5a86fc68d21a2430c86f50db83be051a220d0db0882445c61d4441a2220aa416c8d4121e60c3c695822f01820b746ad82ed00f61a3c1df83c90881445e1478d74a22b1dbc38b511198d20aa4887910519e6034403b869322223504173911503ea07c46d98cb719aa44640b09116a233016c86190d521fa02d417a827f1a554456154910f060a1a3c88a5117851a30ea88ad0f70785444e3b88702a22331a4154910f220a33cc06890d5060a01dc161868f0d1a0b541608d0d005600ec66a81bb010a1b5c35b870122220f0c06381f503e212146d98cb71b4e03d42a281b0a2230aa487b910f8d261a3c17282e90616442a886c2e9221708dc16047558ede1d12361c7030ee21b8a004c1b10e061c1c35d86c30dc61d5405a800908d944160f6868f060a0f6c1e142a9855235d287fc0f500b601ec347868d21fa02d415182a5035e2bb4380855b0d6e1c3410550fd81ea016c87f42a9a1c6350434782a900c202fc0608c3b0786441c1ea8cf3220a356a154c68f21fa441c1548d5b22130f541df51078d1e07b41eb83c28553438c6a082a9058a343487e8cf3051e30ec882c05901b24354176807b21e607d40f88db3196e33548618161220703d4880c0b521ff1b9435f86f9029143f615490e31a8201ec34780bb018a0bac18783051a56356c11782c5058e3434634804d013606dc1df83c907ae33cc220828f18751106220815902ce05846478cb721f703ec0ab444181b2435402e82090e1a1c3c35b86bf0dc21c5c36780b504e201c42208d9ea1eb1bec3b4871ca1db051c03490dd8dea43263b786ca8f3b1dc437742a98d1e43b41df868f078e0f248718d410d1a1a3c87a8977135e0aa43ce90dd00f603241828d5b219233cc1eb8d74a1eb438c87a8d40a1ef0f546ba50f5a1ca0f2487690dd0d1a01ec87b8db321e60324175830f060a34ac6ad805d21e943de03d90e5079243b486e868f078e430c34680c905d60c3c1828d2b1ab6335402e90d10a8a034c87b8da6a1f3125c24050f78902125c63450f5a192412c67950f38d1e0f1a878c6c70e3d43be2bb85dea1db194c32490eb83ea07c428e50e98e3e439e05a86c70dd1439634783bea1c71a3c870c30b0579437e8258db2a1bb435486dccf31aea436634790d787ae0efa86ac1d719a9434e117826ea1a30c8c867c0b5219b1cb4865c76f0dc1432634680d906461cb435b86e1016a430c2b38db2a18f06dc0dc81bb191e31a4862c04b0135430e2588d9ea1831a3c05f80c1078d42fe34790bd817242ee05d83c6a17313f409f50b78cda1a9a85ac26121090f063348678877f0f0406283bea1671a3c1898615018e0f0a858c52d0b9e19da857c6630a721a1a856c66b0b8e19da855c1a9038142a633486a8a14f03ac11150a58cbe1ab434246838cbe1ab434150a3847600b284fc65f09aa14e484f4389824e0e22850c207079d427e09a85008713197c1ab838906ed427633184d50a7604a4280509b84060f3a84cc3850cc60d5c0978376a12f197c34143478d1e0ea41d5835d05750cd61a383350195161601380290b0942561209093861a0aea848c219011e073a847c6510c861a6a267c3090575131e26380bd099d423600d8029086908e611c82370759422e1d483ad046e422618582baa10f0dc407e8138a10b19941bf8374a1070c94840c71720ff1dbc39643ad8d1e0eb283ec0b9017a159a83dc0bd018e087a83cc06101c6061c03a50778e9641d63b486faa0e70d5c1ba507183de159a837c0c3005908ee11c823b0cb941b625e8484a0d719c43415069832e1502833c4c101951a2e357868aa0cb19bc34450638ab615ba830c0e303d605ec10f505f81c6018482ec19500e9416e2a1904b209d41660c58540a0af03ec09d4227816e02fc1114221844e02e411050558cbe1a2a829c4b90999146e28d864d0a29414625c84cd0172159a827cc2f0a8a30d2826c66504c2167a822c3ff2089412e0f790498972159a823c06101ce01d2822c493096e11f2821c4df09c2196c3228375208309ac12b802ca07f14c433d503d8c8a1a6a81dc4670a9140e623385e2a06f17c434d503589b2136c01650338cf618d41b34621863a1882818c23d061209f2817c31d0599) (ReplayFast.packedGroup 6 0x456634680d92096336289dc3bf079217ec194513981c243de026809aa10746048c24d3b80f601741178471055a1c645f6c7710e492e5e0218074938744e438d48db80ba11c20fdc2a9014a435434986910ca219242dd8d3b03f6236c4e1862f136d270e16282c300f64564179868d0c32460c18f82a717a617fc0709161138602d40d58cd2938701ec8ac86e30dca1aec35f87530e3611c468e8d1f19ea0fe4237804d22d126de347916717f1236e0fd8d3b00f643548ac82a9014a0bcc46d8cbd045e11c438c86bb0e4a0ab42ed91611999236e3498d3b053e236c171824504ba07ec86a91590c9219442dd82a9014a0bcc0709161227626dc4e18951230225e24e1c6191b4926de347868d0bb62dec57e8bd317f22fb40d486190b22253c20a8099172d25e668f8c2f08e2035c84148db83f634ec03d90d50c9219442dd80a505521a3c34689ad12f2270c2ed860301c2458468f8ccd035606a488888db01b2035c8c0905b19d107ee69d807b21aa456432486510b7607c415480a505e61a3c346910f21ee073c8bd918f058e034c4d6897911b606a465e8cb9136e07ec888518f80f6312c6218c4508e203640eb90e8a2f71a3425484b50966159c6cb50f7a1ee02ec8ae5175938617e487f50f78d1a194c324904b231e144a69dd0d522b2192432885bb05520294179868d21ee45d46878d37182e12cc06b917b189e00c48be845508a234ec69a90451a724644075918ea323313c65f912b0d1a073c66d81bb231a253c2338938a31f07c4031817f043e43ec0e8518d83ae06ec05a8087230f1b843b786d6a2f7461c87b9175182e34dc8bd84511a6a462e07084a12313013c04f5187a1ee45d460b8d37221e45ec2288d3501c212848ae911f8192132287bc1f10d1e447c86a86490ca216ec15480a50d261a4465f80e7230243dc3178950a30b010c04d51838d1e17e457e49518d1e1a345ea8aff035225428c0c06322fe01d40bd8175039945fe021804503a145f6018912f00da09c436580150d6e1d142225161896e4582375c4af0966364a364c74f016a1b24375512f8e2e1c7c35b86c70d961d34897517ba1aa45d48ac82a9014a0bcc6878d37182e12cc06b915d0192458469c83f9088a1d143a686b70d8e1b2c38f806d000a09c28bcc6bf22ef1b9405a517583e2458a8b9c0b50dc21b9435b86bf0d961d24897d12f00d945c605a84450dca45be3b68748a2db0c2c698515d83e243ca8adc71f0ec21d328acc05d00be34728abc2290581454e67690d91ad911c61178270814b43541548d1122b2457405280cd22ae07c48b18d2f22a6010c1178cc105fa456c38c871f0d761b1c238874d1aaa12e48aa805d22c2353c6a6916b8b56457a8adc2fd00ba456a8a9cc1b01aa337486c829a88e34554392875322a645846a785db0a8a0ab423882c322d3121c04f51618d1a43e28abd15d22c2306c06a915719b945960e4821ca2c34354154915922c2458c8ae80cd1a8a010c6888d2f0d2619443248641051e16cc6ac8cfd0b320b8c2d29165013d459e1538afea2cb128424b8d491a9e16242ed8beca2c3326c8ae80cd014a4564154915521aa344417e80c5018e07b46608cdd01ea035460d9141051e35642d29160a2831a443479140a2c3010c02e86930d1e33f411582710e321c7c35d86c70d721d348b0802b07e60b0400b82e30082027c2508d48a2c31a342428d4f1a9a457e1fc844aa2bb0aa48aa90d51a220bf402e868f22ba03140ea8cc100f202d437286bf0e3635642d28271045208bc1608d2ea2bb435468882a922ba458c697822f05fa01748ad8cc122aa0bf402e868d0e361afc37280b522be078c8b08cdca2c71a3c88f515d80f233028abc68f22ae0efa8acc2a922aa435468882fd00ba443c62990e300ee34bc8ac915d016a457c66e868d1982078c8b0d04b1aa9457e0eb8cc0a2bb08bc17e805d0dca1afc38d915b84e216946ac51598d1e0efc62980d119ba455e1eb8d44a2ab12cc6a65153896a12dc6a78d4d22a3176c1fc854508e5448e2d58448a1ab1a3c18790d503aa0f1a87fc9c50c02271a86ac2a921fe4354187868f224645360f683c6a2471a44347914105f201ec187868f05020a241df83c7079207d40f8914d22a2453c6228c411892448c601515199ba33f460d91231935453e03d82c701a644b28a6c4b5229712cc6cb50ffa1aa443c871830f05521a3c87f83c6a29303d465f514780d245160018146a26b44d405a51438ee21cba89bc4b70195435686a82810d221a3c89b81ed22830fc41df513f8eda1be289ecb450c022d0a89dc6930d2218ba89cc76d0dc944de18790f2a26b1ba419391338d8e1cd2898d13119a2079c648513183be078c658512f800e1112896c2f321a2016c02f8ca8a25701e403d8cbea25332fc0ef8c98a24f072486251258ede1bd2639c1b70372026c0258c72a207016c881512380b600d406a8161224301a4865c0b521961b2a86ac30f21aa019432886490b6209f287fc1ed03e207d40ea8d2f197e326469e8cdb05e601e402d84b501b202d437086b70e5a0bcc34783bf07920ca487bc6191a7d1c1e3b48706a1ab00ac00e8693061e110417182a90d221a3c3468279077e42fc1e383c9013e026c06381d503ea07c40f68487036e12141f882890c5e435487b8c9b192a32446558cb1058a)) (q (ReplayFast.packedGroup 6 0x2d425884ad1a1633328d6ccc323530dfc4ee51a78626468618280a4a24f0374893519f8942027a377c6ef0ee21b328cec34d073d465e65f85db1999413e8278c0ca32b1a34825432b865645728bec6510c9243628bac4bb019545b617682ef1a1d45962608566a2bb0c5c05283130d221a3c872914da29a0fc2195d0e3062e1a3c0528313220e457487980c703aa07d430a86112256185c8b2828912a20efc1e4832b0e621db436791751932302c6498cb105da01648b690cea2eb254402d917519b633b467382ed0962433a8bac05b22f20bb4867916d1b2e30d48ba8db0a2f3016c60b8d3f1a6e45d60b0845700e145b625884ad1856342c6c951658ca219242db514f81b64612862c0b9218931be637914f187e06e4621514f837e06ec6364c6f98de32e40de8c44a25b036462251298ca2192487990ff818e43662db8614a17f018c0f88156a0bb0c5c0524d278ede1c8a4bcc9792342313a685d13b195200c40b08068995f1a34240913b090e31de0188086936f1db438d497985960b1c67c48cf8e1e1b1e3b686ce8d7f01748cf46bb8bb6347a35bc4b31a3907ee02d9128814b1a3c1df86b721aa1aec68f82a9014a07ec363916d1a1e01ec68e84b30c9219442dd9197192e1afc34986910d1e0f241eb8cd903b244b43178d27054e18642d18afe8d8f34742598c970d1e45041df81ed23360f24064830b233a343c8a791948d6f07ec15480a505e61a3c346805d0d6e43048a083bf217e466c064830b119e121400f83f307fe25e46548ca5193212cc2d584710e3e1b1c3a6844508a21134605905d195d25e61e48d311ac6330c25981df229e458462b48cf8d6e1aec6b346b780ba1afc35d81fb0552029417990d50d261a44328864921b21adc147862f0b6631dc6558c2f1b4a18642d288cf02c233a4883830b1a7226dc4bc4c77851e464463b917522c2443a682c34d06cd31de8c8916d17320bcc63b861923060a9c69f4c77a1b2017441388cf136e180c60b8d37193234fc8d7815d08ae336c63b917d03da441c1eb8c4f0176459235bc6bf0d76029486a82a90d261a4432886490c5e16cc35b8d051a1645b430c85a505c633e44db91748d6f194432086930b320a5c35b916d05c643fc30c85f71a7e0b148ba50ffa1fe0b141658d37189e34fc2d580db00862fbc04f8589093634d28b6c68f0d1a45b235bc22b00ba0bcc34991931b4a45e413891750c321c5c17186b706161cb48cd832501b233a28bcc2c3058a438c69c511181d608925ccc0d701a6458460146bf8d1e0efc35d81fb0d1e1a3435f8b99195645b464c4b998d7e1aec0fd80a521aa0aa4347868d17324444687916d86160b0401584852263031c1e35111a26245b488851318d1a016c17983d72222032418584851a6e336c1f984b30b5603640ec844b0e9244ac8bc51118d1e194c32490d7878e07d428e4b998d1e34e468f830b057a466c1618ce901b2076466683c700f207d488884b51b411afe35d86bf1ace07ec35f9141233603241e482a9014a1a348b0904b22622e6489d8d97096a453a5ccc4b3229e315a35fc07b03f6029486a82a90d261a44328864907ae18bc2d990d72352469c5cc81d901b21afc2598d9aa2771a34240849718bd435e69386191a3a168c5fc495181b2035c60846bb814a435415490d70d7625442ed913b01b243941eb8b98a2770aa44a885db235a1aec86b84af00fa029417990d50d7e07640ef913b17320f5c34986910ca2192431785b323620c748b48bf8a3632d042fd913ca27708bc34782ad0e461adc396911906454366347838b077d2e6634986910ca2192431785b3234e33c235fc05d05e61a3c05a86e10dca1adc35f872d0e3644ec2384951a35a1aec86b805d055212bc03e80a505e625448718b9921b2336c0ec80b50dca1afc38d91af182e0a3c69f8cf90b4a08ac13851af80ba076405a86e50d7e1c6c37086b70d96058403480051a7e169413850d9a1b21aea894c0b50dca1afc37c814e9733438c06680d901ae034c66d8c17189e01840c98b9692a31aec86b805d055212bc03e81fb014a0bcc34982c312a20b8c1478d3f182e186406b9129219d254688782c3235a435c15484af00fa029486a86930d221a3432886490616466c8d7911101b232e431785b319e218642d28bd512a22fe42338099173146be0ec81df197146b686b82a9095e01f40fd80a521aa1a3c8d68c9906160af48cd82c31926036464881d7222146b62ed91a8a3571c948a18324a3531a4c34886510c9218bc2d98cb5234f18642d28bf88d7707ec64f9141233603240f686bb03ce1a342b38d6c8d7707ec8a0919b06161a3c32483bf079242fc86b82a9095e01f405282f30d1a194c698914f18ae330c07a904b1ada151435d80d7183e469602191a3a0be145a35dc05d222202d416182c50dc633fc35d804d0e06026c0db81b0a3430b146245079808a41e286bd0d521ae34528cfc03300d1467634681e7231f159c69150d7a1aa1a3c8c790d719b1463e15490d5014a07ec64b805b095e01f4179868f01b2076405a86e10d6e1cb46938619231d466e347914ca327347c2d58d9283f707ec8c9919a8db31dc436c50cfa19e0c928cdd0d50552466668e85a31a4d465e0699195a2c2312a8c9c1fb055246462d585a51b35463e88c8328a2f732f48b4c5a519a5) (q (ReplayFast.packedGroup 6 0xb0c16282bd197d474e0ea91cca1fb07d40b080d503aa01648848cc31ada03d487e8cff2426485287eccc300f2058406a81d5018e01648e891d31a62082487e82f50e2202d43b484ad09621b746578d66a42b016490a4c778762058406a81d500b2486490e9221198a351c07a91cd23821bd40db81bb0ede31dc62c86cb00d643dc01a8d00a443075490c816101aa487e17d90eca4330ec40b080d503aa031402c8cbd1a2e03d48e6921923821be462581b703721db463a8737218a487c68782f707320eda90fc2c300b2476416c8d1119ea0bc401a832300d2486e3638730a43332f403c83b102c203540ea80c500b21a3c0dd820923ce1c441cc87691a1e1b7415e82c3006202128f3c0f500f2479a909c6cb0ede1bd40a44723818a1a3c114822f0e4531de63b8d7708a235e263bccc501ea01e40b080d503aa031c05c805902921bd43b786d72426132424384a118ee3162909c0b9037206ec6408c590096451e250809c8d6f016403843b182c203540ea80590762451c65e8079239a1bd437d876f0ed21b2c37386b7016a484c67a9215806a01a2909c0d501720164034802f0062312c87b809b1a220b648b6520f8062486235bc0c7018a194432486b721b234aa8a3c16101aa075490e920f1982451c65d91d1242632fa8a3c16101aa075406380c500b208ac876914705fa1d8466a871f2435483e0ea921d241e058406a8059239a1bd43b786cb242a314c0188068a43b058406a82ef21d9485602c816103aa473437d87690e3a1bd43b786cb01aa031c062921521da01a417e8005006a485c90dc2730b42185290cc1bb0109485e6a091d11a1948560b081d501aa484e17a90eca42318546ad43b1876207e40e7920f80b205840ea920f239a1bd43b786cb0df61da438e816101aa075406380c500b243b403482ef05ea0bf40028035221609cc8ec85a10c2a3502907c16101aa075406290ed05de0bd466091d9197d0ec60fc81cf036e058406a81d500b232f403c80f5239a1bec37c87690eda1b9c38281af03620ec48b08d1e876301e40ea85451a4607d468b8441076211a405a520d80b24482905c2f705da351a904c4ab1b2d481e6d992058bb63682901c059006e1174035520185fe35028ffd1c30c2e34dc6a68ce71af20bdc06b91fd87960ca288ec0c7018a02fc3468d7b090a35e401583f3223a09f26bacd0d050235d28fdc451088947e6062868f21a609bc8ab8c98a3ef031434790d304de47d68ab8cdaa1db01648a387610e3e09bc008800521d9451e02c86d30dfa451a8f9c4b52185270e4e18274a3e31a3434783b3149d47be8da8cb6a3db476462051eb896232a28f4c0f503be01ec1cc91e7835e47348f2d13f0e09478e37482ab0e571d84395510b8d1e33f48858d2ea3bf477c66a51d1846e47428f0c0c90999477e1cc8d40a3bb12146a747418eda1d028edc23705c942fe07d90be8e9f1cec3a751d98d1e0b5c15e5187a30e02d28ebc6e301691b0e1cc80b50d8606ba8eacd2f0732351a8e9c1b7037643dc62b51d18d1e0b5415f51cf8d8e1b6a8e6c0f5028d472e03d82aaa393181c32886490b61471e1d983cca38b0c0416051c38d1e46fa8e0c05901aa07641048147227e1c3a36fc7610dbd42c633490b0a1ef037c16e90f6a37f08f418482c0a37b114466351bb8e56005c8dcc7610d8946de28e817f0a2546d63148610a367134c29584f0a0ff1ba405a4a69869a0da24dfc9bf1b05271e2428d7a937f18646c047c385023572391c2c11a6511061e4868f08810a8e534868f198a0a8c1e48441938e295a151c2a314d233144b689bf19820bc4348869322ba0fac2208cbf225646cc1718cbd051e08bc60682ad01ae1c8c83f832288831a444df8a69198a45741f78441061a1f0a8d7c34d074545763478b408f87335434686a320963342220ca69137e0a8c3488441197a45743e191af07dd110622091b38d2625b4171828119851f0e4df8a690d2245741e487c307dd46be34681ef19a22a842ad8aaa8f8726fc6608a69198a0bc4151868d0f8644a438b876f0e5a0c8c06680cb0976412c8d6ccd50d4633428aec68f14ae29a44e38cc4a253017434790d304de455c65f4b41938e2b32534c9bf0546330453480a5234e44a2534c32b234e1a4c220915d05020b8a4dfc2a3137e1a3c1df83d5198526fe8d689bf2366271e1d98a68937f46bc18b8d81079a1944320828b0d2616644df82850c92262459d8339168a16f42db8b40937f0cdc1c68343138e26fc2e489c8a35f46bc8d9c33712d946be53491ad07663572151c2a3235b1a3c52b51a98eda1c6c86947579aba0a041428d01058a351a1cfd13b1af50d566bd84af1b050d4e11b82be85470d5415183a306a60b0c346868f197e0afc15e801d005608dc11e80bb01920bac180830d090a32ec65e8cc119aa3334165805d04de01f42578c430e3e027c3b084870eae11bc1fb84a1198d0a8e16182a307660e7c66191af05020a2c6068cbd19a6330402c80d721a60b1c38f8c430ec2013436980e1013e1284663845d006e01b21cfccbb1986190432886930b3229a4559824923510d561cf83a106aa0d3415191ad181a330c8d7c291051e33041628cbaa35b331402c807b0d1e469c8d683c3018e07540f881f503da32446688cb901aa05840a386f50df61dbc3b486cb0dce) (ReplayFast.packedGroup 6 0x1e40ea80c700b21a3405a86e30dca1dc43b687250e920ac42ed8da1090a365c1f983ff0b561cde8fd8d8a8e47334403c81d5018e031402c868d0d1e0b040158229090a36842578c6d0b56365a1d8c709031207c465787371a160ec487481f10d461c8a874c4b503aa016403c80b50dc21dbc39681f118da1a8c062868f1a66351c15e82c30bf60c9286fc5451a9d342e0c481f10d46331239bc691031207c40f58caf07de12d40ea807b0e6e32f46628cb9198208bc1e591b0995f12d438481d5018e01643468caf054632f4685912b232e02d424286e522f633241f983ff0eda331c3a491fa9a17075406280590d1e0b048ec8229188601dc8b48c6c995f06240f581f1195e1a8c6714caf896a1c240ea805900f202d439b86e10ede1b5c0c481f10d4601e4062868f1a660af48ec82c3241e3162635c6a31a651cde25a870903aa016403c80b50dca1db438d87490dc61dc43a986e10ede1b5c0c481eb03e2031c34687370902121424383f307fe458463590df1a16317c0dd8caea1bf01e468c8c4b006e06ec0434d0b80b232d62d5847098d7016466c8ce719ca1d162d591fa8e6f01e425a868d0d1e1a8c6bd85450bb62bb4239839b0d3a1d12106c68d0d1e08346714709831207ac0f886df018a1a3434780d501ae033c65c8ce319da33cc66e8c4523b2458466d820d99d20e642ed854515d9062636f820d03aa031402c8c91192e32c403c870923d6062464c8c6b196e0bf439b8c6d01ae033c8f68c9a98d7083464886df1962031c34780c50312326464b82bd23d61c2403c81d500b2185430885a118d631b41778339193531b687482708313083436f8cb123d6325c3848c9100f2075406380c500b20bd40c48cb70c2a18442d082710e3e1d8437480b518d7035c3148c9a8313083464b82f50dbe32c48f58c9100f2075406280590d1a1a3c0c48cab0a8a176c576869d0d460e6c650919b1926035405a86e30ee21d4c239874587f60ff431e41898e12324403c81d5018e01643468481090a32a42438029003e0fcc1ff85ab194a00dc22884450e8a1d1c3a4876f0ee21db439e86b90dca107c00b80b509ce03cc06a80cf18d6324c6208c9f0312072409d46df841a07cc64b81f5194207bc64980c7018a1b7c1e5844123e2326c8f78709192201e417d80d503aa031c02c8c6d0e3e1d8437486d3016a11a42598d0b195531b617d82710e6f169465a4709818a1a3c114822f0582326236fc059041a07cc0fa8ca11922325c0f78c9301aa01e417d81d5018e0314346868f23f21c7c38b871b0ec21dbc3b686e90e5a1cdc05a83b70732326416082bd00560b0c24283231956326c25791ee841b0834636870923ea437c36f510b83aa333a36fd12901ea0bec1d7814503aa01648e981f70dbe442c1159222a1fb12cc67346df875e1a3c0fb8d6d1aaa0f8463b86df148d437e1068c6d0e1247d489482fb00b2035c84090df23a643f46d951d3a3ee44a287ec07905f61a3c87e8d3d0732486452b50fd83aa031c062868d0d1e0b0415e802b0586121486884af1b41437e02c82fb01ae4204894807903aa03148e990fd0d461a3c86f91df24530b0c15e5081818e031430a86110b42185c8408274a2530bec06380c5228a44a438b876f0e5a1a8c66a86110c2e488466080d70651488606380c52369442e06290fd0732442c91083e118ee156c53152219a62474467f50fd8d1a1a3c87e8a4ea3eb47d4662922118d946c617e805901ae02d437086e50ede1db4396871b065209c430b85f70b4246c2912c2ef018e031430a86110b42185c1389081a1020ca28fac0c5041a1c2463680c7233643948fa82ef05ea0bf466e8cdb19e6438c19e8610a3eb031c06280590d1e33841ea8cdd01ae489467986150c22168430b83290e621db438d827108e247d2912c5f501491c2610680c50e124894662919b1971489e0f781f519c5489638483c918da4394910c72301ea075402c92212447333c1375221818e031434782ef05ea0bf46a38d331b060af419c8610999f1c7c3b086fd029d1c261e48c6d041a016417d91f10882333c8a2807923ee1c246aa80d72433075406380c5243209d438f87610dd202d4301917d1b65486606380c524311c261d7814503ee0bec0ea80c7018a016436f87090ec21c7c13a92198b42180430a8db28e1303d403c80590dfa1c248e681af02b206dc11046df80f20bec06280590d1e0e640d48d3d05820af48ec82290586318c13780cf0062021436f871ea3ef0bec0f791d381ea075402c814f0df61da438e91f6a28b33440f78cb8999f47c434783b3199d43f63478ccf8ab6294263bc68d14c131b61068cd903de05142fec6490ca614721d8c6a31a2d08361d88c77041a17f48848d148bfb31dc06380c50ca2192486c80a4841b058406a8059041a1c3c3b686cf0df201a40b081d500b24512106d0fd02c203540ea8059041206dc10686f50df61dbc3b486cb0e5a1b9c38e8069005e00040028031006e31b40ea80c7017203141778323065202d413882c30c2e17f404d861118d131b605c8c53228e3522106c1d501aa058410481b7041a4864348868f077e07e487e83f103ea01648e98cbb19a215a4667814901de03c4636805106e6064409c52198d1e43f40b080d5018a016490a86cb0d9e1dbc3b686f50e62474c66082ef0646)))) (q (q (ReplayFast.packedGroup 6 0x6248e1912b03aa031c06280590d1a01c41cd86150c22168430b83fb05e21bac0f581ef0d9202d4372876d0e921c2446c915f1b4a112c1f9848491b3115c1fe47098312470c89582f103aa016405a86e30ee21c0c0638cc91b2e34dc654839901ea06d48678545058e44ec6c946c98d2606248e180c70d1a1a3c3648cc91b2e34dc6cd84ad0732364c89d9161208a0b1c1728d8708ba25d2364c6930312470c34784b10956451469e8db11b420e6422b916118c60b9436446eb87f60bc406380c507361a4c0c486150b4201c48e1912b03aa1a3c65c8cdb19e2339c1cc845707fa12ac674916105ca3114364c2c712e90ff602c917287f70e6c0c480c7018a18542d08071238644ac0ea8059244e0ff466d8cf119ce33b417683fa87fb01c4913839b0312031c06286150b42470c89581d500b207b488d8d811af235f41fdc45709621b24224439b80e206248e1912b03aa016486a911b07360fec0c491c321aa446c038912b03aa0164348868f11b20ff405a86eb0dca32e466d83ef0eda0e6456687490bb61c22375c1ef00e2062486a91c322360fec46c912b03aa016405a86e10ede1cb43518d3d1ada0a043758d0691b306248e1912b03aa01646798d4103de36cc86180b50dc21dbc3968d750dd70b1419143fb8312470c86a911b00e244ac0ea80c700b21a341fd86eb19aa33cc8ef81eb03de32dc6d980f5218602d437186e50ee21db43818749036a15146d384851b3e0fcc1ff8757888611446c846eb80b2062403890d52386446c1fd912b03aa110437585db07fa02d4372876d0e921c2239bc3f307fe46f4221470987fa031c02c868d0d46180438481ef19d2121467383f307fe11142288ce48e13031c02c868d1b4212146cb83f307fe1cda1fed0fd096a0ff2375ccdb0bff07bc3518d3c87fb12cc0f78d9687f7470c89581d50737489c6718cc51b0634cc6be81eb0762328405a80f50dc61dc438187530bfe176c2a2847307f606d41fe869d073618f22ffc1d5076202d4372876d0e9244721cfc189238634cc89580c700b21a3401a822d002e0ab41f985db138d01c60c480c7018a01c430890d5073e17fc1e589be8bff01c40c480c7018a184486a869103f20fbc1cf86eb2386446c89581d500b21a34349868f0e1217fc66a8d4123be1f0c5648acd05ca434423491611b4d17fe0c491c32256075402c85fe8e1306248e1912b03aa01646c185ff8bfe4342375c0c7018a18444df831d22ba031c06286110312470c2fc8d41058a35d21cfc69103f2062406380c500e2184486a83ef23861a34347839f0dd62cac5678b45054e350465f8d330d4606b40d48d3d03e632640b091c08dd7470c1e587571a650e7e0c491c3018e0314038861121aa446c34881f907de075402c86930dd60f2c1cf8cc500fe06ec0e782e511b91bae895868f226a2b3c5a2860323be360a1cfc0c70796360c37584af09660e7a375c189238644ac0ea8059219d1b3e3758d9f0956369a193cd7d03e63282038c7090312470c89581d500b20c9c16188d905da0b1416389730d9e07d46d88c6300e245843658da10ede4824874c6e1016925ce0c4897303e6341c1408d6c8d9f0c9c46c82c70586062430b91c32256075402c86cf00e2366c8748c67095645846d246cf864e236416382ed0312185c0fc91c32256075402c86cb0d9e1dbc3b686e10e6202d48ff91fd0956316464ad1611af525ce0b08c950502327a038c0b900b201c4901806908ae361c017919f18bd23660c487090c2e470c0338d3d03ea07cc88d8d33193247f490d9178864f1a4c0c487090c2e470c89581d500b225cc1729161064e34f469b8d3903ea12ac88d90ce864f1a4c0c491c312e60b948b087090c2e44ac0ea805905da44a40fa88d9064e0f2c6648ccd095644d2894c189238644ac0ea80591b2e368425590ce864f0bb434886930312470c4b982e522c21c2430b81f92256075402c868d0d1e0fbc46c83cb073244d41938ac9159a1cc439784690eda1dc46d28d930d9e1c9422b82ab000a01b24b9c1890e12185c0fc91c30d220cac1f7911b11b20f2c4b048d980b235f46c08d7903e6115c650832502c21cd403887610da51f0e1e5839912e51c260fc81892386031c34686930e1212b425890c71a6e364c6cd9161208a44ec0e782e51b0e06ec163845d11b11c2630b8189238644ac0ea80590e12446c05a90e50dc21dbc39691fd0f85446e90582f11a65439605a90cf0dc21dbc39691fd1a660b1468047098312470c89581d500b243941e4911b05da1c2405a511b831207c48e181d500b2019c64c914902c2484c8bc50e9a38634fc17680b50dc21dbc39691fd0652446c6c050cda25632fc1178c6ca18f12c46644d0b81ae18a466e4189818e03148be81889387270c05a4caf816a0f2c384d0cd06510ec62588d78831306240f883b10dbf1b7c17e82ff1a2d1b7e69582fb1b050ec6384818903d607c436f81d5018a016434783b11a5633546798d831b66430c03c80b50dc21dbc3658713195e350416082bd045208dc1618d0d006a31b4036824d0b8236da657ccd500f2075402c90c3016a1b8c3b887250e06031c05c868d073208bc15582c3218e06bc0d980030a8a369c2408487231a1c8e8b08c6887631c240c481f10dbe0ec46918d7d19a21c8c69e839922961c8c69e822f19a2) (ReplayFast.packedGroup 6 0xa146b143278eda1af20d6cacf190106963518d9e814306248e1912b03aa016437588dd0142335465f85ff05f202d2050c0a10dd606248e1868d0d1e06b40d2832715da0e6c0fa8d331b0631042ed8d7a873731242fe4327835a069462480a103aa0164193839b03ea489c3848ca0873706b462488dd0dd606248e1912b03aa01640fb82a9073602d417c8c7301ea32621cdc327035a316a193c1ad1892237437581a7073e07d463989c6835b312448141a5834a312405088dd0dd606248e1912b03aa01640d68327016a32442fe4327989202840388189238644ac0ea86e30ee21c0c0d880f5073632820d6c1a51892028446e86eb0312470c89581d500b206b419380b518e632460fa8c819a660be46c14c738312470c0ea80c700b21a340fb82a905f2336c64c8d3d0a8a052469c86fb090a1da41f983ff0e96110c2288d34864f02840ea86e50eda1be462d855903ea489c0a4832698b71b843b7870d189201c40ea868f03ee44246708c5b02c244641044c5b9892031c3468cb10a8a32ac242897507fe3292624c0a111ba1bac0c491c32256075402c814503e20c9c6998d8305f202d437187710ea631048a88d7a988306248e1912b11ba075402c80a10dd6360c69982f9016a031c346848512ea0ffc6bb41a58c92194c0d28c4103d607bc28e4c41873e07d41cf81f10bf9271e1cf81f100e2062488488dd238644ac0ea8059016a1b943b686f919c2052464f439f836e028446e86eb00e206248e1912b03aa01646998d8319c60be40dc81bb016a320462c86e321ee43143b88d0105861ae4392839e937f07ac481c1ef0bf91cf605a86e10ede1b2c03645ff8dd6031c3468d75090a25d41ff8cc6855f121c240414980b205840a440a18312470c89588dd03aa01643758acf016a1b943b686f90bfe1bac39e8d750312470c89588dd03aa016456780b50dc61dc43928399055e0aac16180a0855f1bac0c491c3225623740ea8059159e02d4370876f0d9601c4002890308ae01b2050c0a10dd61cf46ba8399031201c4157845712070a146b842af8312470c89588dd03aa01643758acf016a1b8c3b887030dc21dbc3658071017209fc0368003006200d40d78cd718e63122119c059138d0286375873d1aea0e640c491c3225623740ea8059159e02d437187710ea61c9438180b903d607bc11989bf1b1632c46d98da107ee03d42ed81af055e11bc0db82c3090e020c0508c62846707bc0f586eb0e7a35d41cc8189238644ac46e81d500b22b3c05a86e30ee21c0c1198053009e26fc6588c8918c603d40de81ae846707bc0f586eb0e7a35d41cc8189238644ac46e81d500b22b3c05a86e30ee21c941198229056226fc903423383de07ac4df86eb0e7a35d41cc81d50312470c89588dd00b22b3c05a86e30ee21c0c05f8233005a03bc0d781b719221d4c39290c31b42318c1fc90fc84671bac39e8d750312470c89588dd03aa016456780b50dc61dc43a987250e061944329801f07e61024620839918b6430c11981eb03de32c46d080f50bb608c40da4233873206248e1912b03aa016405a86e30ee21c94346868f120607cc1198da092070e640c491c32256075402c80b50dc61dc4392868d0d1e240c1198caa92070e640c491c32256075402c80b50dc61dc43a987250e0603d40d781b71922240c6228ce921fb176c157808308dd240e038818903aa01640b08902a1870e64038818903aa01646d981ef03e633cc65b81611206479c0db8c9098b71924329855918b607ac28e4d758312470c678c2a3232e335262dc3af03aa316c0db8c9119e206ec1068cf299e3318463485451953176c2394c918172451a62dc3990366151462bc6a31b4d31060c491c3225623740ea80590dd62b3c05a86e50eda1be42ffcd410bfe06248e18cdb197e075402c86a31a7a07cc64c816123992b3e17b92008e7b23743758189238644ac0ea80c700b21a34240848509264584243873d1a8234d417f89c792ea02d239ec3f3003e00a446e8189238644ac0ea805905ee02d439e8975198e316c01889bf231a07ac67249bf8ab217f24bac6e10ede1b2c02c89728e7b06248e1912b11ba075402c82f7016a1b843b786cb0e7a07bc6c58973806e1144036473d8312470c89588dd03aa016417b80b50dc21dbc39e86cb0dae073c4b98ce5188a00dc228841f010e01ac2738c6f02b204ea4b9c2f711ba06248e1912b00b225cc0f98cd11b1625d4631497385ee23740c491c3225601644b98ca5188232444bac037231925ce0c491c3225623740ea805905ee02d4370876f0d9601c40b08903198e00dc228806a92070e648f381bb050a315a46ec6eb0312470c0ea8059096612c43678cd51a820aa46d991611b0607bc0f98c69073233cc65b81bb0e1305848f346eba44201c2364c4851a710fee8848d6c8737442464f40718312075406380c500b201c4660839b1a8e07b40f881f521aa337464d8d550c2a058407a85a11ab2353422b84b1029241dc224439b8312470c0388d2f19821a3c1cc839b1ab2353422b84b1095635546a781ef22c233740e78c530376240a1cdc07107363532119c5db15da08c6158869f0a8e08cc118863c873706248e1912b00e234bc17b81d500b202d4372876d0e92031c3468d5908ae0e6c22283f307f247721cdc0c7018a16842d1921080e3)) (q (ReplayFast.packedGroup 6 0x1e402c81e105fe02d437187710e4a069c8e182311a79069e10680a11b6612bc03c81e100b20bfc05a86e30ee21c9469181a71a7a176c1cc822f0561069e0508d23041a36cc257807903c2016417f80b5034e355423286191b611bae2ec863c88cb0bfc05a86e50eda1c6c34790cf05860afc114826e834f1b8c3b886b90dc21dbc36b80a100f20164347830123b20af41608c63058608a40188ca5010a11940d38016814308340388c4901421d143918757019e1bac1878c7321a91d5e050820d18921d143918acf05f247cc0f1807900b21a3405a86e10ede1b5c65890d51a8e1d5c37542af858e0aba658cc490e8a316e038830318e51c8e0f1807919620c0c62d8cb106061c8a658ccb100e201940669136996332c4391c6a323e60bdc02c80b50dc21dbc36b8d5b0d1a1c8c3abc2c7096e0abe1578ca48e8b31241068ce50eae1d1406786eb060a316a3a2c20d189233943ab868d019212141ff83f305d647cc0f1807900b202d4372876d0e9246841068acf00b235e468b87451aed1d5e34680c9090a0ffc1f982eb23e6078c03c80590eae02d406786a30e451d5e35186e50eda1d248f980590eae367a672cc4900e233946398c5a99cb02841068ce51b0636948f9807903c62b3c17c8059016a1b943b6871b196a029468b4da5814a35e26c1ccb1189131ce3468c7299cb083462480a103c601e41cc86a319ca033c3914ce59a5608bc17b868d23e6016405a86e10dc61dbc3b886cb0e4a0aac6588d5b12e60b1c1ff8c690936120a658c68d00e231ce25b80ed18e612124bac5a71b6d0286038868f014225d48e191171a6525d610680a1159e31248f981e300f21a344ba8ce501920bac1858301090a35e468b8d4707fe16ac06b8cb11aed33964ba8c490d1a1a3c6cd4acf8552360a4bac0a11a66335c1068d411a1e0bf4624868d019212141ff8ce4814331244ba80c905d602841808acf18b745846d24acf841a1a34624848507fe47cc0f1807900b202d4370876f0d961a8c4b9c0591b3e25cc6c840a1841a02824bacc49041a47cc0f1807900b21a348618c5b238634dc56780b5208a25d469a50c380e21a3c06680cf0d7a0b04011913698b708341d786df189247cc0f1807900b202d4370876f0dae1a8c62d4d9b858200ac6c7c4b709093296018808898b701e4346868f1a820af416082c3005608dc2418d0d090e125c01a808918d131262a28c4918b615141068c56989308342a280710d1e315c6244c5ba34e35ea106c07900e20164346820d194a316c25f89bf090a365c69e83ff1b1600dc228916118c6033c64082eb060e0c446aa8d23058e08bc155806d0d8e1c9a640c4bf0d1a12140128c810c21316e652807900b2368462d82eb060e0c44189830d1aaa348c6be8d3d01ae08bc0f08d97095631b42d38db098b712ec6528da100f201c434786110c52355456e8db11a7a316c17686150b42365c6c3c0d70956236262dc1e118b535d61ea8d6c99af01c48794ca5994a03242a281e3041a01e43468d750902124c66b8d8f1b0e11746cd4d8f88ae11446c74da581ae033c6294ce583c601e402c86bd1a6e34d40678031096233926bac311060e0bac6a78d1f1b4a364c685c0d70962169c46c4ce588a21cf2658c45107f932962a281e300f201c402c868f196212ec30886170c522b746528d7b1a72353c1e180d705da0f2419487350ec21ba405a84b11b2532963468ca499af1a3c2ad8ad499631514038868d0976184464f8ca5890a00946404c9f80e212ec308862915ba327c065806522f92b7634782c100462b7264fcd4f1a720ebc34886930d1e03ac0708ce907de325663082e519230b1c3e14c818d1a31042404add8d261a3c15e82c1019608dc4e343b18026110a106c20d076203041898add1af90ec6038868f0762316e1e38d7c87631a3c1cc8add1a7a008c160420d835206ac03c8059041a316c175830706260c343758d330762351c0678031058e461c0424c5b897601c4346861118b6120424284c518e700940654c5b841a1514038868f18930f1c6bd46c9858a0caa106c5450d1a1a3c1cc820d0046009406080c305821b2256ec0710d261a3c1cc8d3d061a0af4160823709762b72620c4c5019508362a28399041a34dc4df8d9295bb18440658629138f038417449bf8d1e0c34160802b0d1a12fc242420d873215140d481ab00f201c402c868d0962083407584bb120634e435e8481019e00c40658487010e0bac8c3420d8962151403c80590d1a12ec4818d3919b61af424080d50062121c8c682eb05e2083430849038976194432491c3061a43620c4c30d058101c606280c700e2035c06781891982310c8b091b51ae9237630886291a9906264df81888e13458463146eb9afa31642a28c948d7b34f4627854522c234e22ffc62918a635548b090de841b18a4697418980e2035c06a8cdd03124424670418980e203540678c4522c233a40c491c319b617fc67985db0d1a1a3c671820d07320fdc5768ce508ca128456e420d80e203540678c4522c233a40c491c319b617fc67985db01ae3374054912b19c608341cc8ced03e6324c07a86bd04fe335a35ec059006a08b48dd82b08bff01c406a80c7018a342c308439f996e360c07a839903690e6e351920481431a8c6a04071814201c41cd818884630e642ed82308737) (q (ReplayFast.packedGroup 6 0x2843468c7b0b562f541194c7b80f20ec463a8db31a1636da46ec5a9120601e402c86df016a1b8c3b8875307621a3c06484b918f6237415e4c7b9a8231ac3ab45a9920603dc2d48cf5241635e403c8059016a1b8c3b887250e060ec40508399036a06cc00881b705560b0c16382c518f6016405a91a90dc933d648185a9097603dc6c88d36920707840eb9147229116a62d480f724160ec4050807900b202d437187710e061c944818d17073206d40d98011036e0aac16182c7058a31ee625913919e9240e372876d0e361b843b7872d0976016423885a10b4e182c30b832923e236022d4c4bb1206436469981e10b52115c69f48dd858644121d8c0f70762029466b83b181ee0ec46ba86a0876303dc6a381e1097631ec8e1831111ba34bc1d884571ab131ee07b8d4703c201e402c8709016a1b8c3b887031a9a03dc6a381e1014201e44818d2f23aa0ec40da81b308aa114407780f301ea06dc6a98d4918f6326c0bc805309fa04ea8cfc399149d458e1d98328a2530af4699510580f2016405091f121a1364603883fa99cb185c8f8832897ab17e45e946a19a8e17766ad86a31aa90ec603c805901ee482c05a86e50eda1d2437187710e060a7c05091d5076116a603c8059016a1b943b6871b0dc21dbc3658d0f00da001413742338d1a2f5c3008bd481ef01c42d48065060603dc2548d8281ef16a4181807101ee07848949105232a452207bc5a9060601c434783c701ee16a4181806500e2360c0d6c4b9035a35e43518d96835b12ec6cf40f78b520c0c038868f078e03da07cc0b5231a1b8a07bc5a9060603dc03280711b0503de2d491c300f2016407b84bb035a02d407c84b91af903e637187710ea612ec2d491c309721d5a07bc5a90606470c050807900e2016425d81ad016a1b8c3b8875301ee34cc5678c73195235ea07bc07900b202d437187710e060284346868f19ca0e645768233036a1a8c3508d9101f203dc8228c570bba18f23abc0a100f236cc69e87571b4232a61fc8ca899cb1a8c672514983c2078c6be45a980e21a3c8a485a8935b01c4182868f07860f548828ce08b53028403885a901da458c25489aca2c716a407680a100e2458c6be84b91359458e2d480ed014201c40f19163135b08346bc8809959e345c34686510c921a3c2d585bb10122f4c57580cb0bf20c045ea8d33065e0a9c4d651638b52345c03c8059096e12ec6bd8d790dbe2b3c1fc85ab016a1b943b68749088a115c6c045a980e21a342d484a90ace458c8f98db3096606928b1c4a9041916a66ba85a8a2af0cf415e45a9a2ae08348b181e100f201648ab820d0dbe16a405a517381da460a2d4c0a100e21a3432886490d1e16ec0d285a90b5620245e98aeb07321a8c2fc8d3d22e62f522d4c6e30ee21c0c0f080a100f21a343478db319ca0e640da8aeb0d4203e407b85a90c79455e25d86df034a194432485bb22c6078403c8059016a1b943b6871b01920284346868f233e16ac57583990d4634f48ab8276a33f078403c8059016a1b8c3b8870301421a343478db319ca12dc62b839915da06d42ee86a101f203dc31e519b8e8e46363b88752a3070c0406543b1876206d28b9c30122e545e602c80b50dc21dbc365806d000a31b28b9c68f057a45a619f80caa2c7348c3518d2aa2a7013c04e41a5834a365a8a8cd0f08ca312a8a5cc5908ca34ca66bc31319ad452618283c6a28f1a348a350d98ca2192417590d8a28f412c67151298d1e075c1e38ce2a2471a3424250c1a182032a57fc68f23062bfa88ec5db14ad44660328303019543f6346904b19b9437e346904b19b6119462250d59a8211946344d218ca2192469050c3897a159a85cc3111901339e1d7868d0d221a3c6a6904b19ce0fbc1e58acc9b4b1a3403884a90acd069e0f08079034d34d634f863c9a430c1c86c490d8d1a12f424283ff00e20ebc3488d371a6a12cc2288d4122c232048258c4f039e0c1c66d83ef037634bc1e5890c9a3312f463ac0710e271a342b3424b8dc61dc435c86e10ede1c4c365807900b21a3c15e82c1058600740138229046e33d401a801700d2092c03680f302b20d8c22a845118ea348485c8d189b1708a46364d8381da032a624c059189102860508d7580e21a348244ce58dca1db438d8d41238634ac1d786df00b2485c658c22b04dd316e11889031a6d08c625582308e130bc417d8d1087f70c3456e4231920634e2106c3072369069e07a81fa8143083405081a71b2e08c438487571afa0fec0eb915287f736cc1fd82f9096601e402c822f189316ac63647578e1201e40f087568e13033c38447579b660be43468d970966016405a86e10ede1b5c3ab8d5522c212dc1578c628eaf1d5c6d98d9709660be402c80b50dca1db43a48c5b1b66365c25980592246348a118c20d014236cc0d38d97096601e469e91c31a460bf42d58cb1046235f40f08c489963028469e81a701ae430c1808d5498931d5c1fe8d968eaf1a346cb8451208a362a0d3c20d014236cc32886490d1e36840d380d501ae033c6768d5518c644146be84651a7a176c1cc8d970b6236c42d18afc8e8b348c6d986510c921a3c6cb85bb0e4716ac57e4465860247620d3c0a11b42069c2328d7c87f7348c1fd90d488cb083405080a500e21a3c1828d75078508c60389162834f08340508db3095e) (ReplayFast.packedGroup 6 0x12e40d649ad95fa06a48c0894e835b06b46bd897598ae36820d6c1ad1afa36cc1cc85db0e8906b632486510b7615140d6839f0ea6176c567439f8d1a1a3c1cc86a3073e2baa391c0710ca219243478c15184630bc61d83990bb616ec3918c2a921b01c460b82911a61092e12582f705ea345a125c24b1a651f36606829119851d5e2a28d6c8e6f348c367c54507f508361558011045e06d468f85451a4502862608d2080e302848d3868f00e20f1c050c0a1198a1d5c05080710d1a1b3c10691c3120642e439b90c301ed1cde0508cc901420164660912b19aa035c25980b50dca1db43a484b70e6e448a106c6cf0142083407b84bd12e908360508cc90eae1b3c384820d0142016466a8cc1197a45ec25980d7096e448c1ff8cc708a245e4897800d04e108360508059097e26fc89183ff198e33046648cbd197e00dc22880d700da1b2c3b78717041a11c2367c9ad121a1b3c8e187cc92e70f2c10446a18d4232da36fcd4f1a5e176c6ad46cf8eae243436f86cf01421a3466a8ccd197a25cc2d5807d0142330406b88d919a5243648689ad814233224bac0a100e21a342b380f6921b12ec3ab80a10d1a330466682f100fa243418886150b42334c6c3897383b603dc8258cb8921b1d5c0508cc100e21a342b380a1197a01f417880f719a2342c6694903a416446c6974757814233143ab868d00e2159c0d280a123591f360508cf08eaf1d5c06481a523860284151807119aa31cc8cb4757814212e466480c900e231cc05080f7034a1b7c25480c901420a8c3478cd5197a33348cb807d08ca0b046218229019e3122350c5db19310e6e6a085ab1a1d092e17d8d0e841b169c66941e98eaa1b2a0d2c4bb041903de0f48cd0814301c407b80cd0142069405281b3862612ec86041a5814203dc06a89ac814303dc06b80d50366092c0d28071014206cc34686510c921a841818c7307362b3c6bd8d790bb636042d885a317a50e6e03880a101ee1a841818c73034a0334346868f07322bb488c84b9073602840d986a10d1e1a3432086510c921a44349827f050a16646db85b10d0a2ba457585bf15e11a860d280a101ee033c0d986a118b22b3c8b08d7b0bb61d4e68b8acf0d1a194432485bb1af216ac5e946a18d1e1a3405081a5073206cc57686510c9216ec57586011a5625d46cf439f92ea34aa0d2c0f701ae06cc06a81a5049743f435041a581ee033c0d980d521aa437c8a581a5238631ac69e41a581ee033c8a880d521be06cc86a80a10366194432485bb034a16ac12586a308ae36c2125c68d16c506ce25d820d01ee035c038868f0d1a0284125919f1a8d03de07b81b3014a335c0d9423187962b220d9c1b31af21a3c34680a1233e08c20d9c39f046206cc25480710d1a12c43a985671af91d4e0d984b1095603dc05083991b4a0a7c34686930d1e36848b082e518c61aee1638976873f03dc1cf8d4c8b530fbc1fdd1f118ed0e7e0d980f7095612c46a78d191aa908c60d980f7014208c48f9839f07f612cc6d28d9687f71a343488acf1b66412c1f78cf307630f2c63b439fa2aa356a118c1b301ee01c41578d331a6e12c4118890d1a790abe25483fa84970fec69741b381ee06cc0528cd703670ec407b80a100f20164481824b2386446c05a86e30ee21c0c392839f0b520abc6bc81ad2236240c03c868d0d1e0e6457681b50366004407981b705560b0c16382c522761aec2ed8d92855f16a41cf890300f201641d880f70496470c88d80b50dc61dc43a986e10ede1b5c050868d0eae2b3c6548d7b22c212dc1578c588eaf16a41cf890300f201641d880f70496470c88d80b50dca1db43a486e30ee21c9438180a10d1a1a3c1cc8aed036a06cc009801101e606dc15582c3058e0b1435d860108951aee6478c691a1a014446e45a98496470c69b824b238634cc1cf8d41120601e402c83b101ee446c05a86e30ee21d4c050868d0d2247c463b83ef20961a8c3ab439f920601e402c83b101ee092c8e1911b016a1b8c3b887250e060c441cf85a9097618542d08d7911b236022d4c31100ca028403c8071073206d400882ab058e12ec64086150196327c2d080e118ce361c62f439f8622470c25d86150b4234dc46c8d3e8497240c1d8807900b216a436f80b50dc21b8c372876f0ee21db4365872d0e061c9438d824b12e635e405081ad0dbe240c03c868d0d1e0e6457681b500220aac163913b073e1aec695439f920601e40508399036a000c077868f0d1a1f34038805908e201a463d815902ae0e7a4b9c24b1af2092c68e824b120601e402c85a90dbe02d4370876f0e5a0ec40508c7512e6367c63dc68d0d1e18042fd916315d931d61258d3692e702d4370876f0e5a1a3c636822923e20afc16183228497240c03c80590b521b7c05a86e50eda1c6c37187710e4a1c0c370876f0d960ec412589730732345c65a8ace92e7192432885bb014201e4346868f15da06d40d98aeb002203cc0db86010556323c4b982c3058e014c63488dd81c2026a125c6490b5219442dd86df12060ec4050807900b21a34347824b1a2e34cc56785ab17a631b411485f9057e0b0c867424b8b52240c03c80590dbe02d446e8d2b1a1e092c63a8bd58d46348a125c0c9096e092c1fc8d1e91bb02842d4890300f2016436f80b50dc21dbc39683b111ba339432486510b76))))) (q (q (q (ReplayFast.packedGroup 6 0x20410680c5018e18542d080a11a3e34e411881eb064e32aa118cd39045e01746a78ce90796036491240a1841a031c062861501021924329823103d607bc050824b234a1c8a125c1eb0b421c246878c9900ba03d4885827481430204050824b1219028634982e500e21a3460b8d2f1a7a15140508967051e25e2118c20d018e031430886170c2a168405c80bf01021c240f080790d221a3c1f7823103e60fec1cd85a907321b9c021807502b21c0c1558cd922b2325c1e591fd00b62b3439a846921cd0aae1cc81e100f2017411784710e3e1c6c3b0876d0dd21c9c15882ab08d20b0c05a918501b206dc8f48c928e071c240f08d111936017423890f523991b9e038868f183630441e58a4687371a4404083ef041a031c062861507f6168438481e100f21a4c34782e5039e16a41cc839b0dce33646488c4a8dcf0174238822f00ba1c7c38d87610eda1ba439382b1055611a4163912d01690e6e3478cdd0736314a2d4c7091a5e343c66d805d07960364840455f8d260b940388c170dce306a118c0810462348c2a285a8841b020438481e100f2083468f8d3900ba08bc1cc87030abe01c461780430f36064c6b3479b81c61b8e03080748abf34e46a7868d0d261a3c1728c61058e034c4bb82ab0e4a1dc437180b50abe412c6d047039a720e646a7868d0d220fbc67483cb22ca119235dc66d0d491196346868f159236842ad8aca87db34e46a786930d1e3252106c0810d1a1f3482580eb1012243412586bb00c2010c1f6839901d61a34825870903c21514691805d041a1dc438c90d2841b01e4381872508ca083235dc68d20961c8a125c39901021c240f080790d1a1a4c34782e50d76092c16380d312ee1e6c4bd854508d2348c05a822f23c51aee038868d0d1e413c35d8c02921b0e64075868d209601c4349868f1836355403085450142064c14782e319fa25dc1648b9718a52026075868d20961c240f08071182e34bc6878d3d00c2017425685450142064c5cb8071182e064c0758079189e034c05a86e10dc61dbc3b886d70e06087c0698079036e06c4147800312f202123e6c4bb01021a34348868f07de1f346878d1119b20e641e58ac90a8a463a3e6c4bb0d1a159c11847b7830201d23a9c2c321051b9e038868f1822324460146bd8dce02d2118c05d0d2202041f7870903c201e434782310df21af41cc87290b52151467683cb01b22b3423480b50dc61dc43818725041a0b14683828f1ad916a634885a88e531b3c6aa46bd80fe1a441f78d2f19b61af41d846f98d261a3c17281cf0df20e6439487530a8a33b46488c628ea71a343478ac912ee0f2c1638c448e531a343478cdd18a635540dd8545120d1be63468d2f189e336c69e81bb07961514488423180e21a343478c17183630448278399046111961619185224e06dc64480f3035d0fb6050819300e9092e34982e50d1a1a3c6298c630a8a25dc4bc828f01431a441f583fa810301c4324868f0ca6020406280b9018e07541258cc5199a303465e807d00ba0bec0d28cf119aa474423282bd058212bc65d8c430586007401d83ed014203448a28cb90ab207ac8d143ed890e0ce4265439b837623ba193c0f505f6017411786f88497092c03888088497192404080c71a4219442dd80c50d1e092c6d391930735092e04080c71a42192432885bb049607bc1f6832708ca073c37d919923221bee346868f14aa2a7c0d488fc87db192432885bb0d1a1a3c6958d9f1b6e169c52a8a9f23be06a423281cf11f9092e2fe8081018e348434881eb03e6092c14883ed0eae0fea1cdca5515720e641d985f91a72299c8ab8aba864f1a3c1cd81ab87324472040c08100e21f32040c081053e0c9c8a591d11a0200ec68b805d034a0d545678d7b00f21a3c18082c1045235e41fc85ab0356328407a80170d721dc43a3915e835701c461180810d1e0c0416080230dd606aa193c68f01020c0416080230dd60c9c2fe4397872e34d2193c68f01020c041608023064e1bae076839f8972032a193c1a50d1e020418082c10356092e0388c3b0d4630d20d6c017064e1b6a0d5c0270046192432981570306144a050d1870111020632886490d1e02040508cf103c235ec68b8d33159e176c2dd8d790ea616ac0d58afc814306b466280a101ed06b60509148810344ac03881ad073e33c4375880904961a3c1cc80811a3e32ac6d3805d045e03d452b86010df3333c13b40818732092c48680e507321a3434787b7149e295c23486a10bb611ac07a8d2b045e069c0a786fb0df21da43b686c10e521c1400b82ab035e00bc04082c3036e026c63448099012308a486c0710d1e447461d46eb873e33c40d6824b00e2305c6878c9900ba03d40a786fb0ed21c741468cb119f10e6e6a0868d0ca219243478d370b760e6c52a8a9f15720e5c2a3869f0dd50e7e0d6839e90130a446ae472380e21a343478c23209e467a1cfc6490ca6028428e41ad921a069467881ad0c9219442dd872301ca1a3c1cf8d7b1a2e35e456788090b56176c4d6439f8c9219442dd80e500c60e641cf8d1f1b26369c2d58aff0e8b0ccc065439f8732192432885bb0d1e0e7c28687450bb62bf48c891988e8b192432885bb0d1e34ac6cf8daf1b6e114c2d38ad6873f0e641cf85db0d461d121cfc6490ca216ec6cf8db30a8a0e7a0d6c90d034a) (ReplayFast.packedGroup 6 0xec04241ab802e46e438f414b81e2056c0a340f780e2307a05ac0c70999028602d805d192d02060388081014230341448cc28143020403880b5014202048e1869301ee052c0d5828905060b8c6b3919507321a343478d451ada15144bb82c519fd06ae0a5839901ee028404091c300e206ac1068281183d08360388c1b0d1a1a4c3478c1305c609da0d5c07120b5052e04091c300e2305c1448d3081ef02041438071050a307a050c0a1010201c405acc2305123572050c69101420fbc04091c300e202d46178ce907da010c8e180650d260c8414182e2816b1a4405083ef0102470c349868f01ee02d40a5828305c608340d58cf31a1a0b143e1414b83c21a441f791c3120644ac3498d2f1a82336c25780d907960a0c3178d3f0c321f8487240b58102028434883ef01ee07848e189032256019434983110976184430b814b04e20e6418a828905060fec171832706aa0c8405a839719ba034c622439781b20344629432181ce0c8403a4355895611a4673432780be358a190c0e70c92194c8c281cd2302063c28c40b5816a1b843b786d70642337467e8c53037600ec1648084864325e486743158d1a1a4c3478045008645fc0248c6f094e241c4848467120909c66978cdb18b634dc06c805f195d052e18884bb0c22185c07381e10d220fbc8e189032256019437c807f019607dc1fd85450bfe33b46cb92090796036402f8753226903de8e180710d1a1a3c60b8c1b1822157c1cc83cb159a2b246158467158e30e42508ac5089e309a050c08100e203dc040807101420694040828700e230ec03891c30356305a07bc287184502861438c2e81031a34138904b04e20284666807d0102331466880f70d46335207bccc5062a330c65e8cc10976334486380f700e2303407180610e121904328869303260a3c1558cbb19a61664663858902960c840698354864308ac02e8c6d219e168416283270c29052e66084bb0d26185c0a5861106420c7c18682e3130d0c5665e8cc119a2431c66280f700e23034071805d00c21c2434883c907d6064c1478cbb062a0d565cb8c42864f0c3465f4271814232f402e8ccd00fa0204662870919820a8c348868f07de32e40ed83cb01b209c46788cd5095e02d4370876f0e5a43448fe82c30bee362c15f4271998a32f4151827108d20ec2138c0d903b601f41388617029509c606c81db00ba32ba0a5c05d09761844305830d0b424332050c0810d1a02846bd814b209609c40fc91471afa15146ae80711846038c03086410ca21a4c3478193051e0aac6bb859d064e0c34160801d00e90c9e6808d470d1a1a4c69982e3058a26ac2c48d8085570124823414b814202046bd8ce302960d545678d4701b2075c68b82ef00ba01e46c085a5138509c66be8545159e351c32886490d221a4c31785b31b021864119414b9aba351c67180d91a2e0bbc02e807118461a3c0a584c1051e340411582ab0c2e1c4c06286150b4209c438b876f0e5a0c9416182c522510aae34690508297338c0eb80711846018403c868f1afa12b425d80e702960c341608add003a1edc0fb414b80e2308c25d8d4701b2017417780b50dca1db438d8d3302960a3c872414b85de017430b860b0b4211c2050c68d0296412c05041ab8d1e06aa050c0a112ea0aac0508081064e17743518d230ca2192434886930c5e16cc6d886190b4a44f41d98afe864f1b3c6d942ab8d2202041f5814b01420aac5ea82ab0bba194432486910d2618bc2d986a31b6218642d28aba862b0b2c06990d0855717741e4870903c201e40388c3b1b66064c14791f3055631a402180710f3630ea155cd0d01a60b2c1cb4277858a25da0a5c0a101021c240f080790d221a3c1f78277018a052c68f8d4f1b4e33a402e83cb01b2457452383990c0617e469c92292269052e13b80b9018a1a4404083ef01421a4c34782ab0ab207cc18a82bd058208c40a58cf3064e11041d9862f0bf229620a5c2c307f61c240f0807902960f2c06c915d08d20c9c1cbcd2b00ba43420a5c3fb0a8e1a3c6ad8327088240ec1d98a4b013218040a586fa864f0fec2a3868f072e457218ac69107de1c24347820d062a336c0d58cf2862b0fec1e580d922ba11a40d386a085571a4404083ef05561ca213bc08101421c240f080790d1a09dc68f8d4f19d20f2c06c831518ae36842b384a9064d0c566a78ce9079601c461780610d220fbc18a8d3907da0e6406d839f08c909de040868d04ee412415543978bb20e5c523432780ba1a3c06482bd05864342155c69101020fbc050832705561cda193ccf30d4633b2155c69107de0aac0f0807901b2017438484af016a1b943b687490d220fbc36784af00ba45ac6cb42ab9b6615141d842778d220fbc34686cf20923552125c05d04e108c6349868f221a0af2106c68f0dbe475452b40a181021a4c34780a1061a0af41608023046e0ba410680dd22ea0204050830d0d1e0b041068229003a1c243248653018e07ac0f786150b42468c0f58071182a302c02e827101ea442a106c08101420c34328864921fe08320a5c5a10452008c00e870903c201c460d8d111936017407a82770e3e1d8403a86fd02b2052a106c693061a1a3c15e82c1046e0ba401182c3055e1c240f08079046208340388c151822254402e83cb21a108c60388c1b041b036c8ba40a183c2)) (q (ReplayFast.packedGroup 6 0x209e32b8596904b0c2c1e2481b89ae13fa3c3c68d00fa01ec41287871986209a3c3c7871056197c356881b0d3533e6346869a99eb1ab434d4cf380ee01ec678c24905a110f631c858e886710cc00f843c99db125c2634ce981c2027a673c04f093633961ff843499c7425c325859899bb19642ce4cdb8ab615b266cc4d70a01335e26b850487430ecc1d04ca181323282669c42b0a093346296867a999f1ac41a1862e8fdf148c33d47878cd21fbc3c3867a9003195c2cc859700aa100421a47878f0e147c2938801198f13542804cc5885616723c3c7871025330e2fc85e28f0f1e1c4008cc18a4632c23cac57d0b2d1e1e083807900ee1e1c0e287948f0f19a4094903f0f0d32ee1a58368997315fc0164cb780f201f42a6c55b0a9932d603c807d0a9d32c6334867a995f1ac41a183f087870c2c1e14cab8d621a6a654c2070ae1329609985048fc315fc3f04ca183a607e42b84c9f89ae155a64dc4dd0aa132661979168992f147c33d4c95826a0dea649c1290a010b3e18e82ce992304440e24c8f8cc61a6a644c2370575320603e8077091931ee03e807b18e931de19b83ea838701e403b82030385206e03e807b0bce206c4128c758aee1792639c1350a01153e269854e98df01743a6916f21e245dc006824a98db01f4257873a98d71b643a34c6987f2115c633c44518c707a40364c6183de03ac1cf4c5f80b61d7483b814e98b7449436b4c59837e02121dbc03701ae117403642a385e20f2c83f82a3076d315e01b8451088a07a40354c5380860272627c4bb0c1d312e2b18552989317c42534c45817a02ec3084c4382ee055a404c65d0476202261dc1e5028d261e162822d130d30ce61981c9044130e604c81ce986b00c40dd808698670f8489381c900960b7c16e8aff0cc6309a361c07b05ee1b0a617d0c904950d561aa90f504dd30ae4868434984f0f9c34d4c2389aa13fa4d6c2df1359307e32586849837473c0434c1780a203ec1b98177027130560f98156843b05f410e4c1382ea1b8a608c487010d3036316862b0d35302e067803100d1301e2a181b498070e640f081ae97ab0eec0654bd3860a07d43754b978bd21a6a56bc1f515ad2bfe09d814301fa0dd2575c3f5088511c60f8806308e12b76486843895af0c4c8334acf8de21b6a566d1250e452b2e0a390750d812b1e1a6839c958b1b2c1fd4a59805610da52bc4ed0229241e48386ec949708ec1364a478cca197c1c949c3808e1b8a4d6c4a3013d26ae07d8156930f0bb48d582ac877b0e541e483bc92f71b1c034497980d225de3659125029125d689f8146921b100c200865c92130c4c1e24907a24a051a482c6ad20a9240e07584c8901309b43f0c57d00591f36269841309dd1f0e13a87b7a2b611123b8c0f5029d002603e80088edf0174636476d80ba48923b5c05d13851da602286e28ecf01f46c3476585de342a3b1c05f225d1d8617891fc836707b40d941a785f6069a3aec4ad22bd1d6632f906a8eaf1a3c845414b83b2052a0a4c1d902911d4e0ec921c8ea301dc652474985ea34ea3a1c071209d01b602c806c80d30164034406f80b201ba035c05900d506be03c81ae84df0174137408980ee0222156c07b055906c603c81b0836b01e40da444780be111a222c05f0889021603b808488df01f4237444380be110a225c05f0895112602f844884e70174139427580ba09d20a7c05b029d053602d814c828f016c0a3446d80fa11b2043c077010d022e03b808a856301ec158447380fa11ca39fc76d0ec51bc63b686f08e771dbc87446b58ede1ad239cc76f0ea11cde39d87668e6b1cec3a147298ec21daa393c7610ec91c963b4875c8e231da438846b98ee21ae238ac7710e7d1b163b88714802f1b1400b46c18d82005a35cc6b9002d1ad635a80168e4703d402d90da8883075c220471fa34e43ca38dc671215d1c5e32f90648e270144843468b8cbe1a2a384c0eb20a51666330859886f319941bc437b8cca0dea13ec06504f90ea634783a88a03198c28045518d1a15422a9c68d0aa51556346855482af018c0ab45978cc2165a2cfc6610b3d166e330859a8b3b19842ce45078cc6141a281c6630a0513fe33184fe8a0b198c28243778cca0dda1bec66506f90dd633283748d0b197c34246898cbe1a22343c65f0d0d0eae34783aa874f1a3c1d345578d1a155a119c46104651c0e0bb90be8e0319bc34146fb8cca41ca37cc04920bd1bd603290308dd301c461a46e780e230ca372c071185d1b860388c2a8dbf01c460d46cf80e2305a35fc07118291a860388c128c8301c460845ff80e2302a2eec071180d17660388c028b5301c4606455f80e2308a2a3c071187111c6189917488d305b4105446583d6018c0b990fa888301e407981b9035d0fee06b86be87db018c0f5817b02ad0ec62f882e287370bc406c83cb06450e5e8a1872486ab078402e91cc864f056403ac04300c2036c03a43218ede1bd40a4431581d61332154c56709ba1552151c7610e7108ce04083050d1e0f1c06383bf0d1a1944324823305460d0c3088bd70b660c5415442a384660c841514233810244246618081060a1a3c1e380c7077e1944324832106861844119432181020c1434783c703ea44243ab43158bf62f4a13bc73b0eb108ce2d982a90bf208ca138c76f0e01083603b80d30596) (q (ReplayFast.packedGroup 6 0x1324896848709263c7c8b488110b56467c79151b192ee48528d6d12700c201946eb81a1102a37942d391a98b9a20448c2880e834306842b547dd8e9645bc83a91770016051a3cbc2070fb9068689380c3017e018c28f852d0a42200c28d856719b2449c03180610ad6147c29685210a5e15bc401878b03f204a40d0838b0f2d46862fa80650b4616d43c28207199e1f728a3c821225a447272ace6b089e395288ec663233d199e3c5867b215a19f433387850b9a4472894c57b0b3120662e385cd1031446e32b864b0a311f9601080191afa04fa3cbc79704061f92815cc6d0d9540a63399146a02b030c05b845108aa407481584c9090e124c8b490288b7316e44109127018602dc031851f22f606442a08663223611448d084cd225a468c80a8f86a237449c2a086631042030c05b80631e96133489691a31f1240560b083c10f1516e603285b5224e018c22f845d08ae46a4811917b032240547a2850b02c2446c2dc5023a04619cc89451a99042030c05b91a91b2a1334896919ea35732ac11251a99042449c06180b722f636147c284cd234f44b48d151a58d62436a8d1ccab22d546867a6917b1e8d3b5e02b8ed703b244828b4c3f90956030c05f85a10ace150c8b4844aa33f189434d45b98f1617343c145b58b72192c2da516b817e02dc8b55199804a006433186610872320a8cbc0312241465622a8feea327449c2a084fd2323464422e84511fdd46467f384571fd5463e41080c3016e13340328d6100c23d5e606829a959f06fc5674e9f9d3e3d5c0de8eae9d3f06fc0dc8e9ea30f018c794815d1de5334e26a8cd2a30b19cc88d51818cd21a928bfc025003217a42f38436a2f7064427e8540a2d7065c1125169a33611b28b1c3f908d9440e0ef91029bab134c2774821818602fc030868d0ace1ba23d9c7a10f6609244104dbd9b7a37546dc81bb1ba536f66de8dbf037a37da6dec1bf037236f2567c087159e04528b0c5e908fd319e00a800518cd457e2f38596a277018c030913aa2bb1b2c3aa8442a2b317bc34d51578ce242ba8aac10f09ed450e03191430a35315e1fa8c56a2a319c48a3514b80c239a42d58e58a28b486c1925127a28a19c48939129818602fc03191290acd451e03184d50a31451603191270a35450e06180bf00c6159c338912989ba14626f6ce3b02c637b2893d129224d44ee76d913b1bb6018c030913d82b637b289dc0631db601846ff4edba27605840b38edaa2773bb40ae8f26a253030c05f85670a16197c89486810d1a44be34d912d818602dc266912b8bd21322893c671224e44a606180b70d0a1ab4266512780c21ba45cbc65f018602dc34084cd172e132276bc06500c605840b38ed71dba169c770511da2361e0a66eccdd06e9446e03291198af616da886c2ef0edd1d8e3b1824aa217195c32d8242a2130fd42268442a20b08ac87fc2fd049543f606380bd02fe089287dc0bd0176185223ec49b07fe11f2874c54503691dc60ef8770a1cf137c203865ca1cb07940a74c4b88ee312a86fc4bf080e11fa42ec85d21be20e4087892aa1bf042c08888ac90bb2174472810d1431436e347869aa1b317241e044f3882e13cc31b858ea1ab18e41b550d3882e43362bb858aa19317242c686310cf1431e0f68d22a183419c31b85dea17319a433b44eb8c6e13ac2c750af871a36da845c1cf039a012c04f50878af6165a841c5c1210315d42c54ce58b32165c02a8ce4a0e717e4877506b86b6048c1bd50678ab61522832c5f101320b9282dc04f0145413e70a904b9f46411e2288fa4a07f3e647d385db1f5d40ee083836aa06309641be4c2f985e01b27a9cfc51d8e0b1c7e94ebb85963aea777c6af0e353b963578ee38ce21a12755c66f0d0936de35786849b67179c34d4db19dda3b8c0dd8e7a9b5f043c1b44da782220da26d2c10703a136862bb858c9b3f149469c4d9789a6149408784f09b27135c2aa4d91806231a62558c689b1715ec32e4d77854e17826bacd751aed361e269855b207535d66ba8eef037a3aaa6bbcd771ea5360614683f09afb199434d454b8ab6152a6bdc4dd0aa935e62e486768d0f19c429e86af0d0d35de77281bf1d3535d60dc81bb1cf935b630090b69acf0a9c1ce423f847e090432e4d638cba09041d6447389560fe4225919b08e51ad602e822b0d69356e25783f90b56112a6accc9b0909355603e84ad0e75354e06980d91b7d353e1c08d4d82560df206fc0df05ae027a6a4c0e91a41351e18082d5057308dc15c4d458b9a0f026a0c5cd0b922df269fc66b0cf12dde2e185c70b7e2dda69ec0630a3531ce26a8c7289a3147426884ee9a7715dc2c74d3989a613c269bc31d079934d60f682249a6715d42bc8ab29a6315142364d2f80a204fa695c0bb044930460678031214e13240db8c1094af00fc52b4d238616032a377c45b09da1bbc03540f581e203d473746ef8dde0452690c1ed0195347e02d9100835f03c40de81df12ea1c140d74d1d845a0b248e5439785da0c8c1cb91ca9a3312cc2d184449a2f020c2484d118bc2343e1d7829f074d343631886a49a170b7c683c0df013d340615385f91f9933fe04c81d299fb15d42c6468b871a1a2a415c12706ed204e12c8374901704bc1c0837682871abc34d413d8286006c09e47878bf21a9a2a6c81300fa01e43c3854d1015) (ReplayFast.packedGroup 6 0x56c0a386fd22661bdc0308e03018602dc26484cd0c2e20444838039007e372c2508e4c920f121c36c806100c637c407880651c36015c3f28dcb0942393424b89071cae38a41fb8802920f02dc00c809b058601940308e1b05ae38bc17780d906491f960df87e49023121c36c806100c637c470180f100ca386c08380c100ae008c0db8cff0ffe372c25084971c9a395c01f83f710060aec714480380f608bc35c47ff80721f960688086844f01841138e5918521e5e3708781a2d611f61f2912e844f089c29385210a3e450c40a422780c237e403080631be2057c08387810f2e372c61486e1016e006423e809d01361f942f8869b07ca089a3f2c06100c637c40af851f020e380c0ce81b90eed11f603080631be2057c07881df028e1bdc3ce91130f2e372c06181b7022a06c401f8e4d08fa395c2a28e5b018602fc2b3479780c2018c6f880f11bf2077c48385dc8f03147c0318cd90a361564893875d8ffe14b440145dd807206f408a42058b721a6a0d0c6570a09064606180b700c206848cc85dd0eba133489687e50f0208146ef80610dc2468c7018e5d0322019470d8c051022189472f85a50f2d204603086e10d351e5e03285b50c5e20443c286b10f2d301603086e10c5a1a6a102c781225a030c05b84cd00ca018c03084b10bfa08146ee8e191bde394c0c891a303ce169c7008c051c5a18a42da8e5523422042602c5a705de0364637844b001e005488642058bfa12c43c080c3016e44b4266806500c601841fa844f1bca37d40c891a303ce3824710919f00ca01842da8e5500ae0bf42d588110f0a1dd4225916f040a45da407d1ad0a811f963ae85dd00c240a471c478980ca19cc2db45fd8ab2018c2fe478180c2008400c86650cc630140c8813e8ef337bc2278df48ebb44b43c4845d0eba01c48cc80c3016e13343bc8dd31b32468c7c44779a25a1e2422e875d0bba46648c88f1d018602dc266807100c606447a581610ef21a0429c87e48ef306443c0880f0a8232ac3bc82030eee04d41c94dd38bba464269ac2cb01111e2e1eb8d348f1317743ae8fe723323c540318f451b0a01c406180b7099a44b43c4816123463e123c4d017032236143c4878b0d021a6a3c4c5c70b9e17343c287890f06356e2f390868ebb1d740ac845708a201c42ee919900c6464478c8d5b02c23d1a6adc80f018602dc266912d23463e1a3aec5dd232246642ee845108ae1d740c88f188ebb06842ee845108ae1d740f384b10efe1dcc03280571f6e464c7eb86290b6a45a480f477f818602dc266475d80c63d1a2eed1a9237a466473081a10efe46f48cc875d08ae17721f1c3e30d3517763ae80610bba121c2589023018602dc03280631e063b842658493094213340f38f1f1d1201f41fc8031019e374c2258d5b1e4618a478682ef1dae468c77c4dd3819e01f40328f030182015c011874722de1b648bb875105ea0b0c15d8f088ebb018424384b100ca015c6eb84931bc20fe46f285a70eba1d1c8c6846d0a8a374a730c1a10ab20094010801909fa39840c88439027e0dcc2cc8f0180c63b7632b864b0a391dfe26580610dc246f481191990342156406180b700c6133426484931e423b7478d81e7095a3c0427c85570a76018c76e80611bbe1b848d18ef302c21dfc2ad87809e03018437080c3016e132479084a11d0201dc26590230d36018c76e80651e0201846ef80c3016e133402b86810c5a1504785815923253c860c8917b0d023c828ded023018602dc032806101ee46ee7ab84cca36b196c8d3c64f0a3938de71b8e3908b63f9a71bc455089a38da8ccc1a11a7b156469e519381ae0bbc8c7c73b1a3e1b2c0018068a20f114c22c8e4ca04b030c06080252246441c0405013a04a404c22f9016a04b116c812501d88a2115c22a901ca30b08bc3b7517f84920db26c4d0231b11236e17a88da8997030c05b849f22fe132a876c1e521d945a62d58784a28f39742268e52a15b399472c5023804a0064331866108713c8627e8e610fc91b2636486ce9cc313f42dc480f804200643328663027d08ce11986e48b73009400c84390bda10d20d0c1a1224e2054730851f0b7242b440845b99cc2203c0d08f210b72449c06180b700ca01842da9023205206442a09147099940a671e844f1c6d408e40a806122f6466471e45b9804a00642dc919109fa461421c4e619cc206848938815205220442e391b49cc3203c0d09127102a01843ff852720463984732ce51089e399a730c1a1224e20543ff852700c2408c732880f004a006421a848700c2124c730806500c2387c73391690b4e2042811c1a1224e20543ff8527101e208622b867c901f068489388151e42018440788210ffe149c8118e592026409622e9024a047449c2a08191231d208640781a1224e20547909023237620842e391910b722042410d1bb1e42408c33181a10a76464c06180b7099a1e0441080631e9605848d38f88a3770684893881500c2466472e50239846203e0d09127102a3c8440787ff0a4e408c8bd918ea047449c40a90252046171c408480f8342449c40a91a90856203c2e691b4a37318d41b451b58342449c1e08814a353030c05b84c89e433c840d091a8a35b135428251a99e3a449c40a91998b8e46a2790c0610bba068406180b700ca46b4228845723323c647818f21099a)))) (q (q (ReplayFast.packedGroup 6 0x88c0448681224e17f429c8204815f0f948b54057803206440448223015e06ac1fd847d0eea408c205819702b246a424389770072147c078806500c2015c6fd8e1d01a21f9425583f9159e1b5c39c8dd508d9015e03f80610c5637f47028d5305de12ac02b81df1bed015e02b807701e24402315c03901e2200a23ec775032e0564078806500c21e446e68dbf1b8601f4255862b08fa371a315d02312ed0fee1fd81aa88fb0bbc37e43fb892646a20d5c0af044602240cb8159032203c400c80c3016e01840d583fb03b21324243849708fa37240df87970ffd11f606180b70992125c24381d901e2018401f844f08fa1b643f28dd0887f191431f851c8357006411180af0c5606ac044819702b20644078806500c2015c21f875d09561ddc70c8e011c5a0bbc0ec80d922011dde030844f1c12113c0308e3301e2019403087771c2e0bc437e477781b20764078805705de44023aec0610eb91bf60ec86fc887f00640448775015e44b406080bf00c210fc34d83d907891dd606080bf21e60202315c62b00fa01848d484970ebb393c2278e628c5701dc0308dc9089e374223ec6f7028d06ae057808900320644030877f0c52395403285b50c560e4403080f100ca015c19c828b070a167c23e8e211ca6384c2d583f5007e08ac3ba81ab220911f6030844f10321ecc707443f986e113c61243fb80c238042278e08815f088c04481970032114422b843f015e1e447c340af887e006422b82230112065c0328f6d087e00640c880330446022407883fb08ae065c0ac8eb3015e0a2c7b343fb887e088c0448197003206441fd80cf01ae3a9a1fdd1a9090e065c0ac83fb08f91ad630b84cc88fb115c7ba43fb88ae3acc1fd86cd0db2115c0198087037a3d6a21fc19102b211f2057c22b00ee033c90a86cb224a445435a8147087e02bc125447d81e2241a111cd3d003211f4111912708aa11446c4845700e2030c05b8065225a133434d8fbd202a189441485ab205911f600c822308aa2082111c1910446041c031851b198e1564893875d0a42149c40a422388fa01840c8810700c6088c0ce8e070032399c2278e510f22373c0df87768dfb036468f422380c230c437380c3016e133411186b1225d088e06180b70322006423e84c9090e133403280611c3e03c404480bf044606dc4bc8dcf00722b1437b86fd0db243c404380d31c6218a4734914b051644147084ac580c2030405f8c3b078a39124bcc0610f22399223ec06118621b9c0448191017e02dc0ac815b1c0e11f411240898322041c044913b02b2018407b8063158a32744bc4ac580c202240c8815d01ee0564083913b183a25e606180bf016e44b48d584cc811301840448065183a03dc06180b72375200e0ec87e50f2f25d436d4791818602dc35c40898032030c05b84570112033c8c88ec70d7312842644089832200cc034801908ae064401980c3018202dc032806300ae008c36686d923223eb47a180f10992121c24984a11fea3b1c1fc808910060b0c15d8fc4844f03c40a34019844e00648c882270322018c00c8f3f02ba00cc06180b70992121c2508ec3019e01a436686d9010e06f47af4019844e25e435c80191fb2117c7ed40198d7200640c882270f2e030c05b879109911e5e3cb80f102ba030c05f80b700ca329c562845f1f760fec36586cd224a1b6461d900507ae3042562c15d018602fc05b80651f722b141fd83d70d9a1b646084cff8926411466c8434994f3b4c22f8ed08f2f018c7a4845f1e951ae635c9023003201843cb46e183ce051a35cc019044e018437086b90f02404a602c31d07a52b1606b806500c63d247dc900305de43b24bcc6b912f125ee145859892f301843708977818602dc60684cc8f23128480946b9a0462b12206c45d1b09006611381910f223dec4bb8f73003246a44bc8f888033018c79480f100ca3dac08391870066015c01280191d5e01dc0678e9f12f61b6c043848705163d9490a822b0d9a1ae43ce840d022a3e14273843492f73abc0678107230e25ea4bbc1910f22089c4bb8e9f0322089c3c88977036e018c79480f1020e461c0328f6b07f61b2c8928c3b0da644cc17780d7016e006404d82c3079e0c8a4bcc45d09423e124bbc0631e5203c4083918700ca3dac1fd86cd0f3a1b6406b8033022a139c4bb8f8508ba3e224bbc025003210d424384a1010e3aba408c0f11021241e06a803312f120464bb83fa8f231e440ec8227102206423bbc1d30eed2046031816701aa00cc06180b70992121c7a5845d1e8a01a425086cd1d261b643f24791844e06440b380d50066030c05b84c9225a1334243890710221e44602497b806625ea602c48702ce035401980610dc2015c34d8c0d0c4a301422e80690d961b3436c87e51d7e3b5476682ef092631b47674c0582ce00cc7698fdb0fca473c1fd4791820e018c3309023194e361462e81d301e206fc56784170f21204606180b7099a44b426484a1092e2044562cd8508ba3662408c16701aa00cc03086e100ae1a6c606862510220bf4562845d202240ac0344ac585fa059c06a805720423f6c6368ac4920f030c05b84c9044e064403289071d7212847da845d1f75241e03180651e6a03c406180b70992121c01987e50db644fc0a44811a0321174813422780c2018c6f881911c72089c70181d901e2) (q (ReplayFast.packedGroup 6 0x148c69c867d179937ee6eb8bd88bc7178c6fd4e05935a28aa6fdca43146e29045188a1d194f19a465342d5896e0b526fcc57b1ba537de10181c69be315d42de858a9bdf375c5eb4c7b866e31ea6f4ca31143a375c5134de7943e26b450b4de19bae2f3a5dccbb9177d0b5664d81f7090a101c5f882b50566374c26680b901ce09f416a83911885377e37a829485ab0a6c16a82989ba719bc2d84dd18ce219725dcc5fb1771373e2fc860116f932fe2fc86011775310e20280290ce230ee0ab851c83ef130c0fb4b33805a0d7c4a0c4e10cb9245e088810f106907de19c8c9b090a0ffc20385971936121420280251bbe07dc47dc4c50566378406541f785b2121400f868f19ea00a40a083ff004a373c159829f08c213140658dd1122e250463a81f717522f1449f8be316d6134c088852709e107de230829f18ea1214014801f028207dc4958ba10406156c7588f59037a3bda0fbc461053e31d41598485004a032c65f81f7075e426c47d41f7966607da4a0c29f1ba5245e48b8c3b175a25045ef8be916da044420b852709ed30ee61d83af188535165e08bb31a8a2d6a621d09b12a625246a28920987707dc54a8cbd11fe310c61d8185072537463478cf51b9e379c230829f1ba1379e50e88e913ea28c452182030a4615c26f0d0c703d6469c1d44ddf892e0ba26eec2030ad92cce5998393030a30ec47d4dd789a6419a6e9cc7514c92cee28f85129667310c47d4917922e2ccc59d8b1d16522c3c088855b082e3c5a6e8cc7513b133d632f8cf48a97134c2a54dcf8566130c24280250d1e32ac32384c517aa0ea219dc33b05d1050e32f81429b9b03141124dcb8bf246026e4c2370b39178e63a85e294730cdc174475d8eba2e022f1c5e30bf228e26e1c42f04d216726dfc0190fe136ee31c8368978725540888bc29b1317ec85b4d858d62330c5194d79848a0db26a9cc7519862f826a4cbdf17d2350686c8be69a7f04441b64d3d840634d61d983ce99e719ac33d4cd584ba167a666cc7519862ed2664c5210a462de265fc5210a4631d45bc4cbd8a42148c5c14ca78a4635e2651c4171a7531ee12e82e898cf08044434c5f822213da3f5c0190fd531662e590d298a70c343174c438222080c7764c3b8222080c77a4b4984062d2250cca1918ea2872608c4f1181318ec1b44bf1861a18421d1c5e50c7215dc1d189e4972f14842918a0896ff29146618a428d8707843614b778b7e34fa5b9c415210511a606a8468959f079c62f435585f60d52562c0e70ed1177607985dc937f00ec69a49b5a03a404a4d6c5f9218125e60f190e892ef16fc6a04909860a3522483c03918b11d8606c8760836703ac0d947e580721f92414c1f1222d20862de8cfc903f07d4484481d83de429a40cc0e11359052e02d814a8ea3033c3a847a980f201f46668cc900f632fc8e18cbd137e335432886490f511a1e29c9150871f0e3c3434815890211fc26b83ff0a0920462d587629007007c3ffc4b708fd1fee2a8865b07591fe603c807b235d1fde260830d01951ece2bc85e48f5316ac2dd854c8f3f1ea4640807d00f61e7c2f385ed0f631fe466187fa8f3f1e7c3fb85e9103e20743d7c07d00f6330a3cfccf30f3e17c43d7479f98f61e7a3d7cc7b0ff11ea664087a88cfb172433e47a98f5217b43d88c7b0f5d1e5e33790ae8f27058490f479181ae1d8a3c2c35707511e0e1fa84468f030b141cd476398ce1d8a3bec4c10ef307d42b347779fea3fec2ed8fc48eeb106469d47738b9617142e78bf08ebb17ec2fc8b7a8cef16f42e585c916fd199e5bc8b7716e518ae87a814c8c1b060c03a460b81b6314a2ffc9b50832268a2fec4d70aa116e632e890d09a3160c01644cf8a4619da265c3ad078d11f611e84ce844703ec62142058ce616c20d5c1f10789064611a827c8113182c064860c80e347940da40578b5643fa00cc0630032015c038808908aa115c7a6408980c601846f984531be901c6031806100ae17fc0448019032201c460487811bcd01c6228807108ae018c03085ff0f023cb20c8c0570032064408381f90356114422b8071040a074c03180610bfe030c05b8065225a133434d86251d2a3cdc7a785b5037e16ac3c9420588a2115c03187911e8d06ae0c8805700c601840d58dbb037e07e400c8107018602dc0e9912d099a018403180651bd230242ff869b0c4a37d42da85a70f2506ae02b801900c2018c3c8877880e3018c8118ca280af08140388057044602240d5878107f7198c32f85408357015c0c8820502ba1dcc00c845708a206ac11180f1020e030c05b8065099a46b42a091271f0e3edc0f384b101aa204468f8fd705fa18a480f42058356015c1118191011208140ad8107101e11f45cb42058356015c111819107f6150489382050ab23c021fdc1072359081603085390f121df489687850b2e1e0c20b85c11ca506ae81180570446022400c8191018602dc0328061035608140ae847d07f6134429c84cb0b7237ec2d38829103210ac26445b9a0461e02265c0650b6a17f426585b88bfb030c05b8625099916e623e90230d35134623e90230b721a6c340854088fb0184812864087f701843c08e08840b088c10285390112088c102867f0816015c28f80630efa449c2ac84d0840b015c111851f0ccd06ae02b82230a3e06440ad86672046) (ReplayFast.packedGroup 6 0x383e1e283aa89e714a42794e058e4e1d326fcc41916cd32e62cf8599085e32e2668c66919a137be1a183ea9bd32ea42e68b569bcf14b44fe47fb84060f4a1d1cbbf08ee1fec2a886570cb61d5c1d4859d0616126c21782bb039e0e8c01190c69bc319643ab47598a7a1d626e1c6710d05366e32c85969b17043c41b4d85875e1aa21d1c08f039e0e8c0e84d499bc20daa6a0c65f234933e632d83a68e8b0d143a24ccd883231d424782c90ee913d61e0836d06d2162427a47ff91ca1ffa653c6731b1532962bc86010bbd32862fa8cce98cf40f42a847f18fe20aea629c083091d3026122831705c52f6e19c8b6489eb18ec27a4bd786960eb25e7c0e101392f1e28f8c10977f13942a84bbb80fe0ba25dac41909152ece5bb8a3a975b1a3c67a4ba1882a122a5bec11116cf302427a4b6584ba0b8a061c0c3075a191c580c68f16012cee1e283a69603125c60682e495fb01e403b8c9095ef119428d4aed896e1332574c20303fe22fa572c337052a0a5c1c586e291ff135447f4ae3824200b247dc099056a00945719035096e23ec0e74ae3803e363a56cc2010ae128966338912940f14b4298889693cf130c24249e5818e0f1247fc49309fd23a629d8138905f17242e58b828feb172c2c847ef885a32923ecc66319f11efe00c87be8f6700643fa45e380321f620fbc0c702ad030e64d81f70132030c27881d1039e178c0b9818b0a35178e697813f05d200748e244f1804e00a416080c90909133e06280c70bc50b56014801f027d030e0fb8c9b053e11843d982d50fde133c3f782d5053e030c27847ef85aa026414f84610fde31ec14f8cc3053e31d45da47ef8fde13c62308bb2899f030c66642d5952a0b5427884cf018613c4230882f1bae35045ef482f89e22f3486c8bd6899f133c4178bbe899f026463d84ce8fdf026463d44cf88c2133c6eb8a070fdd030e15a809911d1009601280c28fdf02644608217039d133e5e68bd70cd217242678bc689e30b543f78a9508c2375c269809917d20744083867109e2147c28984b71a911fce26f802c8fdf2e8c5e387ef1942041c60847ef8a422d923d9cc9b03ee0ad4159829f08c223fc4f287ef13ce1ecc3f98ba90cd219ec50cc52d16b11fce14f8c748f6719a43f984610f66375c63a867b17ba147c33985130cae0812503c10f2365279e3478cf508c2279c63a8bb693cf1a3c2308c7519ea11846eb8be28fdf0ad447f829f08c2279c3f78c7517411fbe334829f08c231d43f78bc493cf1a3c67a846118ea2f424f2cc9b03ee026416a846113ca279c5d690670c760744083836893cf279c334889d0cf5279e269868f19ea11848338be893cb1a3c67a8ba3129f2f6433487ef178d252e19c82e8926f29147028a34841f083c065492f9bae28d23f9c68f013212fc2428025098a1894065869b0c8e073c0f683a88747085409f42d5856a0acc14f8461074623fc59d892f0d1e198434d82d50fe624dc6fc86b31bae361249bccc30f6628f2497c4611bd123fe3478661013232ac474c8ff084e23a4061c0c3090923fe25b8597080e1212474c427085e121401680bd018e07440e7811904490e8e14f846114320e8c4748c751bae28b2474c461053e0e8c2a7cdd714610e8e5138c75144907de64d81f7053e11841d1892f11fe24dc474854e927719cc289454f98ea330c5da894b0a9e2be249bc29f08c223a463a8cc3179d23fe64d81f7074624dc47f829f11d224ea4a4c6710a2524ee4a78ae515ee134c08884f5082e2b6249bcc9b03ee24ec1d1492f853e1184474892f18ea24dc4a48ae3129e24aa4a4c8e9125e118414f8c75126e24848df89490f6616d44a3494988c20a7c63a854f08c2375c5794937974224dc4918ae8925f0a7c49d894915ca24bc4a7c1a9235d2526474893b124246fc4f289e71292254c1e085bf0b6a253a4f3c4610a9e2c0457b83c10b7e16d457e49e58d5a248431783011b3524ee576893b1746248e0888a68924312fc18685e28747326c0fb83a311d319f416080c9090a23962038ca68fe7330c51447f18602314a33ec241046e16621d1c29f08c2286433e8c750746279451281a911c919f64f38a2711d2153e0d4854e8bc70b04015848485ab28546f38a1c83ef0acc0fb82d50bc60a7c230867d0fe21fcc661882f8cd22d6c2e786788fe7330c5e047f196760a7c2308bbf0f662f6c5dd467d940e07dc64d82d50bc60ad414f8461105e1fcc6618669124615ec6e1867b0a3e149c2958b651242226c3f8867c924719a433d852716f6170c1e0489d8a46149c5b647f388c237bc5be857b1b8632c428f85270a56248c5b387f3113a19f608884d30cf92df6334867b0a4e1ecc5be4dfb8a46149c5b74def9bde2f9a417c2b5053e11844178cc315812f6e2bd820496ff0ebc353482f88c22ffc5ed895509a604443d98bfd09e2147c417857b1b862e1429488d70cfb146c0a886730cfa00b2503c1f7053e11845038a1d1986287a503c461053e07dc16a8b7f1bf6330c6588527140d37ee230829f16fe32c42938a049bc318ec278467d880a19f26a9c51f09e1352626f8484994f0ffc2cb45e385aa07dc64d829f08c2178a59dc4bf0c2119f659d84f08bc7178c33e8ccd1767354c6618c751bc119f633e8bbf178243645d9467d9a9237bc33e8953194e252233ec1111bf6))) (q (ReplayFast.packedGroup 6 0x230646088fb17363964413848f16e923065b688c11daa36145ec48c1904e23045f44b9b88563b3c8284b6185021a1247dce6508562d8478588fb098e198434785e71cb646945cd8b69165a3c3478ad09d11793c362978ca8973717942338a8a91f73c2c7328b61173623ec5ec4b9b8816156c5cd84910ade01fc0fc81ce973710ac47d8b9a9e1739942158b611daa3c0e7818f09996214c4296909d112534462bc86011a2242da781c5e508ce32c477bc5310a5a42744474ed58cd219ec298852d213a226a732ced51cca3b5e5b68aa49dab36145b04ed3875e178414f83aa9b0b156c2b7856b03f2147c0e684ff020e196c1b483a90c6a3612768c46719493b3e2f38be69d9b0d2c1b34e5b8bce33d25b0c8271cb62f245b08bcd11f62f2a72cce5916da2f2a75cc6570afe39a62be8ae30a09396e72d842b1556123c4138aad1bc223ec5c84e5b9556123c4138d7916eb2dd46f08b6d172137862fc84671d7240e26bcc5ed17cf165c6f0859e96eb2db45f5448f904e35e4205842b1cb62dd42338be719860f041a585cf06ce123c16489949cb72e3c6cdc46709152f9e2338cc3053e0e9c1d78eae96eb2f345a64b6d89aa2dd2460cbe716da173c46090b89af332c472d851f0cae141c2cd8b8d820e35e2413ca9b1b363b3441384671505209e34785e719ea2abc2f3882708162e3489482451cd232c25c6cca509162e32413c5e7104d3b3634785e719ea2fa46588b6d118314cc84e88c09b37179c2158d9b1d99209e4138e5a9d9b179c21587570b3d3b0e06281f5068d3afe33085ed21b52f362e783c08bcb156c83386370c6617945e686a89d733abc5e6c29f17993ace2db84bf06221842758c63906cd3abe2fc85df0c621a9a6d2c36b05a201fc6d24ea78a7a1c5a74ac10703f2073272ac51f0ad538761d483ad061606aa3fdc31d0ff5374e2bd859a9a8b0c7430f4bf38d1e00b41ae85b896eb14e427f4b5185960db251bc3ff090523ee26a88fa89d313a42e485cf16e913a65f985cd1701101e21584050cae3952202c42b018717b42cb4025804a030c6a28b510906101c24084bf11ca10145218dd309d1101606180251a8a2d4424188e50902101c25f8675040a28da061cd4516a2120c20280250186387447d8ac096a300940618b511d272b045558cb10a5a29e2734c36d0a3e041c6634e0f8bd6436a621c6730b71279e2bf8596804b279c061802516a2120c20288fa96a31ab433185e921b52cee29c870093cf030c01284d711f525261248d3a91f714e44a440259a8a0094709463b850e16d2265c2491b91009626589e1004a18ec6a280c30bd2198c47d463b8186132c6a284d508c22d4455b8577154a2abc31d8dc911d309244b84025818635147078e6708c231d414f802509b2279c242402588c2399c63a829f004a23a421683ff090a03240638b3b188523a627f8505096e23a42424e0f899635145a88ab6899735142658e129603081c2b649e7818e032470744cb9a8a132c01589e68997030c6a285e90cc639a426588fb91f62c02734c0c31cce351434784cb16a2198c25b9045098a3034242801f080a09b42828129072633e6371829c91ff0eb484483a88997030c70e8d4508c22d444ec8c75053e23fc32d84d919f2121406480c7099523fe06184b7208a23fc242850511d300a400f88e89ccf198c2f491a49c3b351470e8e668c7718ec8334e6789060ffc2028e5b0185398673083aa9ccb135472d4b3b86ba2cea730c29f0bc938760618e1d1961396e27f85050a3e041c7284e598cd219ec72bc51f184537261b58dc90b1d395664b84fe9ca715fc12985989ca346e433d47ff8bce1ffa719c57f04aa16620e0c10b038138c6282840b1a7538b6339865c9c3b147c47f4de980a610da6ebc51f0ae1372620581070a0935162fe80c29977041c65d4bad89ae2e7e02a80510a09030e64d8b511c3a17a45d680c3173e3512472c5e711c92e7e70e8b9f0d1e28ea5efc38d06860a524a7c94f05752ece32390da973f326c5a880c319362ecc54c8b9f08c22f7a621c0c9018e11d401683c506be0e9a5efc5770bca0a7c5ef8de907812f7e2ad90a9179b0ebc1d54b9f973e32c42968b549767030c5484a37946e2ecc5214b518bce38c251dc5e919e926e620289b8941f10646ea40c38186326c2f48e128e531ca43a640c3975a030a4dccc430a7a144a2a7c419082e2d42274ca37141e28ec5b98a04818713a464d80c31c66153a4a7c57f1b91153e2308bcd129e153c6eb8be9137219a45ef82490cf613b421ec43d06cd2f5e2908bd689d32eb42744bd7882e13ba274cc9b1c6613a25e2cca5145d1aee30086ba925f104c34ec5211ba915266eb8aae89d3326c230892f09d2134c5e28e2d0aee43bc63a829f0a921a745eb863c978b134c3348dd7154e15dc27a8e51196113a65528669178a15dc27a8cb109d2394631e836589da0d9469d4bc599822f12497ce51125e134c3348dd7145a15dc2f2863d053e2f5a728ca23198228aa727c249206539361e283469c8b0d2c1d340c39936030c7094e39853e0b9a719c8e5090a130c2414bdfa2fe26bc6eb89b8979b2f346eb8bde9c6323946c74e2f85760e9a716cbe31bae2f42714c2491b41387e06e809a9c3b326c7094e198c7e190c2d84e178cc24692709c4b70901384632786590b61) (q (ReplayFast.packedGroup 6 0x23fa580c125012a0742518c38d0e3528a62e5861a944f15dc2f04a11930a38a459247c78f8e23fa4c1c46721dd253e12483668d3b043c8bf454f8b8233f2245c415091634ec23082491306364c4c2448f891e153c34e8a78891f0e8c53684191b350e8e29084171ba90a8e1c386fa8473041c6a940af847202bc24782a30746123c11c82a3015e326c761894f0f92196c327835f0aaa12f423f801f1e0204fc29e851902ee1a224a7c0af19360a8c75c86610d1e19c41c784dd0ac619742aa835f129d123e2478a10943b14bc5af49f1818e13224f6c529140127461c2882a92b70d5c85a4957870220aa3e6c52516011e9e25e84808eff0ebc3c2448f8bda0d5c5ad42578f3a1d1a11cc7cd04ae1a3c8ab89d11dee396c3bf8427091e08e451889f112b6372c5194239a2ae274477b868f1cb61dfc213848f04ae02bc11c8957143a287c6e589ec8473455c4e88ef70d1e396c3bf8427091e102c12b8239144e25645148dcb13dd08e634e82570f4e08e2247c5ed091e2f161ab83ac93a32f1412b8a1113a12f168ab8257015e121c4ff8a1186ae02bc7814a0b826209ac1bd4a05870e1a124ffc9ff140228c450b8a230826119c6ea8bc50a3e37843808a3293ff121c5028a2712b227bc4ff86ad1b962842502c487140a282c50e4a05925e399450249ff93fe27bc786875910b1253e23f801f0c6304fc780425786c60a8c8ab825688c7013c0e8431f96aa3c344544257854602bc12b8c9b1d721564761912704721f2432d864f06be155425e846308fe1a5c18f801f07fe1a1484b81970c623c0244ec3910d0920966a2896684af209412b84c68eff3bdc2f6877e904b0a8c3478e5a8f930eb441283a88f8f00740138de68c6334bc2cd431986360c6435e44639d723c5a12bc5ed1dee2f9c11c8427017e03041e2825687470e8c2ac9127047317b45f3842f04710f7634b83f0863f3b0c6fd42a387ba02bc3e6894f1936156444e8aaf072a2a6478c8ac315161f1c4b887c90bf215bc35586a50c3e076c318831f0546118c2ef4f19997a15aa6fdd08b017639326e5c31d0bf2187a4a7c5e71936253c32d855511ca2d7625e847e929f0eb41d4830b129d22763e683dd16ba3c64658889d1bf6372c64d4f199d7202bc78c4f1b8ab2154a5aeceb9015e3c6c78c8a95196214b464d8b5d1b9715646e54f1b815e3ae45ab8f19179a2eba78cc5e71e2f339440085549e2b15642b54a0b9cca282a785c2790b6d3c262f391289b0f179c2cf4b4b840e0f4a3e6c3dd015e2d2c3e68cc1154a2a2c4978d8717052e9e2ad856a8f9b02bc5a58aaf126e2a0c53987cd15352d2e5478b4b16aa33445d34b4b96962f047328b889e073ae43ab88ff003a00ac21a859a9e0307340e880dd013d3b5e2fc861a929f253c15d8ebf803a00ac21a4d7980920a5a319c67b0c6613ba5adceb90eae16625a5ccb10a5a2d2c5aa8e6516b52f66131859e84733ae42f685970b32109c11c8bd898973b5c3434bab8a46149c460c52b11291e562968baa8eff1dfc4f3879517b10f766bc90910cc217b48d283dd189613321eecd791dee3ae475f85ed0b2e1664213875704ae2f241ec83dd11813bde2f6801f012a10bc47d4ed78a4a14a45b84e59955e148453e4d798bda35e4213842f04ae3ae42cc87570cb6193c21784271cb13ae632c857f11fd095e1d483ab06ba095a72cc6610d1e19745e480bf01820f126f3c13f1da92e5e5cb8a09146a14845104b9794822e5c6f34a419402149c50b4937951e149c53948c180c2019414d4687918a227c29088b4874717b41d18552891f19f412b424397920e9a011c02304860adc06542579dae2f62057c937015e10a421884d50d0e19c46c28bd8815f24dc21884290cc21a3c2478357026a0ddc1bd859504ae1a6c0e68bd9015e331a247c937091e135c2fe8555097a2302501c5310a5a2152247c48f126e10ac84e8a411cb23ae4501852d0a5e218a75ccef714253966520856b0ab62752520ca351482290e42d85331401280e5028e6513fd27ee2bc85f70bc124de247893709ae17f427f85050ab2155428f8135097a2db42858d8511fe19648af89fb1486277c6c78e591412170c5014e598b9e171451f4d8f8b6e16c413d86109487363c5218a091b962812521ca431b962782521d0b11485363e85c8a4493f728d46c790b8926f2db424784d509fe141428f81351e023ae449b90b91cb2363c4ef85cf13f62dd44ff4eb98bda3ae42cb4f01a2be3ae626a8505026604842bf857d1d7241bc05f85671e0129066588a34942328445148e6514813b5e06082ba9dab2da41d48ecf83da073272cca410b9e28126c7ca010b9e28ca49bca431456284c233893699772f241d44bd991fe2f261ae835f00592e6e10a81d301b606720fbc48103ee14725b4c1cd03a2037411248fb9b1e129a247c48f09ae15542fe84bd1182141427f850b1b0a32ec47f48c18856209e1ff847e891f23ec5cd909d0ab2230472c848f17923c0c5ec8e6516d2209c78a4e6588ce17925ecc8a7104e2d4a5e4ced511aa2e0c413c52f0ad5123e47d88c11cb215644138aab091e2f246e58bca891f2aac47d8b9b11823964205848f17b13966218842909aa156433891270a721404090802d1b0b1984347835d0afe19725eccd9b172123064608d851e123b5a5bac4671359) (ReplayFast.packedGroup 6 0x1074208857718ea178467882cd0c06034c04386d704e21ce4236855b0a9615bc220836c8f8b02544f0477595820eb414f83a9075e27845808c750c6a118478d86a88c6339943ba824914550a8e04a82a3155d17fe3e48ec319350a8e27982a28bcb137c2c08e2c89e70d5c27942a3812a0a8c5608aa50aee27ac2fa8601157a0b4633982d085470d5c3c283ad0f920ebc14f8ec30aa6118463a82a289e71d5c842448f812a2a62245ce4f13a90e2639c86d685a30d5c3328b5b075a195c23e85b28553091469d42a3968e0f3c10389d111a908e64e8886c835b34ec276836c812b02540d680af154d025604a81ad155502561518239012a06b405782a905a226a44ce846721de1dfc2fc86ad13750b465b6840b0efe1ab469d8249144628346f08a32855319c415489a9133a17fc4d18de11baa26ec28f868285532a3c54187750bca092451142a3847202540d68389213e0a8c4d4899d1092268c507852913290a8e54d8a8f0bca228c5a684170a52375211cc1ad0d1e28ec11c82a909160b44151848f1c52172c539448f942e3164500438f821e13ca154c1ad12d206b4154868f14762ab2154c239035a298c154848e85a326ec4d18c5913290a8e5198baf04920e3a11cc095035a0b444b4909f06ae1a3c51d867115360a8c5d784d3070e0ddc11c868885470a8c6d085cb1616123e6a29072871f34ec20b8b6e8637009c47f42a98492275a04ac65f0d1e19c464d84dd16b615642b1856505520d5c1af9127012a1abc1c7831a89171abc5184383820e0c7a0d6d15703590c7e29c8cc68637055c18d909101960ee41d59183071a0faa18dc67108fe146400f85390c610b4633883831b6d0b3e1af88fe835b02bc04a81ad059e2a745428e6515650b3e0d682cf05a20c6c7328abf0d5a19c4247848b15290c6e2ad867115121ab472a909685a30b4416781ad012a19c418d831f13621ab44c98f0d113a211a18fc095154202540d682cf05a20c6c5408aa30d5a1dfc3ac831e8eff19c4245c539212d0c7e18f8775049227fa18dc9ef16262ca44c2824916121dd424542d1835a0e24168831b213e156c3e2877f1cca22c4497889a8eff19c4103855b0efd1f163e288a109a62f5c44747c58ce2081c3bfc56d0a3e379a2f2c467199911ae09a8376863702545508095035a0b3c1c48671213e0c6c168835710de0c7c20c852509ee1dd4083824506f50c6e18d8b8a85a30e2416781ad05a2427c2358b15163a24bc587446b8ce211ac23385e5141e147c2928683111517965d08b0688d719c458b831b8d5a2812168c095035a2c4c594909f163610641518d3a859f02bc0d68095059e0b4418d8b0d12da2774124902f053e3b341d6431b815e02540d682cf05a22a842fc882485a30c6c168855b0ce22c344fa82490ade15ac28f846b1aa62222235c16906d90c6e59489ef1422172c58442cf835a02541c482cf213e1fd418d846b109a081c831446b8bf226b45148467131d0c6e5868c05040e21da167c389213e0b3c6fd42d193022dd44c442cf9d720b4458a82cf11110b462fc89ad1452119c58242cf8a4a283a0d6c0af0d1e28ec0d68ab5035a02bc04a8a9d156617e42ad8d0d13d506b63478a3b0ce2121c04a82cf15461dfc3e3853d0f9a2afc84e8a9712de15dc0db85e513d601f423585db13be1f141248b011a760b341688351069e107418d81ad010d1f363478a3b13ee2d144c582490aee27ac2f285db08c2425c1688d3b0d2e01fc20584a68f8f1dfc04a868f14760b3c551855b134a1f1c46982070ada14bc5c047c7812a1a3c51d82cf15461dfc4d2855b224e26643e387cd109d1f1e27385770bca27ac2ed87c706962c044ef49998ab61a3c51d8a3d109e081c2b6852f133128f62ad86710d1e28ec32f86bb163e135429c8b6d198e0484099840b084a34ec5f9824914792c7e45982070add269644589f7168a262c1248d3b08162db46cb8b1e8eff1a3c51d909f07120d5c04a82cf15462a5c76a81071b3e21e2167c2cf12da2c344d242cf934a0b3c3bf831d161a2774124902f05a60a7c03f8da4934b02544d2896696ab14944d7c10f18212696167877f012a2a842fc90ef1a8a09244ea42cf8efe02541c4909f0fea156c16789a5135e1f3442649af8efe427c04a8389161a1fd24d2c9a50bf228a44c842cf86ae30140fc82ce8feb1fd44d785f91452264a3fac7f5180a081c45d8c5911251fd65d185f914522d523bfc6711ac625843bf80951bf6156c89387f51da627d46cb88889da702546fd8b0d8aee17e44f5c55b1da61aaa3fac9eb13ea2c741248b6d161e102c3fa49eb8ce2197c2fc8a5f09aa14e45b68cc7024204cc2128bf3145227ac58685bd1c513bde087836c8eff427c04a8dfb0ab63ae43bf88890a4a15aa3bfc0951bf6156c2fc877f0d553ae658e85f914522c1a6fdcb290bf228a45844de7870e1a226e5c53d0ce2354a6a2d02f0bb635126d2c3ad03a20d2c81d42cf875a073c14f807f059d358e29e8d5387221a22151c245054534ae205858e97cf17e45134b01849236920b9c1cd16d203140f68346812b197c04a8671193613742b285630aaa2d6c23f835706be007c1ff8e4d1e022db405d813f013e14f40e781730a31025632f8671193613742b285590aaa449c23c8b5b179202547268b011a56073a5adc68f1ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166432886590c9630ac02981d0950712dc26445ff996217fa4c7cbc9131d24de073829a8f9b24dc3e64a81878607b40e7498fa06a263c0164a4381763732520c7a1120528fe029813e947b264c0164a3583da072a519c2c1146302ec88f4a2f89be10220a8c1510209260617382e9065e0b02135c26b130127460f687c8935b3e5c76382c91f89250676d8dff227a376a195c6df06561762412c42909b214123d6c673128117fe2ff8825135a27441d987ac9457179c2cc4a299f7e3aec7c74a239f863f441638ec4943b07d41d44a198bce20043ff855692bf0ecc4af46c98dbe020436486a0942b049c1124a1186020af2506c0b913e1281e4548a03a1f618ba412cae7104a37545784a0180aa165a195d0e306560b1c36749ff86ae0dda4fbc2a7235d1dee4d4877a93eb0d5c4ab49eb87fe00b24acc95915aa149c57049598a4625624d4c9a91dea378c0b08ede93670cf417449a9935237cc0b38f2a9353056c0ae8e068f5b26a42ad87ad0d5218d43368d6717f526a64cf89b31352269a364d0e10d910ab62ed82ac93a328d46828af49363448c04049ad945634145784937926e14b44c549a9925e266a4d2c3130c2926860e681eb0209267683784c893331384082499389ca15444c8cb5d0aa9263e4228121020a07340bf8ed4931729bc539852314f922a6454862e93132b9c6828a209303410445d89808f8f1f1c5354981823e0dda4b7c3b3149125a61d9834d1acd25662968ad2929f0ecc6b649498b3219641ba48e98b3219642be857f06f6234e08f802c91832654291899091770d641ad802c9163266c4de8521134d22a625d84c8913712e42644889a1660202295c52b112214c45ab452b8a56148c44a485980ba464a427c31104f918f631e8b688cfb19f4427468798961a1c50e8bb0909f447c160484d87661aa2423c13506f9211681a802d024214022ffc5ff166d20965738adf08262b6a40ac12706f91f3672c8a988f8f0ecc52d47ad95ce2bc456f8af5125e2b6a1cec3b3073903f607e80ff0cb91e8605e80c70449083e10a820e8c7b07bc0e645ff96322cb4590892f162115e604681ce8a9707d41e244f587722f52265c4950d350d9633985b286bb146460a85128637119428c42a3817602e41e242418536270c14a41ad8b822ff20b9c37f195d03062368374812b106404a40af939609245224095882e2d4a011c023015e2a9c04a8023015e030484e8a0719620252094c5790bc1030604a8023015e32c42918a18812b0a8c011c0c115560304011865b035a02540b9851f0a0213fc094840b048225244248533132909060d680230cb605cc28f8501025202540608357148505ce6588095812a03040118357146a196c0d689bd069605ca0d6c241063603044b481ad151d0906060802306ae275a060c023018209041a58367049225b2120c0c100460d5c4ee41f78f4e07da060c0c10046196c120909d06ba1fd4658852d0a6221121aec35719624274501424181820904658852312c9090612080230696253a120c02306ae0304658852313a508e610b841c8183030412080230696196c04a817312e103060118357012a08e451580c1048215dc1ae8a1308ce329451f85df0bea38421aece67161a291211cc24100460d5c1af835d0696196c04a85fd0aaa158c11c813313c211840b987a1005a11e44cd8ba1133d05ce2bb84ca8183090484e80230696196c04a80c102e609244c68851040e0da40838dd7198d05ce2bb8dc88183008c12080c1213a0d5c04a87cd1455030684e835f06ba196c2fe85550aca05cc7268133018202ec016822508f2027c0e742398a0a074424d88148047008c4b4836509aa1fd411c44d38ce61974268c58109a10d960118aab06360d94120823900462a3c0d68847042e107486c89ba835b09240d64365804608e412085ff063619a42bb854b1536134c31e836509e9152e0118a8e891f160c785431b9962090211cc023091e1eb4412866304720c6c34787c70a3e135466384ff0266310c2a5448f891e20960118825047229043e34847934614ac424482593a208e433480230f8e19e42e688c116ad1f1e65882388a972ddc517448b884a141211cc023012a28d4011809504822fa409a854b06f5008e3e380230ab619a435483af0751008e3e3848b0046209484e84d50472213428f853109fe211c45d840b129108e611c848b00462752412c48b00461f1c11c8825109a14c429188a91342085c124841d21922e92426ccb10f8d20960118cc1142918c63588dee89171f1c11c88250c6221342458cc11341122e2458523151920963e382390c6225644278a15213a2092427c523091518c63188c9a909b259c26a87f4904b256442c853109151fd612487c48f9b156c4fc8863040e15b42978a088f8f090426a80950472278447487c586da0d9c08386391a5614123bac601144d18c62b287c88473123c1208cc10471180e64b85008a97091426a8e30891f04d43ab837a88db094412f802c847309046588531047110461e28313061e16d2120c241054702540578ab68483025455782a3012a25c2011c3ad0eae23fc23e83ad048200ac1d483bb193613742b185550046424423f42a3854610441a5894f0f8910761c58cae8823123c15180950eea2b0404a81b7072a1f143188411053e0eb2208c2491a76) (ReplayFast.packedGroup 6 0xbb47cf4ccd999a48526dfc55b230121160218844936326c41ff80809a8b17e42f0467d8bde19f2695cdbf1a5635126ebc5ed0b3d373607f85509b930c341e84dbf837e35126d2c2fb04e9367e8ad87829827039c0238c128f87169c17d87c2902312cc4084d97819e01b26b1cd63037a06e47564d639d3a06fc7aa4d539d023bcc0dd8ee89a8b3aa40dc8e989a5706f47a84d0d8626184267ccded02da05847a04ce5804e04e2042c031010933560fa83c6982b05dc60a4323858e0bb41914ccda4360c8a662c3f90956111264dc03100d5209e25b882695eb006c64d45e395ea178c6ec4cc180f601e474b4397845a0b141cb4c9b805210da486c02b00520d844864c9785da0ca2625c4a10c1531262f785969887038c0f58224923b247c2ad891c98572da40f581cc97e7011409f4bd981c608925ebc5a5220a1c8439b85d297ab31bc2228baf801e1dbe00a876e8e530ffc5ae46058e5218125d2c69705c52e8e2f582e29743035c8a2806c97370e1c13083750c9e196434286970b310de61c28378971722ec016811b06ed2e062c085b686f3179c1308e53209a16641bc840300a6046c016475f8cb6193c28b45618ac206c4889875e96ef0a7c5634b6f86861ac4784862f0b3e12ec30a90fb06220a5414b838b16db01243714b5b8f2e0e346ef4b53867a2d4635883ee969b1a346be4b4580aa27aa58fc5eb23492c760318cba963716ac2d28fee8f230bbc3c84b1787ee0104360473d80b21cf2511c03301e606e406a81b1144601aa58ac1e7044d2c4e2589108822f1bdc3ce8116961b0c240654b0b89560fe42214b0981e6075c0d84b078ad2077423446ef80661bba582c3df0d35053e0f3814e9603039c44d4af582ce058476c4af181ae01b23dbc4b304561eda570c15d02b6382256ac5eb0d620cf43174ad38bde06842ce4a8983ea207c8d283c69433026462449bf8bde33524cec5ed198925d606989be920f034448349598bde38ca4a7c15f12e91f7602d87dc9293318c22147b78b561edc02b47eb80f2440a3d9cb5107a51dee19c825905391c2e029908d027519f612e91288843014c21a43d181d645d219dc31d07a109de046833a842b031406386108033179c00c904d04c225242cc83850cae1964325837b22f6047c1ae40198bce085400c809904ba252a00cc215085e179c729801908561f2c2cb86570a0a04840a8c7bf005900660a882150cfa10bc2a082770042018403180b7017e04fc11287eb0f6600645d5877a84ef054410a80230cfa10bc24385e71ca606dc2c382770b2e15f415f8541223600b407d80ef07260efc3e68fe91ff23f0c7f68f611e223f841fa844f180600fc21087350e1514464da90ac84ef054410a867d085e179c72982770af6164c1c9851101760ccc67c4511872609f450c8345052909de2f38599048a0544011894f0046179c72982bf042a10bc33e8151084e00b40778541090e06dc33084e112b203ec080899d07260efc0408ff31ec23f0c7f0865d180614443858ff71fda09dc542c4ad0a8a458a4acc0ef0bce394c15f8393077e3d847e18f411fc2300c382913f21c9253e5cb86871a0a25620a8c7bf0bce253c2cb857d0cb2195c7298215085e00b408c8150840b181c102499d99ce0742326c64d0c9e04124a7c215085e179c7298427005a046425081d0885f179c2178bd88cfb179c33086b1199e423c34d85970942124c0e781b3010108562f38e530cc2085412e833917b644a42cf859905d2194432c864b0afa013c0468a3d18562674010898f0cf9211606d809e8f9715f421485968a17167c2cc857d086908562f3850b042a356c21486271ca61f2c404c7bf10891f2e28587cb1ab5178e0b3815b1bd5142e2f38e53004619842f382150a162a242f18a070d22189c81a894f0b3e165c28286590c960484404494f8046179c10a850b1512178c31384290f9621122f1c0190bc51f2e28582150bce2a2431384fd213a33a452081d28c4f179c2ffc43117b1142e2f3850b22520a3414580f704fe15ec330869b0c4e0d922f1c5e31b7e1f2c4a787ec8a1717fc1298263042a179c3df850b0b2e195c734450b8bfe1efc145827f051a094c131802314220d1410a84290a16147c422450b8f7e027c542812109fa27ac2854a85813e07422ffc333068a0d0c10a85e70b3e1664218857f04fa17fc50cc3930dc60a622ffd09d042b008c2f3821513ce2f646ad859f0b2e15f450c8a3d048a17fa51ec6b1140d288e88986cc9433179c10a8bd90b3e0d0c2cb857d048a008c4f38d5b0bff1f343df8a3d0bfd26262d7865c90030ecc432450b9ff23fb47e18ec51c763fcc7d484ab08ae169c06782f50ec5085684685e71002008c3308a8515120efc10a82630b26094c3df8ce506c202043e68c430bce2a1401182150b263394400866115120efc040908d04a60d8432e82bf048a102c30b85ff1432142c28889891fa23fcc7f68fc31fc23d0403e805f09560bdc0f2889b019a433c0708a229313144428582450726226c5cd8107196213dc4c442158cc2179c54491290b32194432c864b0afe30ac027804900a60a7414b81d3072609f410a911e95131ac4454821901c2073a542d08d0bce2004011866106862a1412282630b26094c146828b0f7e1f34672836101ee310c2aa85fe950b0d148c485e70cc2)) (q (ReplayFast.packedGroup 6 0x75474085a708ae2f5417d8e7d180e30bc86e86b6980f07b40f88e7102c239b25ebc62909991fae11f82c0873702ac1cd873d1d0d0e6e0a78e7503aa07cc0fa81ef1cda0e6c73e42758166053c73a85a704e91e4e2428395180d0e6e3c98e70829f07540a78e7104e607bc0f68db91cde3a1c73e80791cf60a141408e891cf239cc06b82f107351cf62588e80829f3dac0a781d502c203547368e7b03e207cc14082851cfa39bc7438e891ce639e41788079073700d4740845709621cf20a7c14f1e8108f606c80d71ce209cc6dc414f818a39ec14482811b7239cc3f586d322663cc473e814f1cda07ac7388781073639dc161823c829f39ec144814f1d0e2f5c89280f50dc13cc65eb9125185f07540f88e6d01ea051a5ebc6cb0fd63daa4a4c2f312911fae7448f4101ae1fac35b47c38fd601ba3a6c1eb1cda1c8c737414f83ea07bc7988e70817f3dcc74480bf1cea0bf42d2874d1cda058473881ef01ea3a1c13a871d20ea053a3a6c2fd03aa07ac73880d50fd630ba05fc05900ce07543a680bf0f8639b473e81eb1cde39c403c80d50e7639ec3968bd69ee712cc74047eb88ae3a023a6c74d03da39c43f581611ed71cdc6dc474d8e6e1d347b3c0791cdd1d366dc8e7d0e9a058473881ef1ecb1a8c743474d9b7239f417f8f311ce207bc7378e87096a3d9401a8e7304fe1d3406b8e789ecb07bc74384b505fe016c0ea912101ae3d066cf8e788fd71cdc0fa8e87096a39bc6dc80d5017e1faa798cd9f018a39e4666cdb91cfa0f2c17880d51e3639cc66682c3058a39dc11ec23d0575367e1428e7a97af0a1473c83cb12931864194474d80f207543a6920c8f8707b40f88e711cda39bc06a81610fd502fe06380b9017e36e405482f905fe0bcc73b8e7d1cf2431c0f88e711cda03d40b0827f236239ca3cdc457016602a417583f90f3616840c88e73006a25223cdc0a918d21d3601a8f508ba739fc1fa85d284e709cc39bc2891cf509ce740879b1d0a3d0474386f91cfe1cdc73a8e8900c2169c22783f5096211143a690f111b639dc18682731cda07ac1e842739cea3a242d3879b1d0a1be473f844f07ea3d0474384b1088a1d34878874b20ea09cc008814e8f371cdc73a8e8901c601843cd8e7f08b212ec74083f517ae39dc863830d1cfa318474384b10f852f5e73a8e891d02169c3cd8e7f08b2367c46d47378e6e1e6e79880490f351cde7448e751d1639fc7b287371d0a116478f8bd68e6f3a2c7b28e891cea16940ca8f671ce6382c88287210e6e174433a880e9ecf065474c4f659d1218647954bd79ce6382c5eb477185d60c0c73a822f049643d43b8447f88fe3d860738db888ff08b41228e811d12168406680bd006a115c0368c690d9a3a0c07686c51cf20b141268e0b07fe124c23f4f5f87aa207a7adc15902c2055c73643bd85da0b1466683bd23953d6622b8e889eab03ac7384f519cf60a047394f4d9e3e39ca7a5c013002a051c87a824a9e93124c2644f478e961d3483a90f1028e00441254f4583b60bc439d417d82fa39ea17ac2ef05ea39e48b98e769e8330fc07181950df22c048298a3b101d3c9e0ec8f269e7f14347424f378b4e3a2279ac3e11cf53cc60c98e7a9e5739e4702c2911cf50c9616283248ba7168c73f8e0b089e346470285d288e7168c2ed84729e5301ec8c24f278a1a39b2791c5ab096645bc4db8445002a015a790ce7f104f124c4134d1b80c2039c56b4c2f8b4a30bc68d4f1f851e39ea617c001001a30ba78ecbab1cf53c6e1408e7a9e33143478bce8508a63a22787ce7b1d7306040c28db908aa3a125d5cbab1ce205f473781e11cfa0f5c151878a9757075c73748ab80ae3a02343c5e9211514ae343852b175614cc29688aa9b6317ac19c8eb89a5734ac6d84a5594ca0ecc529496194ce0ecc52a495f92be2582786c19105393a467bf8dff02ca3c9a746ce8d05920b147484e8d9d1a0b1c7984b219642246c08889f89e170fd468c414d83b20532781cdb51b3216ac6924d9d80aa10ea694c0530281346e17e917891cf239c2d285a71b39239e69485a31a3520ee41d892d021e239a400c80110cd3bf61d98a509deb13b4226889096b316245ac4ee9840e34d276fc02b08713b6e26a8e2c838f020c08881c69db3119c63a4e518216394263dc5ef18f53a7e1538a269cbf0b241638efc9c4b0ce43174d978d5a3b8a2ebc0310bae365c39b86d49c1b3ddc0b08f3c9b8f05747874dc58b4e397a6a9ce9f1aa537066e28e0d1b820b146e34e0d858e0b247064b618af619bc2db8b612251382e73985891cfd37166e28e0b0596389276ac6710d1132e62f68cb89da701d41744ecd84b22052762c5eb19e9068621581a113393b0e27185549d7715fc12a899c9d730964171410986a204241b44ead85ae453a74ed1cf0ea13a6607189c29cd3214c436811110651d6e3aa875a9ccb01bc0f4c1e91615396625091529c9f07941134e4d804a155a28bc63f0c8a145a5d8c94502222ec2664cbb719922f8a719c65f0cc61f325d4c52717512dae5b58cc916b12ea62968ba89c63172c5f54e299266043c4764e078c120f426fdc6090c5d37ce1bf863098ef0e3463b4def811a0ba26f6c2b50759296600e8a589bd7092468242678bde099c8944de784ba378e2f785989bc310ac27f4ddb869e0da26ecc2f905ea) (q (ReplayFast.packedGroup 6 0xc840818e6d03be01e47408345072e3a2c73d82891d1236e42d188d8872f0ac4013884e86433a0401384b3109e3a2a158c10305620e5c18783fd020639b40ef8e8101de008400284bb07a23a240658e7108fe039c36583211b710ff608187dd05610e5e1cb8e8883f7040c736807903be03bc1a281fa872f040c7368021000a0ac418883970952032c07580ed01ce39c473c8db907b70584666439782060ac418887dd0b42040c73681df00f23a041a28e7b051223646dc42b18c9a38442d88657020908766cf8e7483fb1c144db822f04dd040e740810303fa3a2c1888e75061a39dc1178345043a3cdc125421d820607f474583111cea017473783131cfa0c3473b8399060e39e411e83db019201e41a280ef00521c644db9113160245da0fec21d0e32040c0fe8e79060639d418083fc843b39bc08181fd1cf20c1473e83011cee0e641818e75045e0f6c064834501de00a45f69113056206d42ed899683fb3a040fe8e75072e36e402c8e6f02060c3c73e83091cee08f41ed80bb00f20d140778005096641fc3619133036e11cc1e483cb1ce2087473d4473847a252474443979cde040c0fe8e75061e39f41848e77073239f41398e71079608f41cb82831ce507f611e81fd1d0e12d41ed805d1cde01e41a2876e83fb3dcc02e823d07b6040c7378079068a41fc89990f108e639f40fe8db904e639c43b086191d1107f61ed805d1cde01e41a291771d0207f4791447386160ff673b822f11550f6e08180bb1cde0d1401080a703c6075c0f08e871ce239f456b8273061e3a2c6dc8e751d0220440fec4551e7d040e010800503fa032c7aa81031d163dcc73781d707fa39d402e8e6f00f20d14010800503fa032c06686bd0e0e0f6c74184731cfa03bc0148793078d0f6e74081031d160ff473a85ab07b5040e0fe84731cfa040c0148c3d134a18442d08e8107b63a0c39e916115110f6e010800503fa032c06684731cfa0ff473a8e6f068a03bc25583db1d0e1ad40eb8f548d6b3c645ea43db80ba01e40f186bd0e0e1ad21aad16f161507f60fe86c51cee12a405e84731cfa0ff473a8e6f068a11c425c8e811d163a1c2d581e31e5107f62398e7d07fa39d47378103000a1f7474584b9096e3a0474385571d0616ac2a281fd1b72035c06a8e791ce20f6c1568e8508aa0d545b141fd9cde12dc74184b91d0e15147458273039616d41398e7101b239e473a8e810b5624e40fe828d1172015c73946c59e3a12dc7378079068a12a41fe8e7500ba1af438386c51d1645dc8b780ef004e3a0c160839512f23a1c74085ab07f23c6422246c581de009c26084bf1d0e1b1474144739cde04040778027075e1f0c399870708e6130425f88991d0d11ce39987070f861f7473783af07fa39d4080802713121684740847303c20d14077802907323ca4580c1b50956265e2a184851d05262630a87c291333a0c4bc839908e51cf62a884848e6704043e18e6f03c201e41a283fd1cea01743ee86bd0042001425480cb0e7a3a1c399871d075e009c07586eb1ce239e41e583290c2e184c2d088db08e51f760108005019a45d23e1c021000a3a2c3e180cd019612e47b2447388e639da3e1ce8b1cde07841fe8e7500ba01e41a28f730edf45dc8b78e810b561dbc225447387520b021fece81187a30fc0818101004e09f43a68e8b0b4239bc1fe87371b7212cc0778027096e12e47418e871d120fe42a28457088a11cc3a38e7722261b164bc839505810ff6010800501963d840108005019603340818101004e09f47378345187a30fc3a68e8b0966168403c8e8908ae3c741fe447f81d6039c7388db902c2115c35b43458d8a0d1474582f31e810d1625d86c505d60084013800501961f0c1608e7705da39e41a2847f1ea10d161a2860e8f870bac01086c50052006c0138c3f187a2f24270827d0e9b16b44c446c59cea008417ac2fd1d16001425d82f48d6b25e40a7c395078d015e73a822b1d02015c38e872120ea1d3c25985ab02b2112c22480130d6a053c74346b582b21b8473681831e2d18ae1839174873703540b6806a86ab17d42da42ad82fe4442126c2f90559053e7958e891d02093474585a30966018425c80e7000a032c17583551d0a2c041398e711e4e0c5c06c814f089e39fc249850d1d0639b41fc87dd0895093603084b901ce001406583551d0a09cc7388f271d020c441868e751cee169c46d850d04990d5607384b91d0209cc7388061000a3a2422980cb1c0a39e406c814f1a360c441868e7d1cea39dc1e585a711b626dc39886b5192d053e7448e811d16168c73c806101ce001406582eb029e2c34141827b1cee0b8473982c5132d053e7448e811d16168c25982731ce239e406c8e750b6a3c7c5ea8899052a07640c08e6c817f18ac6d24005817e39e40028e051b7102fe05f814e849b18ac736414f8172053c73a82ef1d1200146dc80c505561b8c4e18e0b003a00bc739822b04ea092c38c86c5049a0b0c16282bb1ced09d62d38e80817f053c73a80051b723a2478f8e7304560c5c14a82731ce20364177805d03aa05640c08e6d017e39bc03c91770c5609d474040bf829e39d417789b704dd0016744814f1cea0e6c06a8e7103d607b47368e6f1cfa02fc3a6835520ea001436887c2817f0e6c06b8e79018e02e405f8bd71d150e6e1cd814f1cea) (ReplayFast.packedGroup 6 0x28da010c0d900c1005600a8fc105923e4a00ac2cb058e3e42007c3070c520d22006c497100633a2003c66712ee19dc5c24005809e27aa001c52b1e2100060068e751b3e003473a80071cda015c6dc80051ce2058400080b30006033473c82ed1cee3a0474486f50f3616847418c571e4100360008003016e0bd2002c0eb000500060008e81000e39b40018057096612c40758e8b00e23a1a000c001000e39b400180571b7200140b08e7b1ce20f5c151400b86ae0dea002c015001639d47b380051cf2000c06680571b720164890802f006e00d40068e7e8017001c736800300ae36e400581611ea9002e0038e6d00063d9c007800a802b000c0038e6d001f07647aa400b801639e40038e6d00ae21646dc400b9ece00160038e6d000603a473881d9019a015c6dc8059231d00060038e6d0006033402b8db91cfa07940008e7901d239c40b081491e82000600180cd00ae36e402c80071cda39f40f2800122ee26dc89f80051cea09bc00890e4800b001c7368e7d03ca015c6dc805900060334000873b0d96002c73f8005005e00d4006ce73046a000c05d80b700ae36e4010827d0b4227ac7418e810ece3a22002c0071cda39f40f280571b72016400180cd00020084002800f2241002e02b8db9006e0052000c001001a002c73980150d9644541378f1b1ce9005600180cd00ae36e4010800500d2003e075806e8017000c7aa80571b72002c0038e6d000603340b091b0800f000c0768e811cf2003c73a82ef00c61b2c3aa9115000e3cdc1258015088d001e03186cb1cf2003c73a82ef00ae36e422a8e851e6e14340038e8680c7015c6dc8003019a0084002815702b23c3c35b400f804200140ab8e8102b2000c06680571b72003c3658f590d6d003e0ac8e790006033402b8db90eaa39ec75c8281161639cc7419215029e16843c18f20800f12c43aa8003019a015c6dc80590896003c075817d0e75000e74080070162000a003c0571b7201b411e80651cea0bbc79b81fb1d11000e0018063015612ac2588e83000e3a1a055c06d00ca39d4177823d034d001e25c80571b72001489b800708a202fa003c06d00ca39d417780571b7208f44088e8b1d120c342d38e7711b61c8488a874f0d96111c0038af0800701b40328e7505de015c6dc823d1cda39ec05585a102063a2c744845703f612c47438071000639f456b83d722d6446c3c440039b4a1c7488a90750d9643940018af0820701b40328e7505de08f408140ab80da019473a82ef047a02ac74581038966040a055ce6d00da019473a82ef00ae36e40028e890976169c22b854d0f221d9c3b28e831d0e01c40558e7711b6445436583b7017f3d2473f40ab8fda3722032c065061239dc1888e8b00da08f402b8db91d12186478d8e73130e02fc2ed87311d061b1c41383b71cfd01960328005226e3a0c7408065000a02ac1cf8e8681570194744806d00ae36e400280cb09763a2c2d182f30ece02ac73d40bf85da0c92055cbab03ce39b2036ce7900da3a22037cf5b1ce101b610e827500ae36e4055806300ca01bc73a8e8108ae39ec1458e73045600d403686cb0eaa445412580b3089102ae10e81b51d16015c6dc800505fa02ac06580bf1d0212cc0fd40ab85fa015c6dc84a901563a040fdc4570ec502ae02b8db9015601ba0dac00501e90186179917680af3cac07382731ce201840028e81036a015c74584bb01960c4418683131cea39dc73e88db136e1cc43c08f4c80af3a0474486191e3e39cc2e982ab0e6e015a0dac0e71d12018400285a70b4639d4745831122e905f60ee8e70829f1b2c693814f1cfa0a0473986d322661bd473b80eb0f0239c20a7c0bb050239cc066800504fa1bd411483bd1ced02ae06a817d1ce101be0da8e6d047a39e40028067017e3a0422b80ab014e02a40378e870dd6019473a85a71e963d1c222406f836a39b403380bf1d02115c055806f029e112403285a71ce901be22b874b0e9e41d436a86e1000601ba0dac0d51ce208f473c800502b23cd488840bf9b72035473880bf02fb05f4010800502ad02fe06a8e71047a39e40028e6d1cf60f8405f8159222102fe11e8e79060639d41828e7d060e3a2c2d280a7017d053e00280cd047a39e43158e8b01963a0425b814f07f23a0a0a7c4571a3103d6076862a80e339c46dc816100e203d473c8e7b029e3d7c73e414f815602c40328149a43e39d2038c00500e20c1c37540f580ca06d2038ce711b7239e43a98e7500e236e40fd83da80e339c46dc800503f603d4737814f01621df42a18071029107ee18881b58ea639d2010c0211cdd040e2d58102834f3cdc081cc6f175e112a010c1a71cfa07ec73c81b500420014081802900360f1c5e48998834f07ec0d38e7883f70c047458021000a0c1c6c1830109763a2a0d3c1b5047a0ac473a81031cda069c0818e6d0042001425480cb01ce03ac6dc87531ce106d611e83011d160ac473a81031cda077c740834501de0014189830d1cfa39dc1cc81fd03f606d4258854322ca3a1a180c3011cf208f41fe430186423a041588e750b56040c73683010ee239da190ce81056239d42d5832107fb3a0425981031cda077c1a28079056239d42d5876a86433a040818e6d01de008400280cd019612e425b8e87159e3a0a158c02705620c8411e8e79072f0c0c13e43218562)))) (q (q (ReplayFast.packedGroup 6 0x1efc89b40058f7e00125a2c7bf168903d63df80f4806b1efc01a47e18f7e1f82599c7bf166534863df8e069a371efc6e442438f7e090a1e8c7bf07a10de63df837897171efc5c5420f8f7e083a474c7bf11d1263e3df898e93d71efc4f5426b8f7e09aa27ac7bf09e922ee3df88ba88db1efc2364bc98f7e2f2265dc7bf197532e63df8cb88b731efc2dc4cf98f7e431a66cc7bf230533363df8d2292131efc4844c998f7e3262630c7bf18c12b5e3df8ad697a71efc5e943358f7e0cd2660c7bf2081326e3df904281971efc0654c958f7e40d242ac111021a2152447c419111d324e1ab8385102531be04c81d098af08e42954c4b849215325bcc37f066e09645bc4c438cca40da620c5f101320b9a2e4ca7b0b9229f21f0c5eb07c12de6818829d20f20fc25afc0a320b6012c282409596be02545bc4c3f8406225261ec53b19b103063df80c0847b1efc11e4c2f884a13fa469c7bf0262234a60ac3f5083d301e2f48c8e815717a40554bff826a14125fec5ef191d2fc612c8c9497df043c5b3419d8a7606720fdc09903f52fae053806a97d304d4282865b06ed2f6e2f3904c8bef17dc30d4579843215e2231c05308c5202e29d880a97af38c45b84bd58e32403a405c12f1016196c2804bcf898631025d7d00f2012176c7e54bab8cc21a3c6c28b329727198c07e84fb102120be58185cb15b513a62748bf5105e2ffa5c3c07700fa3a825c2d0350a09124620c849088471d1c38a84229703017c259917096df26dc2814b6589da00fc2114b638d1a1974016c4e509c600b25a8cf8b1f1216ac7b64b4f9b8e38d25a4cb4f170e105c5c940b5817202d259ec025193d265680f8fcf0bb6406a291c5270a46265258dc0071ff12c567fd8b1b1f5921860da883d02222182586ce5f000101a601980d502ce01a250bc0ed099927f64cb919b161527b632d84d909b611b464a485b813217c447d485790ae27f44f68a1690af215442d852110ad27f6297852513f92c2625d84cc91df097419c8d8711720ba20e0c1c111dd23c6127825b005907061d988f0835306a40e0486390c638a4086810b1441218e45a883f0222218a580c65906c91d267d987491f952be62fc85de95e3104c29084f70ae206fc2484ae3869a36ba56ecef915c23cb2567cbe50d762fa2544cb3d1dd22be2519caf50a090bee509810b12510bde17d82f71f31222e461888b040620f2511cbeb1692255250fc1b91a69286e12e8d8693ef0ecc8ce423f8c9e191c32a865b0fd5062632c864f0caa196c11f91bf031216ca4dbc11d025a00b239bc0eb0e6d11160eb8444829b058c0a649b38cc63b6a191c4791d85034e06983228d6f035c35b49a583de08924ccc5e716dd265e255916285471ac4151498987223a9a0fec67303f9261e0c78768801f03b400742ad83d60ab2195d10f065526061c28ecc92ef033c64d494f867a2e8a4a5c17b188525263398b80927312fc5f8493182be2c52487c1b9161123ae2f589b2835b07240d648db80ee330246cc6490ca216dc04448b981c23962455c23714652266078894e90bf17ac4c0485981ae31a2364c68f0d91213e2f78bda90773c3414d40dd81ba454a408c0512145200e10983e88fe706345624085858e02123f6c04f07fe126c21b47dd80920aac62584a12316097421b84330802324a3ecc44f1e151f0e09780b68f370efc7f147938bd6323a3c8c75300451e262f6842b0f96457c32b857f0a0a1fbc5714781868208641f846c38d862b523b9c6611b651dc63379129050244623b7c6ad0eb11dae2f88c8e8ecf041c0e647658af62672310c5cb0c411d8e33790968eb717ec30d47538be2436a39ec66122b11cde25d8034847b094c11e47338856356a390c5ef066e2d920a7c6b1029d1c762e986f5074d1c6e02a8edf04d91c6638c8bfd0c022ffa38cc5f90bf62fea375ce0d1c691b4e03b8059019e465a362c6730a311b0e25d8631195e03ac01a46b589fa0f6a1dec3bd1d1a3a3a343c51901f60d7233bc05309fa423409f46678a7a1a22326cf691e66058470a462b9f320e647d045d3861e09f213fc27f0c5d166e26a8cc709fe014c21b80290a26305428c454d9d621632260c41709ed11fe19a8b5088e71304308444989822692223c16914ad11160b38a2287fb042c087890e87c31ab471243db80a60b5421c43bd80fe3a3479782cb1e710e7e00e802702750d16013802b1d7e32e421c43258262047c268432180a62b72186c83b061a0434088885e861b22bc0858a1a861312c42b484430eb614d2181c0f30ddd0c062568d3085eb318c58542b181fe1fca154c6ad0e350a8e2f587d884eb012c5e741ad81ba012c04e416f821605ba003c0070ee606b42e685c717dd06b63b98bf70b0e1dcc0d6427380560afa137c18f158909962f5868684970e1440a423d8fc2166a11ac5eb04b6252a10ec42d0a0907f62c085b083f717c417441e78052007c09c41b5836a043408788ea836b24c40858a1e834f12dc87c4015802a3b0475a82c51d7905f634b83ea829f0cf41f5414981da414a081ccf91d2103a61a6824913ee0a9c67881bd06d502fe26a8de0816f14ec66340b38bde1672055c6b11af901c61d682d9039501be174840b055101b6132813706f501962f8802280c71a5c030c8dd094d015e3478c8e806b0c4c690402f8936) (q (ReplayFast.packedGroup 6 0x12344dd8070880f123420385bf0b8619ac4b188f30bce394c2468a6d14f201c43e58a730cf6147c2988869136e30f45b7853314e1101e2df85c30cd6101a2dfc5c30b7e123453a45c3891a01b453b453388ce102c629448d80da12342e389da891b171c2e7806d091a2aea285c42b1d0d1236038848d00da1b3c2f387890bfe1f2c2e38e5302a204844c98b8508162ae45438d9b153d1236246825b19a11236668807100da1232203c40700e112362f387cb0b8e23f45548ab912d614b43138e531ca2054443a811d1ce62a1c0418d17091a102c2338cd7153d093e2f7824e84cf16fc53a425b8bd623ba127c1fb05d2024c285422f94ee170c53d40718cea1f34038806d19e629da038c06d0b8e1e542e3806d00e2276c2e385cf00da2a4c55d90330c6609142058d8680e3171c2e68ab080db01c42998eb1045e19d4133898b06ae01b4347825920d6294a038c22f1d6214cc57280711666263c2e48245049e096c64a8a750f8a273a2e4c22f1d6214cc57280711666263c33a85c9067217ac174909d1459263e2f789590bfe1f2c4c74b33845e19d4299898b0af6378c1228b3280e33ac45728533045e2e3c33186750d1e2c7c2e4857b0bde25642ff8de30f96165c65d880917922c1427e8070971f14cc11786750cfa262a572c5330cfa2b92451c8a311512cce4e78d0514912b96758822f0a6626ee33a85c9131623cc53989bb14ba080c2b785590ab62cf453849bb85462b5453885f51b7d14ce4dd8eb1045e19d429985c9080a29b453c8a7318ae15c42b581f90ab217f40e78a7100fe119c24649bb9d6208bc33a85330b92101453c896311e629b4041848d08c2119c6c98a708a6719d42998019045e3ac42028d5b0816258c4798d1714d914ce1178eb10a6632c2424c3571366160c72c45338cea262c53a896314e614c426a886921321fd44e744058af61012117ccd10cfa3344758857b080a08bc2e78cb108b214cc29688491185092e130824a909326ec5c7909d1a2e250a117c8490cfa08ba451c0e105c908be424822f04b221241178eb120d6228c347835700da294e3318dae9147212411785eb067236c475082e9237e01d414b422f914621241178eb114a62124758868f0bd64472529c67314a6096c127868f0672198c33a81fd11e22f2459988eb07262b94579ca0d0f912b967488673179e055450e8e2894a70ce42f5867505c60ba415a8a2d213a14ec532860b0b360a72516c39300ea0a72451c5cd109208bc19c85eb1d6219d4451824514a614b45168d0515e5294e33a8eb11146093c1df8a5514a614ec7f08281129226dc6634a658a7638c2475c9b7016d228e17191bf052a0a5c1c98199031a331a117c8490d623ac43318e0f10921b0c56a8eb111460a0430382a31292121411786cf9d7232c2117c8490d862b5430482810c0e0cf43588eb1079217ac127828f04b60b0417280e1013a0cd460386cf010206cc35f86df045e25443b648a395aa181c4a788eb01c213247338097237e2b92424ccd11ab6102c758857b080a19d400c8a65196214cc29688491146345c47c4a6599a23ac478484d50a7614042f387cb023a3a0a529ca65154e21cc7748a5299a317346688aa69d7314b429985cd213a22fa75ac52b0cf53ac665886750f993a9e20586329d43199412c8c93070a36c40c483749d2302ec13d82409d1f13442d94e7d8cc2164c73e4e8d884e030a745c0fd02753a26026805103a532e62f68cb89d0f17b46698dd702422042742c02d0aad3a0e131825302a13a0607f8a3e9cff15f42bf8de09613311458448118f9619842cb86570ca2192c4084233846602023cac5270f2939f627c865c9cf72d740124e79941a429a5b7c7cb0b2e195c2bf8b6e9cef167c2cc84310fc139d635887729973167c2138cb89ce71f2c2158cd30b2e15fc4db47458e8a0a5a738c3430d621cdc1f84e6f89aa14726fdc6b102fa18ba19ac6b1066a37ec0654e6d809e074a119c2330655397e15a82e29cb3195c2c085011bc304dc6f04e319c62140427f8425136d38c626c8c95136e10b42834e2d821607fc7764e298cae1472712c2ab052d204640885049af301546bc4e0d83ea032a6f0c12302a113ce6f084f29c170ac47164e0789be134a702c093086d37861ab837f1025372612c80229b8f262c53e4b79999e17a4481498b96f2262c53a8a491b9229cc658853110d2202c4e7838b0d86371a6e4c7cd1961262e4c5896f11e6297484d8a729317262c6588c5794e614c46e4498b96f2262c62b8cb09317292452e898b14e63ba46e4d09d10d1262e4c58cb096f329f42e4c5c9078109de1bf89812062096419b8b7902620a7434b82770dc517262e48a7492df25bc52e4dc79bd6258a6dcc38b0d8536ce3c980229b5f13542694da5992a14026cfc475142d2fc61ab8bf09b17243421b4d8584f2442a698c2991a620a526c1c299052a0124698c0e50dc50b7e03a82df052d349e42a8d8a873f0e7c1bd4b93867207ea3dfc7bf17252e163df8b848fef1efc3fb4bcf8f7e2f3a5b1c7bf16c500b63df802c96df1efc5b74bab8f7e2eaa408c7bf102127b63df89ec91e31efc47849b78f7e26da39bc7bf0e6d1e263df87888d871efc36147458f7e1d121a2c7bf06890ac63df82b089a31efc26844d38f7e134a192c7bf064911fe3df847e9a47) (ReplayFast.packedGroup 6 0x2ac08d80c106ea0ddc02890b5000e087433582510562204c33283211c52439c03181491a9d08762a0852b1ff103061bf865b0c9e0d6c1ac8ab90c4e19ac19180c1053620ec2e980c501920872060c64f0cb60304130800706fe05240d285130a3e42e438c8ffa81830dfc0608e2a82370dfc08d8173068637cc27981ed222e0a6a10ec3e90ace386a08dc0ab06fe0874128825f02360ddc5848e10823719cc33283710562134c08d85410d0d0876279867306fe0df41ba865b06b60c6c55c8e29043a0cc42398e10843b0a4c1f4827b19a903061988e3a8157086c055880b06fe0304578880f024638dc10e825108da37141988341016a414c0ab8d231cde192c517421d86fe030457884d510160dd432c8359043a10246cf8dc49c6f202c10d837f01822bc405584d509e638dc679840908ea285c5028dae8437086c2634e299c52147271dc37505320d6413e4e3799e626cc1ad83590f2938ae1bf829c8637416418d4e2982f2144a10dc3430435386e6b183770cb6193c8db4d6388ca416428d421b8d620dfc1f88d6307d6086c62b890284371ac41f8821b13fe062c2328dbd9136146a6b1c6b106fe0fac1f881ed1b2613cc1e348959126156c44a4d4d83ae16a2373cc730a561b9a0fbc1f70052120a56ed17b0a821f2c1bd470b89fa1c2a4dacadd02ce058477045118a2226d48838d4c9aa7354c6de84511ac6000470d81bb1dcd388e3d68e0702a1045e0788117044d386e77884511de5382e014843896f33a645bc4dfb833e01d26fac6fb078d136e09a84da8e6f0fc439b83ea9bdf303414e4ae195c237d26f1c35711fd349e6938ff882fb1a5c8a6817c9b8b0a6c41d85d31b89377e4808ad9155d373e46b85cb119937166c983e88ebb373c3ae4cd1917633420b2cfa902ca3cca50fce37143d36fe6df85a50b4e3fc26dfcfa50b463eba61ecdbf1c36168c7114b79a0f20df21c0c3810d620a3461e83f107d627fc109873716f203241e34dbf8b4a37126d7cdaf07d136ce27b8bc09b2702ec6c94daf98ae02d485d84cc9b27031410f4cdd8bda109c66e4d85934e434c4e04d81806600c40004d4f8536174c1f545db9cc638ac2ed8e6a9a9b26d48a34d27a32a38f2578c4fd09b7109457840c189b613fc2808425024608740604d078856131a679c6590b02160c668cde106ed27168b389c4943f287c7f44c9994ee16f453a4c77854e269a62bc0c9226131061ba837700a2415a61ec1871b01287e71d84511fd9281683d83148c6f105c2c5c4ef0c6e162a412c66f140906860d0842b0bda209447d804d170a3aec46e499189ae26441ff855490bf27dc50f8a68847f08fc04e885e97ff06844ce811d025a1f820d1c53b1845037606e81a2971f32646f780ca970f1f846244b6f88621f845154b338856335a58bc02b067223c42f58e5e95ff268c6608cb895e308741bb499189ae26442fe4ae9877e3572572c1ff12312ae62a0835c922f2fa4214826a910741b401243fd922e0ff444148b38342267419fc13302421f8211fc5eb01760cfc11f82e290c319f412e85ef1bbe0b8a0dac861036a22ca471cac508a238f242ac8551a4e238a554c08d01952a1e4f68bfe94a709146c14a258856375a4a1c99d1cfe068248cc919040e250a460c8c115d22894597421d8cb60872516c68f1b65282e09a8c6e8313191c0c44085819e02124ddc4fb1d0126e63578c76934b03ac4d249938052264a4d1c57d1d1924fe03c8b8689171364245456183c615821a2c01d06890c0e0b58302922703647a248b180fa2c5a377c16b0ddd148e29188b0891b19c44dc426b84d61232460c9131072081c49f45239182148c29689a2936f04dc529498fa00a39242288ffe85cf17c412c903110260d641968aff012e0b0617482c105cd0cb662081fb05830cb416047cb8cb60dbc3e548a1882e1054450498b84be35324b5c4df0a3923f6508829490931a3c42448ef84a2097c1b98da491d3097c029837c9023196c3e5c48b04391e566f0846d06f908761ac8de1043a22ea3c4c06d078119ae1c288bb0cd51b3e23a8d8e89b70dfc32d84db09b2030233dc27b042a11cc61d466b9716009c06046338b0228ba16ec2dd1a0d189e12f8d4e8bff17fc64a4603820e335a2ffc2b51b09172679e81651c690c961928e0a846b024c11a45c78aaa154c32d8a1c8b8700942a945bf86860a7414d819106220c3c6fd439f891a097c128839e8a63196c1ad835c891b0dd41be81311175101e469837a873f234c45d837683e307d40f8851a86f302ec05c80bd04320f1c23f422f86ae1d5c37d407186b20e7a036c06d00e208ba036c06d00e2173c2e38aba80e301b4038848d06f2101c2f38e5304c228ac32b857d14ee19ac82685311bc2180a298c57d0cb210841bd437980e2101c298848d00da19d453b866b04c228ac32c8378880f101c246c071091a33442f3826111d228ac32c8a0a8a6717ac6d8825906721bd41748297052a0e1403a448d891a01c466882610bce41ac73b45318bd210ac6698d8702462042246c06d091a171c54988fd150e2bc4554437986f23ad2246c5e919a2171c038806d0cea1f345498ea72099099e65d81d1075a0734082808d07be43f467c4071891a01c4117c06d045d01c6246806d0cea01c400c8266880f01b4133c26714ed01c6203825b080e))) (q (ReplayFast.packedGroup 6 0x4ac130824506b6371c3c48ac1156e328c54c41498a9e34ec5fd412b86ea19641a5837d020e011c1ad812b1456371c3c487c702922b041bf87cd09810f9e209841717290dde20a8417171104ae1ba83590696018c1be812b06b61e241bb84c719ba2e2a1bbc0470f8e0dda1bfcafb1ace27020a4c149134d0dde6e38ac315822adc2e58d8521a605221adc7c300c50cee2e48fe085cf235443e88d71a02214210ec20103fe2cda10dcfcb1faa0b1c76541bb918a080c446411b8236373a0a4cbc11ace2b9a09dc7890f8d046e2e785cd1195026e2288f7a80c7026c12c811b1026195432d83570c9e018c3bd82e7098d046e04d88130436026c409865504b2196c1ab864f00c61dec29c88130caa011c3598c43098d026e117811b013604ec1bb864f008e1a243c4814882772b140238789027624140a4c52b077e1f1c7f0413b808e0efc3c482210cca0cec081880110f6157c5cd87170292097c09d85850ce203f20a4c21b06e9026e08d814906fa0ddc039825f11760d6c2798047043a026c87b80bb188a06ea10ec22106fe08744a0437f877e08844008d75106508762798157018a08541f381bb83fa20ea0a4c26f023613cc19d814904be2374332804709e615045cd84c7027600a421c837f0ce2147c1df822103763a2c2c288250d2e23ec6e68559043a20044c7846d118215b445f446d8b9615ac461421d877e1bac1358a550b9608720a4c4f30a820cec33883750cb614740a4829c86ff0efc110896f0dd621a219dc047188226ac1b883e70539046e117837f0236086c1bb411b82360dfc4828047077e1e241108123026e0cec8a7809b218a02ec0ab82bd02062004428883f10fa231444688d5054e080c7b7433b826e048c08d837f120a011c1108ac503760cec128846d192a30bc2ec854886772b1419d45d9941a055c08145498f1221ea1bfc047023608841bf825104be3344014854906ee122c1a5864f214a1764506815700e625022ecc7891002214443e8d6711a915261bf825f0236152405184c5013515261bf837104a2097c66882610236011c1108665158a06ec60685d90a9200a41df87890552381c31386eb10a221f446688d511a20a9c3ba45d98052055c70380c5107506ee1df855f0b5219042ec81bb0381189e400847304d50dfe08d807306ea195419dc6651bdd046e117811a82e702ec8f0411b823601ce07380728237046c128825f19a205cc014825104be325402382210c4e040c1ae8671067505ce08d825104be33441308047044219ac0b9848b1282028c1bf4173808e046c130825104be19ac0b986730cf505ce08d8371008e0984128825f0cd632540b9867b8a72088419d800704d505ce3328cf302e519ae6688627805202d40ab411b86ea41ac32d864f02360d7219dc8010f12214441f88d7118a2234101833a82370dd41ac906b0f2a0df409b811b00e631141ac81fd0c4d197661f887e8c4f02ec13e8d3082370dd41ac906b02361e52310c1f70811152629c8dc682370df41ba829d0cb613f432c84c70236285a031c66500e601d407280bb00c513ce6cb8540898719c4343447592de3f82239c9610b8229521f3c0c501720d221c0d0bf07510dfe40083bf044221046ba8835106e20f431088388683193c32d90ea866307242534323a17e315c3bc851c86432a642a48aa4863719ec0fe42dd9dba388a13bc3e7039d09ae71e8f8102c23d0a10ec56b155905ce07b865c823711d4204407393861b8c022837c808f0dfc02340638fd60b82023c073008e01cc031811b042e27d440a828d1b5d046e1cf801f00c62de437180bb01720d041f48df51b920f1a039c17300c641e45bc838106f9011e031811b051a011c03989ff06ee196c3278daf20c2417c28c407380c62b14039818f02ea414c28d411b86ea018c1be864f0cb641e437d811b052a0fa4098c30f1052435a08dc37500c60df402280e50dc6063c0ba90530ebd018e1bf8063023619544ab8377026a3b942a086e68237046c13b80628237018c1bf811b02623b9400c41318236256c08d8b9b00c60dfc08d89170262085c2a090b50437193c298413186fe36bc031837f023609ac00f802919362bfc0988127102a0b740e9413180c60dfc48b811f0662098471d411f805219cc55c411b80c60dfc08d811f0d620fac1f882190046315c01a912b0c5d047e031802300c60dfc08f8377026a046c7728daf0e12358a08fc063023e085c09381cc823f0d6c327865b06fe047c7728ab8823f018c1bf8be909b6131a08dc3430436087408d806306fe0ddc098811f12ae19941cf8e071dca14ac2a08b1a8237086c10e811a85632d3c79e411b86e20d6c327806306fe36dc08d821703990876031837f026a2fa447484db05ba074210dc37f00c60dd43278847102a0df408f8db70237193c32d8ab8818327042e589ca815720bc57d406386fe03dc1bf8ee5043602ac03186b10bd22d341bf81731be607b408d89ff06ee196c327835b1572030470d411b9ac6130c83840c198ae159a031c0ab0236086c1bf80c106ee0dd485a805104a2001c10e866b00c60ac414d883b0ba6032419183e920e2386a158c37f01820dd41bb8051216a001c10e866b04a20ac44098de306820cc4325800706fe371c6a380b5034a348c204840b1a4e041c28f90b90eee36ca031c37f0436) (q (ReplayFast.packedGroup 6 0x302038c88d043a246a005c3570d1e026c332807105a2096411a82df064a002a168c02300e3026c1ab868f00c60e1433282d100e2096419c85eb05d2002c03a804b052e16bc3a685ad0bfe3a2a038c35701360b4430483ad00c60e143478c89057642544d9807085a3011c04d83571c3a1a3c33282d104b20ce42f58db105be002c17482b3009609d45e78a1d05b9085606282bb0759046e08d889e8137018c1c387891586011c10a8063070e153c04d804700c60e1c3c482150f8e19f411f8d3712e1089614f89fa842b0d5c0318387042a089216fc2b5178908961d483af1b120d6a10ac09b06ae011c2bd867d044a08541b2424b808e1e24031838714d508fe3c48a6a842b08543e4422588fa0eb210dc127119906ee06481891c5d04de1de815d1b81046e46684171169026e0318387008e026c08d828f018208fa08dc063070e026c023823f00c60e1c33280470d66046c3c884c68237018c1c3809b008e08fc0238063070a0e1c04d835702361274005411b86ae001c1c087890442022438c8f8b1cd63d3c0b080ab837620fa04dc063070a011c055828f0512026c03a87f306f62c040e9821517b1026e0238063070e0e14055828f0512030404d906b0fe60dec32d8359129205440248504813708846e383bf0a56150404d8f832016230408d847281831fcc00540ab80c60e1c02386b3070a1994125846d077e371c09b8135150e27b46398c2b0ce61e243e3855f0d3602ac57a8a590be6074412c8063070a024c16f831b02a102ae3328387008e1acc2af869b070a19cc4f68a87026a16843f78add1022310c24c84a50b720a2c140835303a626841128c4505ce086c27480ab01820a9c7838f3b02ba389a10dcbaf04350c864da8ae11bc9046e08d85cf0b9a2a245f0413780c60e1c1c2824b08da04dc3c4832106de147c6e391ad08d6377c08d44738b96288a190c047077e018c1c387890f8e157c6e389b30ae6160c2c08de106f609142c283210b1904de263804708da018c1c3824b11de04da236c24b08da2fc4011446d86ae1a3c1258063070e011c1c284730a3e26cc2c185810f1237840058245097e46b4205846c897f23042b88be288e72124125c063070e011c1c28473077e371c3c48ab70f8e2b0c2e5824a893b09643ab4473808e0d5c05a87c8826f1f2c1bd84d5077e19941b78123026e1e243e3855f09a511ae20584098f122adc8668ac087cf394c1bf4397872e263a1cfc53f12090e5e1cb8e4108ae3ff21cbc45d089e390a1bec891111e225a11fc0890f120efc11f432d8a1a17f210dc21b0e91026e0e0837501360f9a190c5cd0b962b0a15fcafb054e2702149caed094d092e2a0852b201508fe3e384c08137043440040739bfe026c7bc406380e60d5c03188130045062606489e4823f137c6e8407380c60e7c08f8073102636c40c4853280e7018c08f823f0032371c03987890496102c0fe8ab721062af2139d00f200e115c725423fa14a08fc327846a849700ac15f80470f120efc5f48bdb047e371c3e38ab7049607f41398417157a17047ff423f920a429411f84f284e72f043008bbc849740047e68417072d047e0398047077e018c26387890496268c139840b09b6100414984c108e60c843ae811f0b96170455d429392c2295414985c112dd0c861be8ab484e701cc26380630812092c02383bf134609cc55a837d1fc909ce5f4802b064209cc02383bf093a1d7419684171ffe3f242e085cb138a2fe224ec04708e70efc7f2440980c62fa426389a30496011c4b78a5506ea258420b84732101047e3ae832d0b2218dc122851f023d0e5e5e08c7715cd0df62fc8ab2865b32fc5dc432184b20cb2149ca5521022582125c07303f908fe327882a845f16942d18fb0823f0df440a84c280e7011c1df8073045e020408f85e90c4a35f2093c4f709d613ba08fc063023e02243378089073e12ec2c08d8e823f011c1df822f0102018c03986b31afa022411f84a5023e049c0e8411f80c601cc26d839f0802047a11fc0630c660e7a117c073045e08fc51d8649214908fe0318073073e1e241ff8be908f21184190422f80c6011c1cf84bf0c2202246228215062208bc11f866f072d08fe02386b311b235f2117c49d039e28540e8407380e6365c0398b9b045e018c11f839f0c66022211fd09f086502f605d80bd0c2501ce0318073049620ac117823f0cb2196c204839e847f42742194073808e018c14984c718e614ac00c823f086601cc2884475860e0d22149c063073e0a4c12c88470a810a4e00f80630a8204d4780422f80c608bc0938981073e007c25f8ce91206074a117c66521be12fc031839f045e0a4c324867301121894311869a8527007c0158b63090108be327822f0a6108fe1df8474845f437c031839f07fe2fa427980890c9e3aca095cb6b17523322031c12b00c6324c117412b80c604ac409864f0cce04ac818806304b2204c327865b047e0ce46d891bf0526063c0ba8518847f04ac4098655047e011c3598c428983001c5ea43e794aa0dd429384c0847f018c095825910260d644c5823f098d0dde1bb83e7176d16163c48ab68a9f1e2438c87c7216e0d6a293c7c70a4e0dd2236c5911a7613a21baca5f07662932095c12b06ea3b521cbc5810d9d0dfe14e839705310dd6095853d00c50d6e3c48abc8257) (ReplayFast.packedGroup 6 0x45744bb40f9890e03e47b4815d1f52308c15584a10926385475b8fa700623e9422a83f9095645741cd415d89ce09bc27e8e151f46056e82380d5006e002403586cd0e2a30547d240f9801203e427e84931f523e9c0a184fb0aae3eac7ae8545116e224c29688bd05523bbc2a74143934a1ac438440f9958a1a5c6898d1501f23d5c18a40f9896e0cc483d400982b63da407c8e1500123ea40b2816b0dd5002607c8e1502b63da436781590286087c0f682211b26002475b8d131a2a283405a84870bd2053c61391a51f3a05743a88975058e3e3415c8f9882bb056c7b486cf02b2050c10f8d130442345407c8e1503d63ccc0ae8eff008e02d450685e9184e3e7409e84fd1f461b6c36383b71f59050e0db815b1ed203e40ac8d131a2a05a47ae81431f463d5c0048eb701f2385401880cf0d9e414c2668fab096e0e220a1c00b09fa1ad433b905909e617b40a1854e82d3056c7b480f91c2a344c68a8eff02ba3ccc156816912060c542f48caa82d303e470a80091d6e00c406784b71f4a3e9c36e82f481f300240ad8f6902b21b3c15580f904de270c0e8821f044202d45ef880e81f3056407c8ac51dfd057e09e813901fe13fa07cc10702b63da47d4815f1e6641840e8800982b2002403a8e1480130c0424b8fa70946121c0ad8f6901f23d740e48eff01e606dc6898d1502ba05ac7998fa9055a05a42868b05184e3eac7d08f9d095a151417880d700110c060ad8f6901f2072477f86cf1a2634541938e1500663e9426484c7096e12ec6068fa71f5e3eb47ce85a310b103e60ad8f6902b21b3c10f83271c2a016445c8fa302b63da40ac8d1503aa07bc0f681eb1eba3eac7d08f3300f2057477f8c33035a3e74243849701ae0bc47d383f7095a03e4180416983c614347d5416381f6122a0adc1691e66056c77f864d1c2a1b3c0b189871f5105a63268e1502b21a2477f81691f523bfc36786fb03f2270c03a800b03963eb47c6850d1f46162401f8fa509620fd42278aeb10aa108a37dc0491a620a34120468982b2193470a86cf0ed1193603381f902da3ea434484b11f4a059c77f864d01f603540ac800b09163e8c827803718c62baa1c4c3891f4d1bae2328efe8dcf38547d286dd88ae3eb2367c0ed126d1a26286864c8c83143479942bf857e28aa2eccc8d19161a6a2e4c9a31d0632e2298c5d91115149e1d985c8884f35343204119987214c421380990a4e04640e84427884e15f462445318d1214c42a7468980320f4e2c68ec48437080c1e9821b1bed19ee14f8e448cd7341412283cd158e0c5c14f8ba288db34d40fc846c8ccf0acc17246559b76178218cc493098d0b363c48862854324040888a98848f1b74256807d01a2241c35e8209048e0a8418c82cc87130fdc24483010712021a31bc4b91c19041632b86590209122e27e8a3e826f13e421c4063826e122c0314633803a3392313c627050e0a346df8f971f5a1edc7fd46279c7e168c71e46138f122b0a2b0c7e10185000e2a0800289d703cc2a2856088ff13ac4ae421988fe0864065461189aa14e433886870a0117fe0858201215517f61c686c284d3273c124896284ab09a412a81508be7360403545e380be01f425591768bb324641008ae516690af601182bc8b9f008c1a9457f8afe113c22e8e028b9317e475786ab0a8a27da2dcc647075916be39e858d8ca2379a2c1c3bf01010dc65e487c8823f03f46978cc106e2047a2c0c03318d115fe7c284571c0115d64e883a88abf006c705454f8f420c5229fcb11124a227c7168a088a670d4c47e4531866e09740fd426d804e006c13644b19f4a12c47d541b5836a17ec18644df89be28bc861851c8a4f25640a88269197114462f38e53085e268c0a844ef824626da275c9a70222237a149c293098d122e0008b0d05963c120f3c1e7091513a61a18a3c88c704cc231850488eb02f423a44db962e05420ddc1bb16e11276124849c89b3014413644c3854e278a260c0c5018e185225fcda113b91296316829c893b43542c644999a362b52239ce8904d911b63b38a68800b296457a800488d71c0c0e64407a00a16ac7d943bd8aea0e7e124858c870f22944568413112d0df6450837c823f197c08f423d803a08f21c2c391073d0dee26c8c2e86ef002c525436f8716200a1acc6b114590cfe4f58e84864b0494736431ba23628aa173c33710c1099e5e48809192a054427e8266814b0cdc05240b381660cfc56940e581ca0ba216fced714f10b7674e8c0a85a3061428e42bf8cb215f42bf840684c322f423388a684bf14ec28342598bd62e3a0d0cb33034109465f1894d04062cfa125c0ed099108767f788e31fd5086e18b8bba812b0ddc04a4215857e2fd20f8c4d5146506ee2e08be48293178c7758dfd02ba3c92060c8fb00962372031cb0d1df5002e03183870f122abc125804700c60e1c00587890f8e42840318387070a152204dcefd14c501c610e8071040e2512005c0c10136002c29940c18046030208dc7c903e20ea2060c00b06ae026c03180470182046c13085e71ca606ea08dc063070e011c3c480c100160e141ab8e1d042a09141b9825104be046c5c2840b14fa1e240a48ab6823708842958541153226a408d821a842b018c04d80c100160d5c3328215052e1a3c60642158dea0eb20ddc71d037608543a240c1851e))))) (q (q (q (ReplayFast.packedGroup 6 0x2140028fa71f4a128475b808b005e1bea045c6dd1c2902167d58fa5000a3e9c0438eff0a1a2c2c04e8f32800b029c75b80851ed2021c77f81bf096e07847d1803f000a00240c3848703923854827808a814f125c0c3409da0ee052a042c0851d6e12dc24b8902810b07840028087010a065425b8315235a13ca042c07f1c2a033c70a81e11f4600140438eff00123e9482785f30d961d548928aeb016212c4113864080431b8437f874f15d500160428eb7022a010c3678005092e0272002c0211f563ea47d280871dfe3d7407980851d6e00240db814d000a3e8a010c0851d6e125c010801f16b9008608b8fa3097a021c77f8f5d01e6021475b8fa900121b3c04e81b714ae1bb413880211ed212044c985430362029c0ef86ef1e660fb470a4021810e3bfc7d48f5d01e6002452b86f1004207cc0ae4117810a001475b40859eba02147b481ad1f56021c77f81bf1f5205740f980210de2063a010c70f004102167d480871dfe002408b8e15019e3e9422a89771eba06f4181808503163e8a08bc08703ae3e947d481e31e66113408b8fac83c73ea40438eff00121b3c0bd86e300923e8c2838ef4822f3e941fa80871dfe13b402f81f9007201dc00486cf01e2078c7d581ef03d244243c180b11b7e045c56587f7069e3e64116836683d313b43a587250ade14d20f1c93120ee2c4a0d6c46103c6021c77f8fa9001203440ee81bf0ad2082c0d6870f1f4645bc5898fa483c73e9c08acfa91c2a1b3c25b84c9010e3bfc0198009090e125c2498eb71f46116c04581bd1eb901ae0f4806a805f060c08a4005800a021c66386cf009e126c1ff843b2312078c01785ef177e09543f0859883c7126c39440058d9e126c8a98ce7000a14e400c8cec83c3124c0c341d99b7e3eb2042c0871dfe06f407986cb0d9a09c436c81b1010e3bfc0de86cf03c607847d58fa1097a33e44848084822b016c79941138d5a3aaa02dc1d9010e3bfc078805b037e00e403e80090d9e052c37b913f20ea1b643ce870f0fca045408984870912139c7d18049086a226c1f98fab048e1b020e4c6cf092e072475b86db0de244fc2668f5d010e3bfc00485dd09ce1c8c799818309e509960a58f3284af021c0348efe831f021c77f81b901e600247d4818f14ae38540ebc1ad1f4507260438eff090e125c3f28eb680431b3c69184b7010e3bfc382844100423e7466c83050c5500860eb86cf1a4607247d78fa503ae01e402f84b300410726004830706263e740ad8fa0835b0ffc0248cfe831f021c77f80d506063e8c8228fa50a861154222415d83ae021c77f80f31e66057470a80d511320c0c3828fa30362062e2a1904482bb07e4043851f033e3ccc77f80f300120aac7d18a57159a1bb20adc0d912e50536589825714ad051e7d4814388b23eb201bc037073503fe45c8eb6810b3e640428f9c81f33ebc1798f9c811725dc0678c1a80271d5489284430026051a043c0f901fe021c7b4818b01163e8c36789871c2a00dc6898d151f4a0534365875515d62c2c25484b11f4e13240a184ca829b002468a815c81f303fc36789870299021e36780ff130e38540458fa3208e03fc004808701f2011c0c7853d02b5063e32e883681f3021c07f815b01f214f409e408783f2056c07f86cf1a2a09bc70a80d51eba021c0c786cb0e7206b482984c719da3eac7d38fa5090e2a120d6c26519e9063e0458fa301fe09bc70a80090359021e0458fa301fe09bc70a8037036e002475b818f010e1b6c36381ada4063eb20c7c6cf090e12245068a311a463e9a0adc0ff01163e8c07c80090a8241640c781791ed2385479980d5006e056c03586cb224a05963918f5c82b703fc07c8541031e053670a808b209503fe07c8ed50f9a3ea2045c0ff01f21b3c0458165029a10cc0d6853d098e00640ad41ad81f21b3c0458165029a1084201843301fe344c68a870b147e1504338811f057e131a0b2c18f0df505367d280091c2a12842498eb71f4e050636e816481173e947d4808b1c2a050400484a109263adc0b48fa682833e9422a80f900121b3c21083ff1f4e05a45858eb70e9606b48a987111ed206dc583889b1f55022e02986cf20f21b8c0ba8f691e66146c44d805301f203fc0058141090e07647d48fa50942124c75b8fa701a2053425583f9036e1bdc89f918d0db2178c237808b05d60a9416182bd1f3103fe07c80ff01f607247d485190ce21f320e4c0fb1e663d7400487230dee1b6407c908d090e157c0e4854120b2063c7b48e1501aa128461a8eb683931b3c6898d150a7a19c43b480fd0b260a620adc00b1a5103e600486cf01f2056c7d181c91f4e0fdc44d8fab193e0ae4137904f0a76225215ccfab1f4a139c0048fa9089a0c2457b8f68839303e40c3c6cf1505056e07c86cf09fa131c26484bb1f5a24142da8dbf00da2af207ccd1501f2056c611849f191d05ae16582dc82b7121c27380091a2a09bc27e8e151f4600dc29d815b1f4a413c60a87350daa05764bb806b1d6e035c6198f9c82b73e8c1378e1502b63da207cc48701f205ac0c5815d1ed105ae07c81a31f5203e424384e7094213ec249842b1f4e05ac0c381751ed23ea47d281c90553114c7d641c99f523e941fc8009061227f47d585190a8612e432786710ace28746e3416b9d6e002470a8fa502d311540b2c3f90956) (ReplayFast.packedGroup 6 0x191c2f482e5074e024456b862e805b1a54053808b012e00b2054ca6503cd00b62aa865b1bda00b2053c0870bd21a3423b80a9014e1a6a054c647143a0ea41d684c51999029e19c80a708f217a447882e9174a025c15a8150814f021c1af8a1d075a02761598bce810f021c5df85570c8a138c045809709b5022e2e385e90d1a30343338bce810f002c012406b8bce385a034c00b13bd016e83d89028087043408589d2807f01d40e7403985660ee41d54037842e30e2019c617098d00be2c68e7480430644188827e8027153425f40118f8e3dda004c10502a100160088f69000a3e9c0438eff00123e942558013004206dc017817b05563e8c0198fa922121d1c3ce8a5701de0fb2019c60d03a100be7d28e150dba021c77f8033000a3e9c7d280091cc900860088f69002607ac0028fa71f4a021c77f80090d9e418410f8e1502fe3ea40b484551d6e2c2c45c874b1f461c9427687890a6d004e00980051f4e3e9401b86f7231a265c0108fab0a8a3d72010cfa5000a3e9c1fc84ab1e66004c017844b006e1bdc8c689970a86444c2d0802100223da436781ef007e1fdc7cc805b007211247d08f5d0b4200447b480871dfe00241cc81af1d6e010c70f86c30111016e0088f6903de1b3c3fb8f99010e3bfc07881b71eba300c3be8fa0807f3e940028fa707f212ac799802f03b2112a01cc011103a3da201bc0051f4e3e94799802f07f212ac22580871dfe03c400486cf0dc2393c7d58fa115ae0762017c0090e9641d40b240219e663e940028fa7010e3bfc0048e1500661b9c0178b0a8027021c77f8f33000a3e9c7d284ab0012121c0108fa309123adc0098e15209e00fc575802f8e961d3c83a86d517d6089a009c0871dfe03c40028fa7095600447b480090086182c82f81b71eba3ea40ef844d14ae004c3764021890e3e940088f690d9e008475b802f1c2a1be46de402f800a3e9c00481408043121c0088f691a263454010802f1eae131a017c6f90fba0a52010cc0d098d00460178fa3000a3e9c0438eff00223adc24487e50db201a47d24011807200dc017801103ba00147d380871dfe3e9401085e300d644fc02d904e80d700dc00881dd000a3e9c01083550bc501a601b80051f4e004425681dd00fa017c01091d680b718341324021807200bc7d180051f4e004425680871dfe002406880d51d6e38543068f331f5a03c42278020807300bc7d180871dfe3ea42768507028600447d4856916ad00de05480871dfe00bc7d1803f000a3e9c00480371c2a3e94827806a806f021c77f803701e63d7201bc0371e661b3c02d8f9905ee0be401c405b806e3ccc02d8f9d005e3e8c00880051f4e021c77f8009034a3ebc7d28069029a3ea43068eb709123eb43f28c6b0fb101a60438eff036e06fc7568eb680b71b3c17882f300733e842388fae806f02b417580051f4e00bc7d183f7010e3bfc01f801103ba01f400480f102962b2c01b8e1500b63adc01c8f9d05da3e6414a82d90b9e453a01cc229051a3e341168f9905ae0aea01bd0750da2095a017c0871dfe00bc799814b20ea1b4401b80691c2900de0178f33006e00147d386cf00b63adc250918b098e132419c84bb01f100de008802f1e66021c77f80f1000a3e9c25681dd00fa002468f86fd01a23e7475b84a123160ce4263402f806e1b9c01780051f4e004425680871dfe0aac0c18fa90ad213ac7ae40379eba00dc7d48011000a3e9c0438eff0a8a11144878e150e0a0aac89f818304c900de01c86cf0942021c77f801103ba00bc2b480371c2a27c4024851f0fba00147d6829501ea037c81f863b1b7e2dea01cc1f9010e004401785690396247a01bc0330736233c234402f810e3bfc0db81bf01fd00460028fa7002212ac7d24011805e3ea404e80111f5e022c7d081db005e3ea40028fa700fa021c77f80a71c2a00cc06a839b006e1b3436882f105ee1b643888f9d00723adc7ae82d703720c0c8c58fa2814f00447d7808b1f4200bc7d48fab03f200147d380871dfe1b3c0588115014e0bc417b8f9d0fee0a340f98f8d1eba067c07981b905563eb47d1858907ee111c5b287350de5045602f8fa481633eac01781f9010e034406c8eb71f3a03d40f98dfa814f00447d7808b1f42021c77f80a703723d72053c1db000a3e9c03e873b0e1a00240ad81a51f3900e60ed80871dfe00240df890702b608241618f9d0792003a008c08b1f42076c0178fa9000a3e9c03e80871dfe00242fa82ff00223adc01c80d1037e029c01b8fa500be0fe45c08c6d0c4e1c340ad8f9c806f016401b40a7805e3ea404ec2a91f4900de865839a802300447d18fab0d9e12e435c4011805e3ea40438eff081613b400880370a0e1fa201bc02f028d00460178fa9028600147d3807d005e3ea40458fa103b60bfc01b8e15010e3bfc276840b0022034406c8eb71f3a010c40c8fad051a3e342cf850716b100460028fa700fa076c17f80371c2a0fdc0438eff09da00fc004917723ae31b4378874117da1c3420f848709123adc021860b108a06dc161815b14ae3e7400880df049a3e6201bc05908b60354865803681173eac0fa86cf097233347cc802f1f5200147d38fa507f23eb42298ad717a63ebc81f8dd91b7e3e7468c86190c0902163b089130e5900be0428fa5005e3e8c2278fac805f3eac25c86cf0992)) (q (ReplayFast.packedGroup 6 0x135451b8504816f14ec038818f0442147c1968cd703e229644f580490f1225042b888c480e7004413a8073016e063a039c0110c1601cc29d80dd04bd01ce3058221117201c40398dc713fe1e2429f401189aa427400880db0ce6046c615863d0a39046e08d82e70022073410880db0ce6074404c909d09aa14140ef8af5035a055c737916503f9046e02380db0ce600440e8808d0132073426a850508c64274331878b07ca19f43f68081191e362c16d83aa81b700440e8808d0132427426a8505039a264451b80db02361e2c1f280810f26131a08dc01109aa074404c80db213a14042318505045203dc0f384c681b71354008850503a202644c8909d0a02118c114840b039a08b40c7878916d2290c07b8abd0982089c52c827d0329004608d81e9026a427426a846301b608b40e4818f0f120efc3e38e351fc2004443488d511ae117c76b4011877e1f1c7f08e35067605b42328010839307a409a81c906f6131a0e4c4d508c6048409a815109fe08742328c390391087626a81350a2a07a42bc90528393256452c411b89aa04d4090909d023615e426a909d02420d743278381039212e428d411b86ba193c08d41e989aa04d484e846301b608dc090822d03ce063c3c48a7d043a07a41bd835d0c9e2bca10ec3bf0f8e3f8471a845f1fc504d684e84d508c6048409a84fd047a095411b81e7045a00640f4825704c2073c046821d11362cf210ec789156e29f40c7824d157a170410e42619482095e61c8a19134a009212ac4fd098e17c461c80eb048d093633984d10c4108f611b823d077e42f462b81e7099908f611b823d03ce09342f884c6849b08dc0f384fd0af2131c123c099052508f627e909d09aa118c06d822d031e1e243e38fdd1c6a29f42288fde81b741e437180db039d08de116909d09aa1a3c11b84fd047a063c3c487c715d108f634686510c921a3c191808103ee30e442d821108ca137a11bc6490d0d08b684e861084531be437180db03a5089e18f8bfd00321aca0cacdbf0329082e0c782211f0201c63c4807084132f8c128856e83d7476c1744011877e004206ac18f04421e2406a80711ef907a60a88bc91bd9079e358879283c71f1450441e19ae20a3c2a341df9c0a1412072c625098d02ae03a80e50dc501c603880aa83b308441f740038512000c022c2870d620fc407183eb061e07b436180cb20f6008c62b4003808a0a2400582ab0a0e1a2c0ec8003007e0b32001c5070005076607181d920f613320ecc07503a1057e63e8c7f0d350116143828920f20f741418ed30f120a24143800b20f20fa485f804503b204f40af863313761b142e941d98016041c34589e106d20d340118a5a83af1e244b841c989ea0ea2021ce69008623d408788e0837f196468841bd82021eb20dcc5bd0b8229ea0d8c00b02d106be5348a50835b135c66b87ed0aa906964cd85c11381067e26a868680ab01541bb4195a1022e545e88ed117e9063e0058392818300b40f381a1085603020afc15f0a0d062e1e68d05062e09145bb82e281eb15fc07a40ef81de39ea0adc1db02b504de2008136830f03ac44d417b804e08f20b4c78914890596168854082bb395c295414d821e37e20a3c2450435050e2f38e5304ba286c45c82c0810729d40a38a7b02ca05740418a79029a2922041c8f314e6179c0b289630f1229f40a18d4114da297404182031bee071c0858a6f070a21a20b2c3d302c71e2453e415d803205741e9802282bb292400c8a790d5a16bc0a6c963069a34146b38245133225ba0a3ca75029a05740a38a6d023205920a3ca7502ba05342438a7902c629c44c9814702cb008c4b18a790bf2185c524834d054e359c1d7896f0f2e1abc1c6808907d628447e3416396ea29ca0aec1430065053616f806d14f9051e6f3825d0cfa17bc4df87e114ee29e40278e3913f5050e479814314de334c5c68a248287044469f8b67048a102c6eb41418426348208bc3370e4209745ad4115865e199a086c249063a0b4c1b681bf1809041619e88a281ff36642288d8c81f321444ae810f134d03d67c48f8708a23822079c6b1191d03be0168882813b1ab404e40df8556270c2cf40d584c22352058ca010b31024630089dc81170a844f040878afa1672026cd8705560a72016c0ef010e1ab4005802d0d62008c06f85e90f1202c404885c7094e18b45e7914f009a0a5c23e830f04f6022c1d34091810e02c407a802d01aa03bc00580230a2200943568789003a23fc32c834b0ab211840798abd0cda1aa41d783ab053e1e2455b8c75012103d605d80b9179d03ce312836504f618dc1a340b1801602c2077c00b010e037c66b86b10d5a02c40968045175a0e4c25240b181be00b401185e90162018206fc0df09ae10b400580b10aa9037e04386ad001600b435880230d2a1a3441385c701be00746068bcf1af209ec3c4871d0117196c04585591c99037e043802d01aa144435686b10046189421c802b0f120cfc2ac81fd0115035601382ce81a336fc58a40b1810e1ac4012856508f20dc2056c661194d029e11b87f0813b1a343b9409782f2058a045cabd159e1aec0454087810e1a342f485b90d3502464a989dd1b4e2f02045c95317822d1c65e8ddc810f00b42f480870fe20adc2b28bce810f1a34633402d814e17a4346802d0d36171c043809d0672) (q (ReplayFast.packedGroup 6 0x7d40f985590a7a14e4771828b12f6167c004840b020e05d4434880104e613dc0ca88ae82eb15ac0ba41af8d5a179c5b041ada092008207ac6ad0bce13241258a02817330f405c40218bce00843568ee312f6194472d40a78d5a0a341488c1f1455026e671828b20a9008635685e70042039c3ac80de8043026c3ff809b0926008204dc5e70d5a2d840d740218d5a179c3178dc316c200841c683910376165c32c85730cae0f4c2cf80a7048a002c33f851f0bea185c29c851d0aa2071426281ad004611c404d839710d2070c07a8ca913ae2b8c52840f5961e07044bf409b900225bc1ba809b12be03d41038b410383178477b84c2835b19d42c39139182e0eb423881ad12de354c0e041ad872e06b46ba891c838b179c3568b61140d070e52f8ca9151d06be2f386ad0c5e00841c68889035d06ee260911080431ab414d8021053906be2f386ad0c5e12ec51d8a310c2906b67648e470bae40320a1c1ab067209740a18011049d06ae0d681ab0bde287450d884f0672097415982e90972096445c41ad8cb2379a0d5c02f0bde286c19c8de704ba195c325857d05c60ba4159804f0a3a06ac58e41a58106273a0cdca0d01090656117840682fb147c6e1415b8d5a17ac19c89c7115104be0ed82f102b61c440974175951e45544eb40878852021a042c3d115a90156331823b00aa1364281405380a602120b6c053241904d602986fc825f014c35e401780a6005a092c0532269046e02990d081d738cc6b440e59282066c43d40dd9d561a5c89440db882e2d9a06ac249024d034e06982c9059634b2069ccf7058e33ea05cce211cba16ac73540b792aa17e44a940959bd6219203ec635069618e403dcd451a1e1e1a03cc10718dd01de00c825a80e70dcc3198051027a325460b84fd00e6192428c407386e604f42c980510272198c07e85950856198c339818f07c628f4683405380a601cc334805280e701b433c805280cb23940774053801601dc029807300c901de3e081c300cb01943c6405380ca014c03c80770f1e01ec3d2407380e601e403b8383038901ee64887da80e701943cc80530fce070c40b406580ca025403280730f46019403e807b105a31d4411811919021ff2039c06500f201ec03982c300450196029806480d7043c547406580ca008c3dc80b70f750196035893f00d6236c03280d51242034c1e180b900d601e403b8ea31d4a1a8c74d40d380ca035426740b980d602e40f781ce8173035403590c3127d019606a806b01a624fc03290c301b501963478a3b127e019405c80c7090a0ffc12340db80d6034c61c81d10f9211948da40d380d624fc06a8481018e12f406940d580d601e403b807b01aa074449f81cf1d2e0ad415980dd132603943d0822d127e01e403d80771d2e0ad415980dd0016074449f81cf00f201ec03b8e97056a0acc4c980e50f3e0b545ae80da81cb083c092847b20dd03760e781d100ca11dc23c820f11a608b463080db839e07445df85511a5e196c174890907510356035868d1d8a01e403b807b127e3a5c49c8a811d4a3a6c351869f01b617e406a87e281b71f4442687de81ab0ecc3e940b780f201ec1d0406b80d61ab404c80b681a7123424140b7990201f403d87b080d7197c3d4806b0d35014e05b805301a632dc40640d3801632dc357865f0f561e7c3fc90db0f9d02de0298817100e1a2c29c8cb5151d014e8ab805280d7002c3cf405380161ed4035882d0016014c3cc807900fa008c01c85790f5e20c458f85c30c8e332c50e84bd0195014e029809580161ed2029c07900ee02543d18c91100a07140298602812b2bf4402807d00f60a8c4188cc3105901ce8d787d680d71fe43eb4053881601f403b807b19e2208c629842b0ff9013635881d90431000e0ac80030c620eec1dc8caf01d6087c1ac806b179e13cc219868b0a563fa43c48094808b198c2a0852b1ad1000e1a1800302b2039c120800302b20112001c00306860a6c13d817d199e39c431840038b7e365c0ac835b00063a64657400382b201d436180531b2e0d0c1e4804d052a000c039806d034a28a410a85c115b60a9c5c1407382b23f4c7638fc51ea6034c39786d91f2e1e244e08975041a25744cd8487036e042c20a8f130e163faa029c47d0a6500f60d789d680771a3c2c140298052004473c4029807600a40c7812f002214ec0bb807309aa198c2cd851b0d8a19242ac84c70bd60ce434d82e505d21bd41228789157a00f406a80e516a215bc0dd8208807b078c53a403b807602dc01484fd002213543318071007a04bc029878901ab094406a8b731579014e6f4840300a619cc362817501ee362c2638e0f01ca16c205bc03b00520044038853b103602dc01e40d592522c641018b90816f287c0ba851b20fa226a01ec78916e224941018b1080773dec0398ea900520b0c05b803b007a00c47b18f791bfe304c27e80d4816f131c5068a31078a3ddc05b8ac504de05d406ac0e71b7902de3318dff0c2e33846068f711f020bc422b8ba080530044663851f0a7608840c7807100520cb466b82ab128215c443840298022331c29d818f044201c477680731d5202dc7be802901b63de40c78221141a0aac0ab894101a9036e75484891a561e24494402980e2063c1108027003600a457a8cd11ef212243c482fb114d02de0088cc7016e) (ReplayFast.packedGroup 6 0xe14546400f80be2a6c84d8a6906d20ebc007405f803a2982029c1ab00ca179c060842b034204b4030400580a6019c0028aef003a2cac69e893c800b01b400e805f000a2cb202fc01d00a6002c0368ac9122227bc1a6805f14d101b6033805311ee080c69a8a4e80cf002c4eb801d00a62944591885f1269017e6d38107063e297a029c8f7003a298454d8aa315421fec84d8967075e0eac14f89fb153e19f45f38a9c808b1e24552403180021d4a00ec78922ae2a92007c34b0752293a002cbcd010500067198001000a1a5434c862f003a000400786610d2a197c33186990cca00c40c180751c32001c6da826f02c617640e981b48063000400786610c8618fc32f8dab000e16cc1448d68803b0074000800f000a1a5434c862f01ce414a00ec01d07f6145a00ec0310002001400781590332064c00e8dad1aa232b46d48ceb01e20bcc25a8134803b003c0cc80528003003c01880010332060431f86450a31000600e87890062003c002865f0cc619941478075007e218c02282891c4a000200ec7890062003c002865f0cc61a6433280e303260a3c83c86e300ea007402482e9000203e484980d280031a6400282e90cc21a5432f85d918e231e464180010b120b2c4e04059821e05c2029c18d1909011600786630cca063409e40319ade197c0228083001e198434a86630d323584229844f1ad2357c13786f9030610cc0af8cdf193a121c07f814b18b61f92007ce330062020c07a80310cc6198434c8433186230a402f80051832016400786170d2a18bc24984c5185a2b5c2558c2100a630740b38c0e806300c404186610cc610cc03340318106019c24380050cc2197c3318665006236546a584a10a8231740ac82dd05860b2c38d8d028063197c33186990106115c6d5854102b20164286800f000a1a5426284930942033c3178d57012e32cc6d18ad7006212ac6bf82f103ca05b202cc63f0c8a144c32f866300b2191431f816480b303ac66f8d6b087e01b4007810b010607740028d4301ae016433086950cbe198c34c804502f2054c0af8d6108a2357c2198493090e03fc5e78d650fca0bac6aa86d68217020c0368d6908aa3582075c00f087e042c15680ea8217001434a8699021618ba036c43f0cbe198c0368e330a8230c207ac0f5186d01b660e81851c6630c2007c00f010603d40948005001e198414b80830cc61a6421984a105d201b423e816b01a700140698c51188e0b14626400f825630dc0b1851f0252003a0b5c6610cbe198c4e489cb134e31644e0400f8106001433086631aae342403384330942003c243816b18c9058e32f866302c605fc2a041678cbe198c83441638e1210fa095ce331b55033e00280d7019e3142094c129050218fc32185b70cbe1e2455e808911ce3c0a094c129183a04ac6b78d6102c616842d18d7309760c4430741639abe358422b80051a86035c33086950cc61a6433281631b3a0ffc6b28581198a057c3a782d50daa056435b4163800a350c06b8d5f092603fc6c88d648257001414d4129983a35bc086c45d0105042e00286950e6d03fe6af84a118a9019e03380ff01eb03d42068c2881eb113c22b8c24812f319462e84571801003e34a86990cca30dc6778dab02ce05842ec80971965001607a80050c8618fc2db400582160014007865f01121c646da410b8782003e00286610cbe001a002c10b052200146b7800f0cc6198432f812b1961003e2e68082800b03d408582910686197c55e8339000a35bc2d2800f1ae5042e07a865f02160d0c0948abd021a058c52380050b4e3582094c12900da058e684828b1add04a61a1810b01ea04361228a470531042e31480f50666020c0ac810b1a4a30dc6da82fd01fe19843318433092612845e78da318ca075425786d28217197c473835a81eb0a1c1428083183a35bc22b8d60814f0ecc0c5408382c6029c3cb8a5d025229cc434808314de2d5407a408394e621a4086801111e6002c04189cf0216051e0a3836c821b043453d8a7312c60c740be8129814e26240b1410d82c6029c380851f0d5a29cc337889d195221a2053ca77014e043433685a102c617f44dc875d16fd04362d0810d14f61d746c483af12de05d414f812914f105d605385a10eba29ec04183a70cb2379c53a81b91042302430e410d814e058c32f86ad07c217d485b8e0f12dd029e053858700160692053c96314ea03d4053810d02ea180453c4175a16e05d453981630ede05f65a5886882eb058c1e58a73029b05f42b840a7814e2972086c1b9077903d600589ce8107002c4e7808301ea29740ba869302c6043453d8a3b14d904360a6896302ea1a5c0b1865f049204346828a6d14921e44479417582c605d40ca82490cea312c682836714f21ef4524834b069e0d4469d8d110836103c2ea8727002d06560a6896282eb03d41b1814d02ea258c1348d37205e0d9c1d7867b12dd053653c85f114da058c3498ec514f617e430d869702c6161c3498ec514f632644c4877f029a21a20bac0f514b905360a68a6e81eb058c1c686971dc6058a053d15702c5027633e8721044a2af204dcbcb14a2275c0d4894480432fdc0578cfc8013002c004809d035900260d785e7001213046674009804207d406381af0bce394c1e986ad0fe203d426089a3085e18bc12180a70136147c72980c504fa)))) (q (q (ReplayFast.packedGroup 6 0x2f3c475815102aa1524155804f0d62025c1a18ccf0fe209b436485ad01d6018c0eb404f8a9208840c7810309fa0392024c0770ce610ac2c284931d2615dc21280491d1e1894027803b180d013e03b8673006a10ac21285851d2615dc0248e8f0c122f3c31484d50016025c027838b0a7605041b7829522820152027c493085622e400582ab027208cc07e8cc680931614005802711d6012404b834304da3892024c40b031e294c2c74035806a01242168077009e04cc00d909d141a29040c7815701c9013e0278133085a006c3588343047202a40e9867302ae061c737403580ee19cc03b81e704f209ec0c4800b002242748c58549055600d421b8151179e05540908023146a072c108818f02760ac201ac1fd09761894311882700ae03c401d89b1036600d48c581ce83cf01dc2da84bb0c121894311917d191d026e74985770b1e366c04d41e59a763a4a03bc19f034e10ac0d4819f034e341c00c80770816047c68b81d6833f14e46e5831f0ce2067a0d3c35b01ee16120d2c1a51896069a041c4510105078e294808283bf148404140058aa200120eec5550009076e23b800483b3158c00241d58aca00120e4c4e50009066e26e8004822f1a34002409d822e02720c6c00902f1000e00580028313002400c41158bd604520a7cd7b0acd04162c3837c8113339c5c3400783720224003902681bf039c06f40ef831a080c0b540db869a056a04dc1a50492069a016c3af005a0d6c6b68e92805b00b41d6809706821042016ce93053e06ac2c2802d000a31d42308d7a805b0a7c01681ab0b0a3a4c76c81a8805b020c04d83af1872002c0168005012e06ac037858501de275c54781c501b503be2c283a314be426c08d40b1a19a3a4a04dc339012e026c0f683c503120c2c8328902813707b485380978d6217ac04b80350095025e0238db9005e14ac2a086b10bd60b3409e8c870095021626a853b127500be6dc80470a92000c042829f005e161456a85f5144e3a4a042c0850546001419e86b10bd6253c172828f15aa041424b877d0e861daa042c09716a6053c04d838b1b26021204dcb53018a026c733819a81372d4c109854903f2025c1518005008e056c04d817f0bfe047a054ca3503b101be03b80111d261614058806f01de00ae01580a8816300b40028e671172068c038815d19b6059a037c68f0bd6129c058806e825b080c09641c58f122ec2010c7890041026e3c4809a813b1e2404e40e58f120392045c789011502de3c480b683871e2423f41c18f120a82057c789015d06f63c48bc283771e245eb41b98f121c620dac789164106be3c485d0835b1e2456841a98f122a2a0d3c789133d06963c48a1283431e2458c41998f122e720cac7891721064e3c48954831b1e2446f41858f1227e20c0c78913d105fe3c489e082fb1e2451041798f122a620bac789134d05c63c489ca82db1e244de416b8f1226320b3c789155d05963c48ade82c71e244be415f8f122c0a0adc78914b5054e3c48ae682971e243ea41378f12246a09ac789121504be3c4895c824b1e24476411f8f12240208dc789126503de2e0808281b32efc00240a581b204ba050c5530009025e01a81e6811b109408f40818aae001202ec413010500d634786910d1a001401a833703f6017410b83ef07e2315c3bc8481039a06343a1405d806a1a4c19b82e3238607ec02e82950d1a192432983d703ee020202ec33700ba1a441f7871f158a3b3a02ec0350d260cdc17191c303f61a4416183c90dbe03dc35086bf00ba0bbc115808d084e0fbc4a8905d02361db4157408d8d1a0f241eb80810b5212043d38b99229204d201ac691011a0a3414783f107d61e0405284bb0069023607b868d011a02040d38691066e07641f780810d1a1a4c34781eb05ca08c427880c9168a120424c8096811b1a3416183c907ae073c1ea828108d6109c046809905b21b7c050916d20ba254456b86e9026e185c7098125095a1b9209bc0a10792343409ac4a9023504b63d98df6825717a4358804a825324bc041411f885a099a07ecd79052e04dc07e407980f229a2000c0011b15042e00081bc81ff00042f240fd80020dda07cc0010f2103d600084d281e3000448640eb800203f206bc00107c5030600090da81630004606404b80021a6a010c00b0c360082022c04b197500768e382c50739003e0008b9f06ed001600e800f008a035c0048b2b000a2c9c04185c50bee2ca2002c04501ae00143b187170d2e1dc2002c04501ae001400e800f0182221400480b1098e17b45b040b1800214e42bd866f00121a5c3488681016244a4843811f045230ac2a7894081af00740078b2501ae2cac022876f001e0074442800b003a003c4f780450d5a020c002877f14be0e3c34e8245130a2e4c0ad40d781ae003c00e8b250106172c52f8417219a2ca206bc045045a0012007c00b13aa0304007886f1536081c06b869d0492341454680eb180a2a8a075c045000a1ab45168a4e801f21bc54d820701ae0114602800e81c7171404140d79536259c0028011151a2d5443740d38a5e020a067c3b30cd503066e58044812f4244123406d849210f2033c415010501962e5808280c308440e7405f882e020a007ca9d00122a8a002c00b13aa003c0228005153621bc33886830a722d54546400f91ee0114002800f0222) (q (ReplayFast.packedGroup 6 0xefc09d8d5d001e3e542c480011fb900360148027033e00c429d8549002a001c0d386730b0a13540108011004a1fbc006818f077e04ec6ae800f1f2a09240b690a102d500362f480f306f2045c8e483350dc603141a18ccf009a0cac56b800d0e850086014819f006214ec00a858509aa00ac01087f5012e075a015c19f06c600a401380150b0a13543fa806f03ad00a6003819f002a16140328612804f067c018853b0a9200542c2800700ca00a4005819900ce00ac0088026805700ac2c24029833e005426a80290016075c2c287f502fd00c60cf800709aa000427f402b815e0792013c19f002a16140038065005206ec0278192800f067c00a8007048a009a010c19f0027063c09d83bf0442004a003c00b000d004e0388f76800f067c003801300a6082a009c053000e01cc01085f1002500860cf8073000e00ac26a802109fe46b4083826f006a02d450289ab002605fc031819f0a9200c419b82e9008a0f641354013802a067c2c28051002500d68d68107033e057400a85490b0a025c73380c1093a275c56c81248043001c03984a1081600540cf8a390b0a01442c8400780e6067c00a858509aa42743f78083000e102c0584007802a067c0038011235a02d4083812100aa023c266803506b606e401040558b0a129c2308e930aee2be406d4007802200540cf84d5093e128c24a84ff235a3a4c05a826f0242073c18a80c9097600d415e8055000d020e01285e9098a1b8c2a380f3031e04ec3cd4073898e067c00a80290b0a102403381a480b7019c8404053802a068c205819f081101462a481d70492275c092804f81a62b62013c5851b423a4a00ac05119a6131c02884d50a0a179c0cf801900a2334c029853b0a92005402780df00b60c8200ac073033e014c29d85e70032014466984d50a1e055c0138101010628ac328825b16be075c518804f057626b400a80d7031d020e73e800103c101ce0288cd31419014e6638051833e135406380cb0a9202fc00c805100a601cc001822100e200047c040538bce006427f8d5b09d2020a028c19f017e1ccc1ad842b0032031c0288245020e15848af81230ae6014c0a18090817f032c0638051098e10ac0668713080a158406180fb024615cc05f40cd8a16131a065c1a30852047474180c7818e032c06684fd063503366c380c7819a032c263894317fe1d944ce85730cb202fe3258e6f033e10ac05f85ed01060d6c4f3810720a6038463d88ff018d020e0c7822100e23de47bd808304de37fa066c19f003222cc26340cb819a341c06540cd81f62dbc065c1a31356032c2f68a0c819703ec73b4091819a0242063c06301233a4c0978181012235da060c107025e29a40b140b39bd61612046c1350222054a043c1df174d018611c8548807301942a640258046007e046801f01f2009403086b2803f021c2c28e930aee023400f802d0752196c0ee84611cc1007e0468039011a1acc06080b307561e141d482b305b6196c1af81cf03a207740028b5d097a007c1078011027d02ce04680b305b60e942ba81ce81673a4c1d6865b0c9e19640ee800508c2031c40f8ca5061e16ec1ad408d811a021c2c28e93016600b406584670351032e2bb8e60816702cc309408d81f2009404640b38c2e02cc07c808d811a1aca059c0870b0a3a4c2fc80b313060652059ce9316ea06a201cc0390af2066c05980048133002c0bf408d8132009400580f90be230e40e8857904ee085c1ef81eb07520a4c1af808d147d018604c8061187200e42bc8c610196076c05040c78a960eaa043c1ab010e1a3c359873c816707540ec80ca810f02cc12e8337010d02ce12e8337049d021e2f782e901260b8c15a868f191e02cc0438266804b00c4356802d0f0a039404c8115018e00946308c38818f026408a8119179e286406381d11872083c1ed40e580621ab4505806e81471494608409f81461e0404f40db82e245fc0b440cd81b60daa054c5090009026e3098639069618d403d8e92810b01745f7407780be1612031c0db06d1015e082838680ab176c0418994809f000429c804f0972000403b8701016a0c640a7404f800201dc29c8ed509aa2cec18f8515016a088a024c8c100ca14c2000c0011a0e01dc02a8001098e13546838585092606ec0408ba709aa013c00084cd01ce285c6838585037601dc28f80d3198e14542a4817700920a6a02ac673098e16140dd8f1501a615242478a64809f031c03b804f00aa13ec27e89ab0d89015603b84bb0b6a01540008077098e09e42168da480ab013c2a484b90002341c2c280770a3e13e433980650376131c28e800b094205140b4805503a2064a02ac20102dd013e03b84b90109012626382791c610006005800108621614216840b0052026c4138048805300bc014404989aa077201ac67309aa12e40428c3a8003002c03b80350ce6012402786510af60002027c035009201dc33984d50016081402784370002252409889b0809f01dc1028035009219cc30b85a10b0e10a4784867d035e283451889030992092c74183530e7e0f1c06680e70e6226c43df810b01ca0a040ce80e50a92063c0a483c90652325c17782f11f35012603b867309aa0124214857b1755012634784d500ee2bd421b80f503fa18943118bb2806b01dc249842b093e109401a88b9001619cc024827b04f2) (ReplayFast.packedGroup 6 0xe2061c00f1caa02fa033c081016100fe06184c70196030c05f803f010e019a01fc0c302e6032c05f800b00de021c060803f05360a7413c847280df03b403740cb8186000405f80870013002c021800880cf030461c4019955a005455340098016019c09e8f1300123bb2007c019001d032604081df0ad615642ad819b0a25012607b805f21010076010892c8023094c00e400980220122001c0090005031e06e8002818b0044520403b802200ea061c11300050306008854e817f3b5400140b79d56000a059c01108e902c68528002815f00441fe40a980222302052cec5000502863ac8002813f0f84001409d8022200204dc0110559026600889a4812f00444a54093802230aa048c0110f41023e0088374811b28ec001408b8e02000a044c6830005021e29e80028107425c00140818ce2000a03fc66f000501f6356800280f30044598407780222452039c01114bd01c60088b2e80df00441a4406b80220f12033c01104410196008888080c700444434061802227ca02ac0111671014e0088b4280a30044533404f8022219a026c0111399011e3428002808b004442140418022298a01cc011166900de3408002806b0e440014033804224aa018c02111e9001683180050add00be69c89d2805b1434054402b83c6034c547402981f600045f94027951e00340f184f68043008454880110006002c52f80091b962a3c0218a970ff6259412e85ef043500966e5800280432a3c00580210022297c1018a9713a6217c1e78a4d075e0eac14f8be715290086008800314be080c0a640058336001200fc05f1be100162ac855b000900761a2817a8033156c0cd4011a2ae000a007c0030ce2156428e400d80d6275a003c10d09ed000e0008099000e007400c800d02c6000c0a98e93066e02742c2800f17ce091414f82e1076201fc2488164801b0044006401d8586003400e400f8032054c0078d3f026900760ad801982f2003c491811e801f001c007801f003229440a9801d18f6024c0ef8ba70ad6066c2ac808101b2022200ec00f003e00640a98a510b0a00740b281df0ad615645da855b08c2028200ec00f003e00640a98007066e07ec12280371dee152200cc00f00f200cc001400f82f2059c007802506c600742bd801915c6152400381df0ad6156460881070042098c12980270b2e102c6ea811701b23a0c1b080fe804f085c1c586970bda027c0e94021842e0e2c8948dd30bda0f740e983251a150076001835b01c61d6a00cc003004a06dc0a9816314a2052c0ef85710ad6021c2ac855d033602042308e930bf23abc661861f014a0b1477b400f801e000c01c8584801f1614124800302ea005c0b64003800e184c04b8003004a0264007817502a63414122824913321612007c0990032184c0018007021e0182001c00b000e000c0078019801605fc3098007012e0034031400f87160b32001c019001e000c01480988033184c00380970019000e003861300060182007c613000e000c2a489990032003c2c2805f0016001c3098097172e148c12481e48033184c0038097001a08e4005858502fa05d408d815301d23a4a007c613000e000c2a489990b0a017c04b8239001613dc0e18127049205fa003c019000e06c4010801d0032001c0de8a69001e057a010c019003a001c0d881bd14d200340af401783be005602f8014800f08fc00c801d0042009c04c8e93000e17e4088836d00560ecc1da814b1b4e2df40848ddb0caa18e402085df07ee22c400b87070e56347431a8c9112f21a92015c6a70c6a369a003ce93026a02dc1d985271d5e1aac23080068043006401081530016297c00e811b10be05f2013c0190043003c006401d804a08fc0ad846d01310066005817f0032341400c83950276007411f8ac7079a0b140eb4019803200940ad4019803a003400c802102a50076008801d02b500865be8134803b08fc00885eb0276062a00cc00b0032061400e816b002206b40108019003a05ac52f802b005a068200ec01900160614205801d004a06b40138d04803b002c00c81850586297c09b8923001a06b200cc00b003a009400c815302fa033c0ba8153031a02ca00cc01d00be00642c2402d8816106450d85848057046403b4027848a09246c38584803b00b4017840b0062002c0bf802700be077c2c28d87048a352400681110039009e006802a803b04d4013834d003900c600589d7038a29a40068a50805f00b4005811b02fa217c0068152805b0044005817f0bd600b4017808d028e04d2017c00b019e05fa016c011001605fc2f580a714a100ae0b1816b02da03bc69a4029848a009e682808d06d900860da8a68802b01942c5401380022a3a008c001001e007c016878502fe0ea41a5808b06d1003e005800f000205e2007c01f02fe047c088809b06d10036011800d01321a3c000800f023e05e40b38011025606a2008c1d7038e07e4100841d0a91003e000809906c6022c08f8167047e04b40eb400d8c26003c0068e92801f026400081c0801b01f41b48098800f15640504001833e00340bf80310a76067c01380290002399c0c7868f002a001c0d3835709de27fa000c029033e00c429d8001002200bc0094001801a009c01485e9033e00542c28001008e04bc0c08ca11d3e3a4a000c19f006214ec00a8007034e19cc2c284d5031e))) (q (ReplayFast.packedGroup 5 0x1cc00c84f6805f006c028402d8c2e0012008c0050002005c039805f0036004403c808b0a3e000400d8079001e01cc00a84f718be041c0e688f88023000400b807300be0044000802900e600540508bef00c90046008800d000204a403940118002005c039805f004a0004039801517de004200bc017004a018a00bc0050002006c02a807300fe009c00b402980fa0012013c51f0111006e0008003004a006c548887303c60004001801b002a2a4401289af10e5006e0028049000203dc00d866d006201f4353805b011e03e453f4017935e0056000804d004a214c4eb820710ae15c2001c0030009003608b80a4800b00940028879002a0014006884110e234dc3fd809d004620ca006c00d002a001400588770bde214c05388650cfa379c0df8874802b0014027400d80020014006886d10e6005c438401180da0112006c879000b002c0008011002a00340008011021e00140394015804e275c00a85250ae1009e000815900223a5402140158002274a008c0350002002c01389d30022002c01389d903c60052008c00b004e0044000802913ad004600081590022009c01a807303c6275c01784c7018205cc2f685c901be00dc0308c4f04fa02e400d80e301923e2c0b0802d1e9d00de0e485ed210e124c0ee403580d2009e000802700e6028c0138040805707fc02c40278002009c014c207005615c2013caad000a0d8c1b4803d0c720d2c31a807b155500161038004803f043477c401b8bf6006c3008abe8037002c30089dd0bea027c0018601156634cc4b680f7073d0066000805f00e500261408008801f00240078197013200240078197012200dc03f80c1018a026c2f4801912d6356200cc03b0095003e004808b006a0302004c067016a003c05f8087003200044d580930011006600780bf0a12021c040801b016a05cc26381570bda040400c804700de1a44056883a8037003c05f8183001600a40008081008e025c03a86970396037c00780bf0306002200cc25d018e0f9a007c0010032003c05b86970af6165c2058003017e147c0058087098e1724270801b09262e9c0ee401b804e21c200cc0bf00320004043801f048a002c43a8a931dee276a00cc00f000602fc0008081010e004402384c70d2e172400d8019003e00e401f8173032100fe14d80b301a100e63718283017a034200fc00f0102011c34b8001002202fc043859f1b060dfc13e80bb16d90066007825d01560dfa007c0bf010e003c05f851f00020204058887310da005443c400f810202c400080bf0a3e003c00c8a8e801f007c10380bf0a3e003c2b6401f810202c4000803f00e6030c03c8071003e) (q (ReplayFast.packedGroup 4 0x18245068259155201ac00482e5129232ec455400d80020014045851f0026003c003801500be005c00680251872283c8aa886a802f0004002808b0a3e004c02f8015004a03548aa884080270004003800500fe007c28f8015003a004c00d802300320924682801680372e9c00640018042006c000402180362ac401280150036017c5f78874800f0094003401f8052020a000c001152500760008a90803300044b2401780022932003c001000e005400b802100be2df200bc007002e20cc02f8bef0029005e0008030800f000400380150066009400b8927010a20e200bc0050002009409e885d000e00cc00a801b002e00644638bc7011500660008033002a078c62f40178002004400d801500ae01745a481e303fe00ac007801e800f0094000801d002e001400d8947001e0054019801910ba20e409e80a900b2001c77c401d8002005c01980150222006c0028c110033147c0ef808b17b9005e00280010036005c00e805f004a000400d801d002a0c345b34017800200c402f808b0a3e375408b808c80230004016801700e6006c00a8011005e014c03b81110102009c00c402f802a00a40008025015e01fc041851f00310046014802f00fe003c041851f0052004400b80f9002a009461c8035002a02540224035800201cc08780198002) (ReplayFast.packedGroup 1 0xb0006005400880070002004c002808b0a3e00340048023004a26bc464884b12d22192004c005000e17ac000800f013e08d419c8c390c0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37752 : (runProg 6 (evenMask 217) (s37752,get4 s37752 0) p37752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h99 h100 h104 h107 h110 h112 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4571,Z7775,(R u1 Z4 1)⟩,⟨Z771,(R (R Z5356 u100 100) u112 112),Z771,Z771⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2836 63),Z6785,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z259,Z4827,Z259,Z259⟩,⟨(R u84 Z998 84),(R (R Z5456 u27 27) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6136,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z3116,(R Z6894 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4964 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5582 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u110 110),Z6368,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3441,(R Z7100 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z580,Z5236,Z580,Z580⟩,⟨Z1432,(R (R Z5702 u100 100) u117 117),Z1432,Z1432⟩,⟨(R u121 Z2547 121),(R Z6596 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4022 u112 112),(R (R Z7451 u28 28) u116 116),(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4686,(R (R Z7821 u99 99) u116 116),(R u65 Z25 65)⟩,⟨(R Z807 u112 112),Z5380,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1735,Z5994,Z1735,Z1735⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6816 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z297 u69 69),Z4849,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1024,(R (R (R Z5484 u27 27) u91 91) u117 117),Z1024,Z1024⟩,⟨(R u104 Z1963 104),Z6200,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z3230 63),(R Z6926 u77 77),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z473,(R (R Z4998 u100 100) u117 117),Z473,Z473⟩,⟨Z1202,Z5615,Z1202,Z1202⟩,⟨Z2253,Z6436,Z2253,Z2253⟩,⟨Z3506,(R Z7170 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z597,Z5269,Z597,Z597⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5762,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,⟨Z4246,(R Z7588 u28 28),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4769 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z5412 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z6036,Z1771,Z1771⟩,⟨(R u121 Z2950 121),Z6848,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4885 u112 112) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),(R Z6252 u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z6990 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z491,(R (R Z5038 u112 112) u117 117),Z491,Z491⟩,⟨(R u84 Z1225 84),(R Z5643 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6492,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3635,(R Z7253 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5301,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5784 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2669,Z6717,Z2669,Z2669⟩,⟨(R (R (R Z4343 u27 27) u91 91) u112 112),(R Z7641 u116 116),(R (R (R Z4343 u27 27) u91 91) u112 112),(R (R (R Z4343 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z5435 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6870,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4937 u27 27) u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1123 u94 94),(R Z5544 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6312 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,(R Z7051 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z551,(R (R Z5209 u27 27) u91 91),Z551,Z551⟩,⟨(R Z1282 u91 91),(R (R Z5680 u100 100) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2423 u43 43),(R (R Z6542 u28 28) u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3756,(R (R Z7358 u28 28) u77 77),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5325 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z5840 u112 112),Z1649,Z1649⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6742,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4457,(R Z7737 u28 28),Z4457,Z4457⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4630,(R Z7785 u116 116),(R u1 Z11 1)⟩,⟨Z779,(R Z5361 u100 100),Z779,Z779⟩,⟨(R Z1706 u99 99),Z5962,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2858,(R Z6791 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z270,(R Z4834 u117 117),Z270,Z270⟩,⟨(R u84 Z1004 84),(R (R Z5461 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,Z6160,Z1931,Z1931⟩,⟨(R Z3121 u116 116),(R Z6899 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z446,(R Z4975 u117 117),Z446,Z446⟩,⟨(R u71 Z1167 71),(R Z5590 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2219 107),(R Z6394 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3447,(R Z7116 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z584,(R Z5243 u117 117),Z584,Z584⟩,⟨Z1436,Z5715,Z1436,Z1436⟩,⟨Z2576,Z6614,Z2576,Z2576⟩,⟨Z4038,(R (R Z7472 u99 99) u116 116),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4702,(R Z7838 u116 116),(R u65 Z32 65)⟩,⟨Z811,Z5394,Z811,Z811⟩,⟨Z1746,(R Z6002 u99 99),Z1746,Z1746⟩,⟨(R u104 Z2914 104),(R Z6822 u99 99),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z305 7),Z4860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1038,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1038,Z1038⟩,⟨Z1977,(R Z6208 u99 99),Z1977,Z1977⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z6936 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z479,Z5010,Z479,Z479⟩,⟨(R Z1207 u20 20),(R Z5628 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2257,Z6446,Z2257,Z2257⟩,⟨Z3522,(R Z7195 u99 99),Z3522,Z3522⟩⟩,⟨⟨Z609,(R Z5285 u112 112),Z609,Z609⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5768 u112 112),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2629,Z6690,Z2629,Z2629⟩,⟨Z4271,(R Z7593 u28 28),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4777 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,(R (R (R Z5419 u27 27) u91 91) u100 100),Z882,Z882⟩,⟨(R Z1790 u43 43),Z6048,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2954 121),(R Z6854 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4890 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z5513,Z1082,Z1082⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R Z6268 u77 77) u99 99),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3328,Z7006,Z3328,Z3328⟩⟩,⟨⟨(R Z515 u43 43),(R Z5043 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1232,Z5650,Z1232,Z1232⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6504,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R Z7274 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z689,(R Z5308 u117 117),Z689,Z689⟩,⟨Z1606,(R Z5820 u112 112),Z1606,Z1606⟩,⟨Z2677,Z6723,Z2677,Z2677⟩,⟨(R (R Z4363 u27 27) u91 91),Z7652,(R (R Z4363 u27 27) u91 91),(R (R Z4363 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4801 u27 27) u91 91) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z909,(R (R (R Z5439 u27 27) u91 91) u117 117),Z909,Z909⟩,⟨Z1885,Z6100,Z1885,Z1885⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6880,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4948 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5560,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2140,Z6328,Z2140,Z2140⟩,⟨Z3388,(R (R Z7061 u77 77) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z559,(R (R (R Z5215 u27 27) u91 91) u112 112),Z559,Z559⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5685 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2461,(R Z6554 u28 28),Z2461,Z2461⟩,⟨Z3823,(R Z7413 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z725 7),Z5338,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1653 u94 94),(R (R Z5848 u112 112) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2812 126),Z6751,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4473 u100 100),(R Z7744 u28 28),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4654 u112 112),(R Z7797 u99 99),(R u1 Z15 1)⟩,⟨Z787,Z5370,Z787,Z787⟩,⟨Z1720,Z5972,Z1720,Z1720⟩,⟨(R (R Z2875 u117 117) u127 127),Z6802,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4839 u100 100),Z289,Z289⟩,⟨(R u84 Z1013 84),(R (R Z5467 u27 27) u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6172 u77 77),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3195 126),Z6906,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,Z4983,Z459,Z459⟩,⟨(R u71 Z1174 71),(R Z5596 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2234 107),Z6408,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3472,(R Z7133 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z588,(R Z5248 u100 100),Z588,Z588⟩,⟨(R u84 Z1440 84),(R Z5736 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6628,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4098,(R Z7510 u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4723,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z828 1),(R (R Z5399 u112 112) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1758,Z6014,Z1758,Z1758⟩,⟨(R u57 Z2939 57),Z6835,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4864 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1049,(R (R Z5494 u27 27) u91 91),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z6224,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3305 126),Z6943,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z483,Z5018,Z483,Z483⟩,⟨(R u84 Z1213 84),(R Z5633 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2261,(R Z6456 u28 28),Z2261,Z2261⟩,⟨Z3547,Z7204,Z3547,Z3547⟩⟩,⟨⟨Z621,Z5289,Z621,Z621⟩,⟨Z1555,(R Z5772 u112 112),Z1555,Z1555⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6704 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨(R Z4299 u117 117),(R Z7598 u99 99),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4782,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5424 u27 27) u91 91) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,Z6058,Z1822,Z1822⟩,⟨(R u121 Z2958 121),Z6859,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4896,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5519,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2083,(R Z6284 u77 77),Z2083,Z2083⟩,⟨Z3355,(R Z7018 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u107 Z523 107),Z5048,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 Z1245 57),(R (R Z5659 u100 100) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2344 u77 77) u110 110),Z6518,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3661,(R (R Z7297 u28 28) u77 77),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R Z5316 u27 27) u91 91),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5826,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2688 u20 20),(R Z6729 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4407 u117 117),(R Z7693 u28 28),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4806 u27 27) u91 91) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R (R (R Z5446 u27 27) u91 91) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1895,Z6114,Z1895,Z1895⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6886,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4953 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5564,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6344 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3415,Z7074,Z3415,Z3415⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5220 u27 27) u91 91),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1322,(R (R Z5691 u100 100) u112 112),Z1322,Z1322⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6564 u28 28) u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3868,(R Z7434 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z748 71),(R Z5345 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u94 94),Z5855,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2818 126),(R Z6757 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4498 u100 100) u117 117),(R (R Z7753 u28 28) u99 99),(R (R Z4498 u100 100) u117 117),(R (R Z4498 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4674,(R Z7802 u99 99),(R u65 Z19 65)⟩,⟨Z798,Z5376,Z798,Z798⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨Z2885,Z6810,Z2885,Z2885⟩⟩,⟨⟨Z293,(R Z4844 u100 100),Z293,Z293⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5471 u27 27) u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1956,Z6188,Z1956,Z1956⟩,⟨(R u126 Z3204 126),(R (R Z6922 u28 28) u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z467,Z4988,Z467,Z467⟩,⟨Z1184,Z5606,Z1184,Z1184⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6420,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3500,(R Z7150 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z592,(R Z5255 u100 100),Z592,Z592⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,⟨(R Z2608 u116 116),(R (R Z6646 u99 99) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4115,(R Z7568 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z5405,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),(R Z6024 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2946 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4878,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1070 u69 69),(R (R (R Z5499 u27 27) u91 91) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6236 u77 77),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3319,(R Z6964 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z487,Z5031,Z487,Z487⟩,⟨(R u84 Z1221 84),Z5638,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2271 107),Z6472,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3611,Z7227,Z3611,Z3611⟩⟩,⟨⟨Z653,(R (R Z5294 u112 112) u117 117),Z653,Z653⟩,⟨Z1581,(R Z5779 u117 117),Z1581,Z1581⟩,⟨(R (R Z2664 u99 99) u116 116),Z6713,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨(R (R Z4315 u27 27) u91 91),(R Z7614 u99 99),(R (R Z4315 u27 27) u91 91),(R (R Z4315 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5428 u27 27) u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,Z6068,Z1832,Z1832⟩,⟨(R u121 Z2962 121),(R Z6865 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4925 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R (R Z5528 u100 100) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6300,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7042,Z3373,Z3373⟩⟩,⟨⟨Z546,Z5200,Z546,Z546⟩,⟨(R u121 Z1270 121),(R Z5666 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,(R Z6528 u116 116),Z2401,Z2401⟩,⟨Z3670,(R Z7304 u77 77),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5321 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,(R Z5833 u117 117),Z1639,Z1639⟩,⟨Z2731,Z6737,Z2731,Z2731⟩,⟨(R Z4422 u100 100),(R Z7714 u99 99),(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4810 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6890,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4959 u27 27) u91 91) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),Z5574,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z6356,Z2164,Z2164⟩,⟨Z3425,(R Z7080 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z576,Z5230,Z576,Z576⟩,⟨Z1338,(R Z5696 u100 100),Z1338,Z1338⟩,⟨(R u57 Z2518 57),(R Z6576 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3998,(R Z7445 u28 28),Z3998,Z3998⟩⟩,⟨⟨Z758,Z5350,Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5863 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2827 63),(R (R Z6772 u77 77) u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4539 u117 117),(R (R Z7764 u28 28) u116 116),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4582,(R Z7778 u99 99),(R u1 Z5 1)⟩,⟨Z774,(R Z5358 u100 100),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2839 63),(R Z6786 u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z267,Z4828,Z267,Z267⟩,⟨(R u84 Z999 84),(R (R (R Z5457 u27 27) u91 91) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6138,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z3118 u116 116),Z6895,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4967 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5584,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,(R Z6374 u99 99),Z2186,Z2186⟩,⟨Z3443,(R Z7105 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z581,Z5237,Z581,Z581⟩,⟨Z1433,(R (R Z5703 u100 100) u117 117),Z1433,Z1433⟩,⟨(R u121 Z2548 121),Z6600,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4026,Z7457,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4687,(R Z7827 u99 99),(R u65 Z26 65)⟩,⟨(R Z808 u112 112),(R Z5390 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1736,Z5996,Z1736,Z1736⟩,⟨(R u104 Z2907 104),Z6817,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4852 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1025,(R (R Z5485 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u104 Z1966 104),Z6202,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z3231 63),(R Z6929 u77 77),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z476,(R Z4999 u100 100),Z476,Z476⟩,⟨(R Z1203 u20 20),(R Z5625 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2254,Z6440,Z2254,Z2254⟩,⟨Z3517,(R Z7172 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z598,(R Z5270 u112 112),Z598,Z598⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5764 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2619,(R Z6666 u116 116),Z2619,Z2619⟩,⟨Z4247,(R Z7589 u28 28),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z5413 u117 117),Z859,Z859⟩,⟨(R Z1787 u43 43),(R Z6040 u77 77),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2951 121),(R Z6849 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4886 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R (R Z5506 u27 27) u91 91),Z1076,Z1076⟩,⟨(R u104 Z2059 104),(R (R Z6256 u28 28) u77 77),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3324,(R (R Z6994 u28 28) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z492,(R Z5039 u112 112),Z492,Z492⟩,⟨(R u84 Z1226 84),Z5644,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,(R Z6494 u28 28),Z2295,Z2295⟩,⟨Z3641,(R (R Z7255 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5303 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),Z5786,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2671,Z6718,Z2671,Z2671⟩,⟨(R (R (R Z4354 u27 27) u91 91) u117 117),(R Z7648 u28 28),(R (R (R Z4354 u27 27) u91 91) u117 117),(R (R (R Z4354 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R (R (R Z5436 u27 27) u91 91) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1874,Z6092,Z1874,Z1874⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4940 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),Z5545,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z6316,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R (R Z7058 u28 28) u77 77),Z3384,Z3384⟩⟩,⟨⟨Z553,(R (R (R Z5210 u27 27) u91 91) u100 100),Z553,Z553⟩,⟨Z1288,(R Z5682 u100 100),Z1288,Z1288⟩,⟨(R u107 Z2438 107),(R (R Z6544 u28 28) u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3795,(R Z7401 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z720 7),Z5327,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R Z5841 u112 112),Z1650,Z1650⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6744,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4459,(R (R Z7739 u28 28) u116 116),Z4459,Z4459⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4631,(R Z7792 u116 116),(R u1 Z12 1)⟩,⟨Z780,Z5363,Z780,Z780⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R (R Z2872 u117 117) u127 127),Z6794,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z271,Z4835,Z271,Z271⟩,⟨(R u84 Z1007 84),(R (R Z5462 u27 27) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6162 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z3123 u116 116),Z6900,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z452,Z4977,Z452,Z452⟩,⟨(R u71 Z1169 71),(R (R Z5591 u100 100) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2221 107),(R Z6396 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3449,(R Z7121 u99 99),Z3449,Z3449⟩⟩,⟨⟨Z585,Z5244,Z585,Z585⟩,⟨(R u84 Z1437 84),Z5729,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6620,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4042,(R Z7488 u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4703,(R Z7849 u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5395,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z6004 u99 99),Z1755,Z1755⟩,⟨(R u104 Z2920 104),(R Z6827 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4861 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6212,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z6937,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z480,Z5015,Z480,Z480⟩,⟨(R Z1208 u20 20),Z5629,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2258,Z6448,Z2258,Z2258⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩,⟨⟨Z615,Z5286,Z615,Z615⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z5769 u112 112),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨Z2632,(R Z6694 u116 116),Z2632,Z2632⟩,⟨Z4283,(R Z7594 u28 28),Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R (R Z5420 u27 27) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1791 u43 43),Z6052,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2955 121),Z6855,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4891,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1088,(R Z5514 u112 112),Z1088,Z1088⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6270 u77 77),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3351,(R Z7007 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z516 u27 27) u43 43),Z5044,(R (R Z516 u27 27) u43 43),(R (R Z516 u27 27) u43 43)⟩,⟨Z1235,(R Z5653 u100 100),Z1235,Z1235⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6506 u99 99),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3647,(R (R Z7276 u99 99) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z5310,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1614,(R Z5821 u112 112),Z1614,Z1614⟩,⟨Z2678,(R Z6724 u99 99),Z2678,Z2678⟩,⟨(R Z4374 u100 100),(R Z7658 u116 116),(R Z4374 u100 100),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4802 u27 27) u91 91),Z163,Z163⟩,⟨Z910,(R (R Z5441 u27 27) u91 91),Z910,Z910⟩,⟨Z1888,Z6104,Z1888,Z1888⟩,⟨(R u57 Z3020 57),(R Z6883 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4949,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1129,Z5561,Z1129,Z1129⟩,⟨Z2145,Z6334,Z2145,Z2145⟩,⟨Z3390,Z7071,Z3390,Z3390⟩⟩,⟨⟨Z561,(R (R Z5217 u27 27) u91 91),Z561,Z561⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5687 u100 100) u112 112),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6558 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3824,(R Z7416 u99 99),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z736 71),(R Z5340 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u94 94),(R Z5850 u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2813 126),Z6753,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4474 u100 100),(R (R Z7746 u28 28) u116 116),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4655 u112 112),(R Z7799 u99 99),(R u1 Z16 1)⟩,⟨Z790,Z5371,Z790,Z790⟩,⟨Z1723,Z5976,Z1723,Z1723⟩,⟨(R Z2876 u127 127),(R Z6804 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z290,(R Z4841 u100 100),Z290,Z290⟩,⟨(R u84 Z1017 84),(R (R Z5468 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1951 104),Z6176,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3197 126),(R Z6910 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z461,Z4985,Z461,Z461⟩,⟨(R u71 Z1175 71),Z5600,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6410 u28 28),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3488,(R (R Z7135 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z589,(R Z5250 u100 100),Z589,Z589⟩,⟨(R Z1443 u91 91),Z5738,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2596,(R Z6632 u99 99),Z2596,Z2596⟩,⟨Z4102,(R Z7520 u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4736 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z830 1),(R Z5400 u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1759 u100 100),Z6016,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2940 57),(R Z6837 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4865,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1051,Z1051⟩,⟨(R u7 Z1996 7),(R Z6226 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z6944 u116 116),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z484,Z5019,Z484,Z484⟩,⟨(R u84 Z1215 84),(R (R Z5634 u112 112) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2262,Z6460,Z2262,Z2262⟩,⟨Z3548,(R Z7217 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z623,Z5290,Z623,Z623⟩,⟨(R u63 Z1557 63),(R Z5775 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2661 u116 116),Z6708,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4306,(R Z7603 u116 116),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4784 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R (R Z5425 u27 27) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1826,Z6060,Z1826,Z1826⟩,⟨(R u121 Z2959 121),(R Z6861 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4898 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5522 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R (R Z6288 u77 77) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R (R Z7020 u99 99) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z526 107),(R Z5052 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1253 57),(R Z5661 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6520,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3663,(R Z7298 u77 77),Z3663,Z3663⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5317 u27 27) u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5828 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2689 u20 20),(R Z6732 u77 77),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4411,(R (R Z7695 u28 28) u116 116),Z4411,Z4411⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4807 u27 27) u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R (R (R Z5447 u27 27) u91 91) u100 100) u112 112),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1897,Z6116,Z1897,Z1897⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6887,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5566 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6348,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3420,(R Z7075 u99 99),Z3420,Z3420⟩⟩,⟨⟨Z573,Z5222,Z573,Z573⟩,⟨Z1328,(R Z5693 u100 100),Z1328,Z1328⟩,⟨Z2507,(R Z6566 u28 28),Z2507,Z2507⟩,⟨Z3895,(R Z7437 u99 99),Z3895,Z3895⟩⟩,⟨⟨(R u71 Z749 71),Z5347,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R Z5857 u117 117),Z1659,Z1659⟩,⟨(R Z2821 u117 117),Z6760,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4502 u100 100),(R Z7755 u28 28),(R Z4502 u100 100),(R Z4502 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4675,(R Z7806 u116 116),(R u65 Z21 65)⟩,⟨Z801,Z5377,Z801,Z801⟩,⟨Z1731,Z5988,Z1731,Z1731⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6811 u99 99),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4845 u100 100) u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5481 u27 27) u91 91) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1957,Z6192,Z1957,Z1957⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6923 u77 77),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z469,Z4989,Z469,Z469⟩,⟨Z1196,Z5609,Z1196,Z1196⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6422 u99 99),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3501,(R Z7152 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z593,(R Z5256 u100 100),Z593,Z593⟩,⟨Z1464,(R Z5748 u117 117),Z1464,Z1464⟩,⟨(R Z2610 u116 116),(R (R Z6648 u99 99) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4197,Z7569,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5408 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z6028,Z1763,Z1763⟩,⟨(R u57 Z2947 57),(R Z6844 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4879 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5500 u27 27) u91 91),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6240 u77 77),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3320,(R Z6972 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z488,(R Z5032 u117 117),Z488,Z488⟩,⟨Z1222,(R Z5639 u117 117),Z1222,Z1222⟩,⟨(R u107 Z2272 107),Z6480,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3613,Z7229,Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z5295 u112 112),Z654,Z654⟩,⟨Z1582,Z5780,Z1582,Z1582⟩,⟨(R Z2665 u99 99),Z6714,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R (R Z4319 u27 27) u91 91),(R (R Z7616 u99 99) u116 116),(R (R Z4319 u27 27) u91 91),(R (R Z4319 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4792 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5429 u27 27) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6072,Z1833,Z1833⟩,⟨(R u121 Z2963 121),(R Z6866 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4932,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1112,(R Z5530 u100 100),Z1112,Z1112⟩,⟨(R u121 Z2119 121),Z6304,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R Z7043 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z547,(R Z5201 u112 112),Z547,Z547⟩,⟨(R u121 Z1271 121),(R (R Z5668 u100 100) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2404 63),Z6532,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3725,(R (R Z7305 u77 77) u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5322 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5835,Z1640,Z1640⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩,⟨Z4431,(R (R Z7716 u99 99) u116 116),Z4431,Z4431⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4811 u27 27) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R Z5451 u27 27) u91 91) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1908,Z6128,Z1908,Z1908⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6891 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4960 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5575,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6358,Z2171,Z2171⟩,⟨Z3427,Z7083,Z3427,Z3427⟩⟩,⟨⟨Z577,(R Z5231 u117 117),Z577,Z577⟩,⟨(R Z1339 u94 94),(R (R Z5698 u100 100) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2535 121),Z6580,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4002 u100 100),(R (R Z7446 u28 28) u99 99),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨Z762,(R Z5352 u100 100),Z762,Z762⟩,⟨(R u1 Z1677 1),(R Z5864 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2830 63),Z6780,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4543,(R (R Z7768 u28 28) u116 116),Z4543,Z4543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4583,(R (R Z7780 u99 99) u116 116),(R u1 Z6 1)⟩,⟨Z776,(R (R Z5359 u100 100) u117 117),Z776,Z776⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2848,Z6787,Z2848,Z2848⟩⟩,⟨⟨Z268,Z4830,Z268,Z268⟩,⟨(R u84 Z1001 84),(R (R Z5458 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6154,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z3119 u116 116),Z6897,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z436 u77 77),Z4968,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u71 Z1163 71),(R Z5587 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u110 110),Z6380,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3445,Z7107,Z3445,Z3445⟩⟩,⟨⟨Z582,Z5239,Z582,Z582⟩,⟨(R u84 Z1434 84),(R Z5705 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2556 u117 117),(R Z6602 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4030,(R Z7461 u99 99),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4695 u117 117),(R (R Z7828 u99 99) u116 116),(R u65 Z27 65)⟩,⟨(R Z809 u112 112),Z5391,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨(R u104 Z2912 104),Z6818,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z302 7),Z4853,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1027,(R (R Z5486 u27 27) u91 91),Z1027,Z1027⟩,⟨Z1969,Z6204,Z1969,Z1969⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6931 u77 77),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z477,(R Z5000 u100 100),Z477,Z477⟩,⟨(R Z1205 u20 20),Z5626,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,(R Z6442 u116 116),Z2255,Z2255⟩,⟨Z3519,Z7191,Z3519,Z3519⟩⟩,⟨⟨Z605,(R Z5273 u117 117),Z605,Z605⟩,⟨Z1484,Z5765,Z1484,Z1484⟩,⟨Z2620,(R Z6668 u116 116),Z2620,Z2620⟩,⟨Z4263,(R (R Z7590 u28 28) u99 99),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4772 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z5415,Z864,Z864⟩,⟨Z1788,Z6044,Z1788,Z1788⟩,⟨(R u121 Z2952 121),Z6852,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4887 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R Z5509 u100 100),Z1077,Z1077⟩,⟨(R u104 Z2072 104),(R Z6260 u77 77),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3325,(R Z6997 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z493,(R Z5040 u112 112),Z493,Z493⟩,⟨(R u84 Z1227 84),(R Z5647 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,(R Z6496 u28 28),Z2310,Z2310⟩,⟨Z3642,(R Z7265 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5304,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5817 u112 112),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2672,Z6719,Z2672,Z2672⟩,⟨(R (R Z4357 u27 27) u91 91),(R (R Z7650 u28 28) u116 116),(R (R Z4357 u27 27) u91 91),(R (R Z4357 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4799 u27 27) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R (R Z5437 u27 27) u91 91),Z907,Z907⟩,⟨Z1876,(R Z6094 u116 116),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6878,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4946,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),(R Z5547 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z6320,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7059 u77 77),Z3385,Z3385⟩⟩,⟨⟨Z555,(R (R Z5212 u27 27) u91 91),Z555,Z555⟩,⟨Z1296,(R (R Z5683 u100 100) u117 117),Z1296,Z1296⟩,⟨(R u107 Z2440 107),(R Z6546 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3799,(R Z7404 u99 99),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z722 7),Z5334,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,(R Z5845 u112 112),Z1651,Z1651⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6746 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4462,(R Z7740 u28 28),Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4643,(R Z7794 u116 116),(R u1 Z13 1)⟩,⟨Z783,(R Z5366 u112 112),Z783,Z783⟩,⟨Z1713,(R Z5968 u77 77),Z1713,Z1713⟩,⟨(R (R Z2873 u117 117) u127 127),Z6795,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z287,Z4836,Z287,Z287⟩,⟨(R u84 Z1008 84),(R (R Z5465 u27 27) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6164 u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6903,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z453,(R Z4979 u100 100),Z453,Z453⟩,⟨(R u71 Z1171 71),(R Z5593 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2222 107),Z6400,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3469,(R Z7126 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z586,Z5245,Z586,Z586⟩,⟨(R u84 Z1438 84),(R Z5733 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6622 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4063 u27 27) u91 91),(R Z7491 u28 28),(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4715 u117 117),(R Z7851 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),(R Z5397 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z6006,Z1756,Z1756⟩,⟨(R u104 Z2924 104),Z6831,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z312 7),Z4862,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,(R (R (R Z5491 u27 27) u91 91) u112 112),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6218,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3301 126),Z6938,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z481,Z5016,Z481,Z481⟩,⟨(R u84 Z1209 84),Z5630,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2259,Z6450,Z2259,Z2259⟩,⟨Z3545,(R Z7200 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z618,Z5287,Z618,Z618⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5770 u112 112) u117 117),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2652,Z6698,Z2652,Z2652⟩,⟨(R Z4286 u112 112),(R (R Z7595 u28 28) u116 116),(R Z4286 u112 112),(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4780 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R (R Z5421 u27 27) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,Z6054,Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R Z6856 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4892,Z334,Z334⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5517 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6272 u77 77),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3352,(R Z7009 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5045,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u57 Z1242 57),(R (R Z5656 u100 100) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6508 u99 99),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R Z7288 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z5314 u27 27) u91 91),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5824 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2680,Z6725,Z2680,Z2680⟩,⟨Z4390,Z7659,Z4390,Z4390⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4803 u27 27) u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,(R (R (R Z5443 u27 27) u91 91) u100 100),Z915,Z915⟩,⟨Z1893,(R Z6108 u77 77),Z1893,Z1893⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6884,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4950,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1132 7),(R Z5562 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6340,Z2151,Z2151⟩,⟨Z3412,(R Z7072 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z564,(R (R (R Z5218 u27 27) u91 91) u117 117),Z564,Z564⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6560 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3854,(R Z7421 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z739 71),Z5342,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u94 94),(R Z5853 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2815 126),(R Z6754 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4494 u100 100),(R (R Z7750 u28 28) u99 99),(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4666 u112 112),(R Z7800 u99 99),(R u1 Z17 1)⟩,⟨Z795,Z5374,Z795,Z795⟩,⟨Z1724,Z5980,Z1724,Z1724⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6808 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R (R Z4842 u100 100) u112 112),Z291,Z291⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5469 u27 27) u91 91) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1953 104),Z6180,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3200 126),(R Z6915 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z462,Z4986,Z462,Z462⟩,⟨Z1177,(R Z5604 u117 117),Z1177,Z1177⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6412 u28 28),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3489,(R Z7145 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z590,(R (R Z5251 u100 100) u112 112),Z590,Z590⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2605,(R Z6638 u99 99),Z2605,Z2605⟩,⟨Z4103,(R Z7522 u28 28),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z5401 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),Z6020,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2941 57),(R Z6839 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4866,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R (R Z5496 u27 27) u91 91),Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z6957 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z485,(R Z5029 u112 112),Z485,Z485⟩,⟨Z1217,(R Z5635 u112 112),Z1217,Z1217⟩,⟨(R Z2264 u43 43),Z6464,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3550,(R Z7220 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z625,(R Z5292 u112 112),Z625,Z625⟩,⟨(R u63 Z1562 63),Z5776,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6710 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z4307,(R Z7605 u99 99),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4787 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R (R Z5426 u27 27) u91 91),Z897,Z897⟩,⟨Z1827,(R Z6062 u28 28),Z1827,Z1827⟩,⟨(R u121 Z2960 121),Z6862,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4899 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R (R Z5525 u100 100) u112 112),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6292 u77 77),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3359,(R Z7021 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z532 107),Z5054,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 Z1254 57),(R Z5664 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6524,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3666,(R Z7299 u77 77),Z3666,Z3666⟩⟩,⟨⟨Z705,(R (R Z5319 u27 27) u91 91),Z705,Z705⟩,⟨Z1637,Z5829,Z1637,Z1637⟩,⟨(R Z2691 u20 20),Z6733,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4413,(R Z7703 u116 116),Z4413,Z4413⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4808 u27 27) u91 91),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5448 u27 27) u91 91) u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1898,Z6120,Z1898,Z1898⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4956 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R Z5570 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6352,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3422,Z7078,Z3422,Z3422⟩⟩,⟨⟨Z574,(R Z5223 u100 100),Z574,Z574⟩,⟨(R Z1336 u94 94),(R (R Z5694 u100 100) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3955,(R Z7442 u116 116),Z3955,Z3955⟩⟩,⟨⟨(R u71 Z751 71),(R Z5348 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R Z5858 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,(R Z6762 u116 116),Z2825,Z2825⟩,⟨(R Z4506 u100 100),(R (R Z7757 u28 28) u116 116),(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4679 u117 117),(R Z7813 u116 116),(R u65 Z22 65)⟩,⟨Z805,(R Z5378 u117 117),Z805,Z805⟩,⟨Z1732,(R Z5990 u28 28),Z1732,Z1732⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6812,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4846 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5482 u27 27) u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1960,(R Z6194 u28 28),Z1960,Z1960⟩,⟨(R u63 Z3228 63),(R Z6924 u77 77),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z470,(R Z4994 u100 100),Z470,Z470⟩,⟨Z1197,(R Z5613 u117 117),Z1197,Z1197⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6424 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3503,(R (R Z7156 u99 99) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z594,(R Z5261 u112 112),Z594,Z594⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5750,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2611,(R Z6650 u99 99),Z2611,Z2611⟩,⟨Z4221,(R Z7578 u28 28),Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4748,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z5409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z6030,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z6846 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z322 71),Z4881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5501 u27 27) u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6244 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z6980 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z489,Z5033,Z489,Z489⟩,⟨Z1223,Z5640,Z1223,Z1223⟩,⟨(R u107 Z2278 107),Z6484,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3632,(R Z7248 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z657,(R Z5296 u112 112),Z657,Z657⟩,⟨(R Z1600 u91 91),Z5781,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2667,(R Z6715 u77 77),Z2667,Z2667⟩,⟨(R (R (R Z4321 u27 27) u91 91) u100 100),(R Z7628 u116 116),(R (R (R Z4321 u27 27) u91 91) u100 100),(R (R (R Z4321 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R (R (R Z5431 u27 27) u91 91) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R Z6074 u99 99),Z1834,Z1834⟩,⟨(R u121 Z2964 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4934,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z5538 u117 117),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6308,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3376,(R Z7046 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z548,Z5206,Z548,Z548⟩,⟨(R u121 Z1279 121),(R Z5669 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2409 63),(R Z6536 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3729,(R (R Z7322 u28 28) u77 77),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,(R Z5838 u112 112),Z1641,Z1641⟩,⟨Z2738,Z6740,Z2738,Z2738⟩,⟨Z4450,(R Z7733 u28 28),Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z969 u91 91),(R (R (R Z5452 u27 27) u91 91) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1919 u69 69),(R Z6130 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6892,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4961 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R Z5577 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6360,Z2177,Z2177⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩,⟨⟨Z578,Z5233,Z578,Z578⟩,⟨(R Z1340 u94 94),(R Z5699 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2541 121),Z6592,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4010,(R Z7447 u28 28),Z4010,Z4010⟩⟩,⟨⟨Z769,(R Z5353 u100 100),Z769,Z769⟩,⟨(R u1 Z1678 1),Z5866,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2831,Z6782,Z2831,Z2831⟩,⟨Z4547,(R Z7769 u99 99),Z4547,Z4547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4623 u112 112),(R Z7781 u99 99),(R u1 Z7 1)⟩,⟨Z777,(R Z5360 u100 100),Z777,Z777⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2857,Z6789,Z2857,Z2857⟩⟩,⟨⟨Z269,Z4832,Z269,Z269⟩,⟨(R u84 Z1002 84),(R (R Z5459 u27 27) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6156,Z1924,Z1924⟩,⟨Z3120,Z6898,Z3120,Z3120⟩⟩,⟨⟨Z440,Z4971,Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5588 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u110 110),Z6392,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3446,Z7109,Z3446,Z3446⟩⟩,⟨⟨Z583,Z5241,Z583,Z583⟩,⟨(R u84 Z1435 84),Z5712,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,(R Z6604 u99 99),Z2560,Z2560⟩,⟨Z4031,(R Z7466 u116 116),Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4699,(R (R Z7832 u99 99) u116 116),(R u65 Z31 65)⟩,⟨(R Z810 u112 112),(R Z5393 u117 117),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1744,Z6000,Z1744,Z1744⟩,⟨Z2913,Z6820,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z304 7),Z4857,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1032,Z1032⟩,⟨(R Z1975 u110 110),(R Z6206 u99 99),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6935,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z478,Z5006,Z478,Z478⟩,⟨Z1206,Z5627,Z1206,Z1206⟩,⟨Z2256,(R Z6444 u116 116),Z2256,Z2256⟩,⟨Z3521,(R Z7192 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z606,Z5275,Z606,Z606⟩,⟨(R Z1495 u94 94),Z5766,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2623,Z6672,Z2623,Z2623⟩,⟨(R Z4266 u100 100),(R Z7591 u28 28),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R (R Z5418 u27 27) u91 91),Z869,Z869⟩,⟨(R Z1789 u43 43),Z6046,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2953 121),Z6853,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4889,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,Z5510,Z1079,Z1079⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z6264 u77 77),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z3326,(R (R Z6999 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z514 u27 27),Z5042,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1228,(R Z5648 u117 117),Z1228,Z1228⟩,⟨Z2313,Z6500,Z2313,Z2313⟩,⟨Z3644,(R Z7270 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5307 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5819 u112 112) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2674,Z6720,Z2674,Z2674⟩,⟨(R (R Z4361 u27 27) u91 91),(R Z7651 u28 28),(R (R Z4361 u27 27) u91 91),(R (R Z4361 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4800 u27 27) u91 91),Z141,Z141⟩,⟨Z908,(R (R Z5438 u27 27) u91 91),Z908,Z908⟩,⟨Z1879,(R Z6096 u116 116),Z1879,Z1879⟩,⟨Z3018,(R Z6879 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4947,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1127 u94 94),Z5549,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z6324 u99 99),Z2136,Z2136⟩,⟨Z3386,(R Z7060 u77 77),Z3386,Z3386⟩⟩,⟨⟨Z557,(R (R Z5214 u27 27) u91 91),Z557,Z557⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5684 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6548 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3800,(R Z7409 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z723 7),(R Z5336 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R (R Z5847 u112 112) u117 117),Z1652,Z1652⟩,⟨(R u126 Z2809 126),Z6749,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4463,(R (R Z7741 u28 28) u99 99),Z4463,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4650 u112 112),(R Z7796 u116 116),(R u1 Z14 1)⟩,⟨Z785,(R Z5369 u117 117),Z785,Z785⟩,⟨Z1718,Z5970,Z1718,Z1718⟩,⟨(R Z2874 u117 117),Z6798,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z288,(R Z4838 u100 100),Z288,Z288⟩,⟨(R u84 Z1010 84),(R (R (R Z5466 u27 27) u91 91) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6168,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6905,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z456,Z4981,Z456,Z456⟩,⟨(R u71 Z1172 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2225 107),Z6404,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3471,(R Z7128 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z587,(R Z5247 u100 100),Z587,Z587⟩,⟨Z1439,(R Z5735 u112 112),Z1439,Z1439⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6624 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4071,(R Z7502 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z35,Z4722,Z35,Z35⟩,⟨(R u1 Z823 1),(R Z5398 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z6008,Z1757,Z1757⟩,⟨(R Z2926 u116 116),(R Z6832 u99 99),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1047,(R (R (R Z5492 u27 27) u91 91) u112 112),Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z6220,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R Z6939 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z482,(R Z5017 u117 117),Z482,Z482⟩,⟨Z1212,(R Z5632 u112 112),Z1212,Z1212⟩,⟨Z2260,Z6452,Z2260,Z2260⟩,⟨Z3546,Z7203,Z3546,Z3546⟩⟩,⟨⟨Z620,(R Z5288 u117 117),Z620,Z620⟩,⟨Z1553,(R Z5771 u112 112),Z1553,Z1553⟩,⟨Z2657,Z6700,Z2657,Z2657⟩,⟨Z4291,(R Z7596 u28 28),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4781,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R (R Z5423 u27 27) u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,Z6056,Z1821,Z1821⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4895,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5518,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z6280 u77 77),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z3353,(R Z7016 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5047 u117 117),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u57 Z1244 57),(R Z5658 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6512,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3651,(R Z7292 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z5315 u27 27) u91 91) u100 100),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5825,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2683,Z6727,Z2683,Z2683⟩,⟨Z4391,(R Z7665 u116 116),Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4805 u27 27) u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z5444 u27 27) u91 91) u100 100),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1894,Z6112,Z1894,Z1894⟩,⟨(R u121 Z3046 121),(R Z6885 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R (R Z4952 u27 27) u91 91),Z387,Z387⟩,⟨(R u7 Z1135 7),Z5563,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6342 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3413,Z7073,Z3413,Z3413⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z5219 u27 27) u91 91),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1317,(R (R Z5690 u100 100) u112 112),Z1317,Z1317⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3866,Z7425,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z740 71),Z5344,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u94 94),Z5854,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2816 126),Z6756,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4495 u100 100),(R (R (R Z7752 u28 28) u99 99) u116 116),(R Z4495 u100 100),(R Z4495 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4667 u112 112),(R (R Z7801 u99 99) u116 116),(R u1 Z18 1)⟩,⟨Z796,(R Z5375 u112 112),Z796,Z796⟩,⟨Z1726,Z5984,Z1726,Z1726⟩,⟨Z2878,Z6809,Z2878,Z2878⟩⟩,⟨⟨Z292,(R Z4843 u100 100),Z292,Z292⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5470 u27 27) u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1954 104),Z6184,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3201 126),(R Z6920 u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z464,(R Z4987 u117 117),Z464,Z464⟩,⟨Z1182,Z5605,Z1182,Z1182⟩,⟨(R u107 Z2238 107),Z6416,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3498,Z7149,Z3498,Z3498⟩⟩,⟨⟨Z591,(R Z5253 u100 100),Z591,Z591⟩,⟨Z1459,(R Z5743 u117 117),Z1459,Z1459⟩,⟨(R Z2607 u116 116),(R Z6644 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4114,(R (R Z7529 u28 28) u116 116),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z5404 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),(R Z6022 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2945 57),(R Z6840 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4876 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R (R Z5497 u27 27) u91 91),Z1060,Z1060⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6232,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z486,Z5030,Z486,Z486⟩,⟨(R u84 Z1219 84),(R Z5636 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2266 u43 43),(R Z6468 u99 99),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3609,(R Z7225 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z652,(R Z5293 u112 112),Z652,Z652⟩,⟨(R Z1574 u27 27),Z5777,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6712 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨(R (R Z4313 u27 27) u91 91),(R Z7610 u116 116),(R (R Z4313 u27 27) u91 91),(R (R Z4313 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z88,Z4789,Z88,Z88⟩,⟨Z899,(R (R (R Z5427 u27 27) u91 91) u117 117),Z899,Z899⟩,⟨Z1828,(R Z6064 u28 28),Z1828,Z1828⟩,⟨(R u121 Z2961 121),(R Z6863 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4901,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,(R Z5527 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6296,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7040,Z3372,Z3372⟩⟩,⟨⟨(R Z540 u91 91),Z5198,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1268 121),(R (R Z5665 u100 100) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2347 u77 77),(R Z6526 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3668,(R (R Z7300 u77 77) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5832 u117 117),Z1638,Z1638⟩,⟨(R Z2692 u20 20),Z6735,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4415,(R Z7710 u116 116),Z4415,Z4415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4809 u27 27) u91 91) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z943 u27 27),(R (R (R Z5449 u27 27) u91 91) u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1899,Z6124,Z1899,Z1899⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6889,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4958 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1143 7),(R Z5573 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6354,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3424,Z7079,Z3424,Z3424⟩⟩,⟨⟨Z575,Z5227,Z575,Z575⟩,⟨(R Z1337 u94 94),(R Z5695 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3974,(R Z7444 u28 28),Z3974,Z3974⟩⟩,⟨⟨(R Z754 u77 77),Z5349,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,(R Z6764 u77 77),Z2826,Z2826⟩,⟨Z4531,(R Z7763 u28 28),Z4531,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4683,(R Z7817 u116 116),(R u65 Z23 65)⟩,⟨(R Z806 u112 112),Z5379,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1734,(R Z5992 u28 28),Z1734,Z1734⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6814,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4847 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1023,(R (R Z5483 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u104 Z1962 104),(R Z6196 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z3229 63),(R (R Z6925 u77 77) u99 99),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z472,(R (R Z4995 u100 100) u112 112),Z472,Z472⟩,⟨Z1198,Z5614,Z1198,Z1198⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨Z3505,(R Z7161 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z595,Z5266,Z595,Z595⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5761 u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2612 u116 116),(R Z6652 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4239 u117 117),Z7587,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5410,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z6032,Z1768,Z1768⟩,⟨(R u121 Z2949 121),(R Z6847 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4883 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5503 u27 27) u91 91) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),(R Z6248 u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R Z6985 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z490,(R Z5036 u112 112),Z490,Z490⟩,⟨Z1224,Z5641,Z1224,Z1224⟩,⟨Z2284,(R Z6488 u116 116),Z2284,Z2284⟩,⟨Z3633,(R (R Z7250 u28 28) u99 99),Z3633,Z3633⟩⟩,⟨⟨Z663,(R Z5299 u117 117),Z663,Z663⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5783 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2668,Z6716,Z2668,Z2668⟩,⟨(R (R (R Z4322 u27 27) u91 91) u100 100),(R Z7633 u28 28),(R (R (R Z4322 u27 27) u91 91) u100 100),(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5433 u27 27) u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1838,(R Z6076 u99 99),Z1838,Z1838⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6868 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4935,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,Z5540,Z1118,Z1118⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6310 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3378,Z7049,Z3378,Z3378⟩⟩,⟨⟨Z550,(R (R Z5208 u27 27) u91 91),Z550,Z550⟩,⟨(R u121 Z1280 121),(R Z5670 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2415 63),(R Z6538 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3752,(R (R (R Z7355 u28 28) u77 77) u99 99),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5324 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R (R Z5839 u112 112) u117 117),Z1642,Z1642⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6741 u99 99),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4455 u117 117),(R (R Z7734 u28 28) u99 99),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R Z4826 u100 100),Z247,Z247⟩,⟨(R u84 Z997 84),(R (R Z5454 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6132 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z3107,Z6893,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5578,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u110 110),(R Z6364 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z579,(R Z5235 u100 100),Z579,Z579⟩,⟨(R u84 Z1431 84),(R Z5700 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2542 121),(R Z6594 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4018,(R Z7449 u28 28),Z4018,Z4018⟩⟩,⟨⟨Z770,(R Z5355 u100 100),Z770,Z770⟩,⟨(R u65 Z1692 65),(R Z5869 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2833 63),(R Z6783 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4562 u112 112),(R Z7774 u116 116),(R Z4562 u112 112),(R Z4562 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37752 ok37752)
