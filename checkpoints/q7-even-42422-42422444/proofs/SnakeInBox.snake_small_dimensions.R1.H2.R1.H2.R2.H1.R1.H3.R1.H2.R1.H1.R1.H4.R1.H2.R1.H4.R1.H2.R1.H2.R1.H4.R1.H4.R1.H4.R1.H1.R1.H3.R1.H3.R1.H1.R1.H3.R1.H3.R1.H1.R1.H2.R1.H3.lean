import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s29925 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119856096591962) (lf 286725) (lf 286725)) (node (lf 31338833158153) (lf 8634058110177997701172) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839151123) (lf 1008926171754922074) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 8191102041038283653128) (lf 2007221) (lf 2007221))) (node (node (lf 112711552868493) (lf 9150503880653881835548) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387139475112755220) (lf 1008906380545622070) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9224371956933029609626) (lf 1103509461182251016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 7010510422517748121612) (lf 3244301) (lf 3244301))) (node (node (lf 1237129) (lf 117653516058664) (lf 1237129) (lf 1237129)) (node (lf 9224227824150620029082) (lf 1080976068271767616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099005867797004452) (lf 1103483074513403936) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440973) (lf 8560117995003019984918) (lf 3440973) (lf 3440973))) (node (node (lf 6510092321) (lf 981879282807078956) (lf 6510092321) (lf 6510092321)) (node (lf 179227241136194) (lf 8855473093253559795784) (lf 179227241136194) (lf 179227241136194)) (node (lf 1117024664621449416) (lf 1130534361910591562) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 85771235622940) (lf 7231952430489609371686) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 1597579) (lf 136348771008632) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1080962875072053300) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916741) (lf 1026943868799320160) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 8560117987306438590472) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 8855446047466539712540) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 1008908577555349562) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701915) (lf 1103489670241091596) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 6493929535256949604372) (lf 3227943) (lf 3227943))) (node (node (lf 10404369013426366930962) (lf 109959619084328) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819316918) (lf 117656200593472) (lf 12819316918) (lf 12819316918)) (node (lf 131407277777063) (lf 1103492970386636836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 6789149501329412243482) (lf 3359067) (lf 3359067))) (node (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 8855419052257054507084) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 5903624711100845686792) (lf 69826438324327) (lf 69826438324327)) (node (lf 1035922481624170540) (lf 7010591507102250238000) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 10000343173) (lf 810733699129049116) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 963870381587300406) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 9150639029324633423974) (lf 15101255881) (lf 15101255881)) (node (lf 2007229) (lf 6124985642184786214924) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 94566456066088) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8634058113476532584506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794657) (lf 1103469879702585366) (lf 794657) (lf 794657)) (node (lf 3244337) (lf 7010501419716539875348) (lf 3244337) (lf 3244337))) (node (node (lf 1279038238836817932) (lf 1035951066443415592) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 1117019159478976576) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1130534359494672422) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457383) (lf 7010591498306157215776) (lf 3457383) (lf 3457383))) (node (node (lf 810742502000967812) (lf 8486322028001467220020) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058124478159274122) (lf 9150548947436481200212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192074417) (lf 8559964864919107715080) (lf 132507192074417) (lf 132507192074417)) (node (lf 954865384912748602) (lf 8781650079365475319864) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 1188989886728839172) (lf 900805692213428252) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867253227720) (lf 1103472077786349576) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3162371) (lf 6125012663782550487052) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 100059853537320) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023593) (lf 918844280247222336) (lf 66524816023593) (lf 66524816023593)) (node (lf 15772442819) (lf 1130534358420930582) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 6125039690877872898070) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939732) (lf 136347898544168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112713432342661) (lf 8043744296414825070664) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487591464) (lf 1103492971728814136) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359091) (lf 6789194542823244169252) (lf 3359091) (lf 3359091))) (node (node (lf 1035927981061849222) (lf 8265042163909842763828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 981902374967394390) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 8191075019440519381000) (lf 2007251) (lf 2007251)) (lf 9060728896)))) (node (node (node (node (lf 1161964990027153412) (lf 123154631475296) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 57728186064937) (lf 8486511179185817124916) (lf 57728186064937) (lf 57728186064937)) (node (lf 14295916691) (lf 9150621008329054142554) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 828737101985300488) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 8855392004271011168284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447573) (lf 9150620988537844842550) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853205) (lf 1103463281961631756) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 855760899175432204) (lf 3195157) (lf 3195157))) (node (node (lf 1220745) (lf 126450682822696) (lf 1220745) (lf 1220745)) (node (lf 12685107381) (lf 981901273039798336) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 1130511269347491872) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8560145016600784257046) (lf 3178833) (lf 3178833))) (node (node (lf 15100813469) (lf 1053936877918748716) (lf 15100813469) (lf 15100813469)) (node (lf 4899512329) (lf 9150639012831959007304) (lf 4899512329) (lf 4899512329)) (node (lf 1630363545429098538) (lf 5460866824533992112136) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 98965375057960) (lf 8781478932684030279718) (lf 98965375057960) (lf 98965375057960)))) (node (node (node (lf 7158066364012550996100) (lf 85766202261532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510458404) (lf 7527109351664846848054) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9003002017000365523092) (lf 9150639026026098540640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121032761) (lf 8560145008904202862600) (lf 8121032761) (lf 8121032761))) (node (node (lf 792721505079361672) (lf 1026906485403975708) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091751) (lf 1080966172667019322) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087639) (lf 1103512759985618956) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 6789095454835348815892) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 963886874261880872) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819316918) (lf 1026943867054456896) (lf 12819316918) (lf 12819316918)) (node (lf 1108016365787996386) (lf 134701314818086) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490139) (lf 8191210137324945391642) (lf 3490139) (lf 3490139))) (node (node (lf 29140078370853) (lf 9150611975841031946284) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455107) (lf 8634085144969901506636) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090831) (lf 6789068426640514777096) (lf 132507192090831) (lf 132507192090831)) (node (lf 1026919680415924276) (lf 7231979457584931782704) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 11074117765) (lf 6863008536317934354460) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446953) (lf 1035927976698970166) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761481) (lf 1080992561886003306) (lf 1761481) (lf 1761481)) (node (lf 8523604031) (lf 7010429357724455305228) (lf 8523604031) (lf 8523604031))) (node (node (lf 1220629) (lf 918833285130780712) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1008908579568877626) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095008) (lf 1130494776001740822) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391797) (lf 6789194534027151147028) (lf 3391797) (lf 3391797))) (node (node (lf 103914654638235) (lf 123153758814248) (lf 103914654638235) (lf 103914654638235)) (node (lf 1017928978064244931) (lf 128651317035072) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273269289) (lf 138001460477994) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342697) (lf 8191210140623480274976) (lf 3342697) (lf 3342697))) (node (node (lf 8412526040113556504708) (lf 900818886352961588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 8412724220483030745172) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124957360) (lf 693629112224530440) (lf 132507124957360) (lf 132507124957360)) (node (lf 1035930178205564986) (lf 8781695118660283990078) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1155211) (lf 1008892084880932892) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 8265105215404137693238) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 1103478674856214536) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293443) (lf 6051252709085342334988) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283269) (lf 981884780365135912) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 1026930672914726976) (lf 16711622837) (lf 16711622837)) (node (lf 57731139264581) (lf 1130494776270176282) (lf 57731139264581) (lf 57731139264581)) (node (lf 3227973) (lf 7231844335302459260950) (lf 3227973) (lf 3227973))) (node (node (lf 270363) (lf 9150395803058917769260) (lf 270363) (lf 270363)) (node (lf 125907840311429) (lf 8634058121173113978952) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 1130531062167699512) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 8560118002699601379364) (lf 3252619) (lf 3252619))) (node (node (lf 31338833174565) (lf 900818889976905780) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510190665) (lf 8855446079352376918102) (lf 6510190665) (lf 6510190665)) (node (lf 2023635) (lf 738665108498317320) (lf 2023635) (lf 2023635)) (lf 1053952273296474184)))) (node (node (node (node (lf 1335429) (lf 1053968765970890854) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 1008905281033994292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14698569923) (lf 1053962168028708954) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 1044909887320309768) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 9150548916650155622428) (lf 1187979) (lf 1187979)) (node (lf 9002839869819446395028) (lf 9150666024534118629430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305037) (lf 1103469879031496716) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 7010591487311040937996) (lf 3490077) (lf 3490077))) (node (node (lf 1515681) (lf 8456241192) (lf 1515681) (lf 1515681)) (node (lf 12685058205) (lf 1053958868151468096) (lf 12685058205) (lf 12685058205)) (node (lf 7449927779) (lf 134701180600356) (lf 7449927779) (lf 7449927779)) (node (lf 3375445) (lf 6051252716781923729434) (lf 3375445) (lf 3375445))) (node (node (lf 1335331) (lf 900814491930394668) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 1117002667207360584) (lf 4899512329) (lf 4899512329)) (node (lf 1126030764498763978) (lf 6051162634893771505672) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 125353654517800) (lf 8560289140584953397286) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 2483101701) (lf 1116978477548240924) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 8264979114614571089974) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 1117015861346893920) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712016057) (lf 8191264170624869285896) (lf 16712016057) (lf 16712016057))) (node (node (lf 3422724115) (lf 9150638988642703196188) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 9150485882748046737466) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926708973774) (lf 1103473178103300116) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244331) (lf 6125039689778361270292) (lf 3244331) (lf 3244331))) (node (node (lf 8043618171440365453450) (lf 981902372551442472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592289) (lf 1117015860944044096) (lf 4362592289) (lf 4362592289)) (node (lf 1108016365787996326) (lf 1103483074916057126) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3375461) (lf 8560027928508030550048) (lf 3375461) (lf 3375461))) (node (node (lf 88253503491431971867082756) (lf 9150638997438796218412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314784459) (lf 9150611993433217990732) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957436268750) (lf 6124994647185017716744) (lf 131957436268750) (lf 131957436268750)) (node (lf 837769595577647158) (lf 8191210153817619808312) (lf 837769595577647158) (lf 837769595577647158)))) (node (node (node (lf 13221798021) (lf 8264961085922410414108) (lf 13221798021) (lf 13221798021)) (node (lf 11879678096) (lf 100064014368822) (lf 11879678096) (lf 11879678096)) (node (lf 1843413) (lf 1103463281693196296) (lf 1843413) (lf 1843413)) (node (lf 1040481) (lf 8559955859918876213260) (lf 1040481) (lf 1040481))) (node (node (lf 10537312403) (lf 1008905279020367912) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 9150620990736868098106) (lf 31339772813353) (lf 31339772813353)) (node (lf 7181492323) (lf 1103486372377247766) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 7231979442191768993812) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186381) (lf 125352782102568) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 8265060189303468556360) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 1130507971886301232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 8560289137286418513952) (lf 3457387) (lf 3457387))) (node (node (lf 1324087979945549858) (lf 981883680853590068) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 112713566560397) (lf 9150611997831264501844) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7453178234893030866952) (lf 974899) (lf 974899)) (lf 102263910547514))) (node (node (node (lf 42334217805837) (lf 1080949679992602652) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 8265123229802647207990) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 1103486371437723656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 7010483400919983849484) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 1116992771199516712) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 1117002666804314176) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134550210374361710628) (lf 1130507970409906202) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260743) (lf 8191102048734865047574) (lf 3260743) (lf 3260743))) (node (node (lf 221207) (lf 8264961094718503436332) (lf 221207) (lf 221207)) (node (lf 8412634141899923931268) (lf 9150593976835685220424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803301) (lf 1130531062570352702) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473785) (lf 8191237164420267802660) (lf 3473785) (lf 3473785))) (node (node (lf 26940786663433) (lf 8265096207105371308084) (lf 26940786663433) (lf 26940786663433)) (node (lf 184724396539976) (lf 1026938371241181270) (lf 184724396539976) (lf 184724396539976)) (node (lf 2056371) (lf 8191093033839028895752) (lf 2056371) (lf 2056371)) (lf 109960223506504)))) (node (node (node (node (lf 1335431) (lf 1117021359777448042) (lf 1335431) (lf 1335431)) (node (lf 1342130966025822242) (lf 1035926878798266420) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 186922681647172) (lf 8486529217773582450784) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130791) (lf 7010591485112017682440) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 981870489130188828) (lf 1695879) (lf 1695879)) (node (lf 34638441930791) (lf 918836583665762362) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832738461) (lf 134699569987596) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 7231979437793722482700) (lf 3178789) (lf 3178789))) (node (node (lf 3959660571) (lf 1035937872303685672) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244535) (lf 1008923970718318656) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798886) (lf 1103483074781839396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 7231844337501482516506) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 918828890439909420) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 8265105227498765598796) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999)) (node (lf 9060728872) (lf 882806686598234154) (lf 9060728872) (lf 9060728872)))) (node (node (node (lf 4630618117) (lf 8412490002516081475612) (lf 4630618117) (lf 4630618117)) (node (lf 96768634421388) (lf 9150422830154240180278) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804653068439) (lf 1053967665586847844) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056379) (lf 5534689831825006821388) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 94562295316520) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 9150539925943575281722) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177982670) (lf 1103489670777962516) (lf 122610177982670) (lf 122610177982670)) (node (lf 3457325) (lf 8560009907512451268628) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 117656200593448) (lf 18143888236557) (lf 18143888236557)) (node (lf 565315) (lf 1080989262411497536) (lf 565315) (lf 565315)) (node (lf 66527500755045) (lf 1103492970520854566) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 8560036935707285307424) (lf 3506533) (lf 3506533))) (node (node (lf 125906229436579) (lf 1116987274044571692) (lf 125906229436579) (lf 125906229436579)) (node (lf 8043708269824413548682) (lf 9150639015030982262860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211049) (lf 7010438362724686807048) (lf 7584211049) (lf 7584211049)) (node (lf 100064887291958) (lf 8191237175415384080440) (lf 100064887291958) (lf 100064887291958)))) (node (node (node (lf 1122313) (lf 819740902544556060) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 900819989488533558) (lf 1466419) (lf 1466419)) (node (lf 16711950537) (lf 1103466580228128776) (lf 16711950537) (lf 16711950537)) (node (lf 991297) (lf 7453160222693544607756) (lf 991297) (lf 991297))) (node (node (lf 117110136283283) (lf 1080962874132037672) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136297) (lf 1053944575842664506) (lf 66524279136297) (lf 66524279136297)) (node (lf 15369789603) (lf 1130514567211335702) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 6051225692985136201750) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682637) (lf 1117021358502264872) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571876035) (lf 918844283602698312) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642281) (lf 1130534360165761072) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 8560036937906308562980) (lf 3285391) (lf 3285391))) (node (node (lf 1324114369164140578) (lf 1053941275965259828) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 112713499443340) (lf 1053958869493825620) (lf 112713499443340) (lf 112713499443340)) (node (lf 1666396739890462770) (lf 6789122469836043321352) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126453166161984))) (node (node (node (lf 95117487743109) (lf 8412616103305648078876) (lf 95117487743109) (lf 95117487743109)) (node (lf 1387139475112869924) (lf 8412724203990356328502) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610245001371) (lf 1103492968507588616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 7010501415318493364236) (lf 3293449) (lf 3293449))) (node (node (lf 1237141) (lf 102263037575208) (lf 1237141) (lf 1237141)) (node (lf 105016045559963) (lf 981896874993221696) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474425509) (lf 1130534358689366042) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 8560081966206000955414) (lf 3195211) (lf 3195211))) (node (node (lf 778263) (lf 9150422824656682041388) (lf 778263) (lf 778263)) (node (lf 6912925769) (lf 8855464086054305038408) (lf 6912925769) (lf 6912925769)) (node (lf 1117024664621465828) (lf 1103509465208782916) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3416479) (lf 6789194543922755797030) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 8412679166894570913844) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1117010363788755030) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 6789149491433807593480) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035944471588290644))))) (node (node (node (node (node (lf 548869) (lf 1035951068926492768) (lf 548869) (lf 548869)) (node (lf 57728185999397) (lf 9150566944242804670516) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430150867) (lf 1026940570264436826) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 918820094346887196) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740197) (lf 8486529194683838267446) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224362949183415074970) (lf 1130531058946473992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 7453232280287582666764) (lf 3260685) (lf 3260685))) (node (node (lf 1515671) (lf 119852807749672) (lf 1515671) (lf 1515671)) (node (lf 1126004373065261210) (lf 1117004865827602496) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9003056068993060733092) (lf 1103486373048336416) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457357) (lf 8781478923887937257494) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293661) (lf 1008900880973955116) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1103509466953613406) (lf 1925227) (lf 1925227)) (node (lf 963856091224653852) (lf 7453313359374526644262) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1335443) (lf 774704900767809564) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1116991672091082804) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 8855473106447699329120) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8781478916191355863048) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 1008892086894460956) (lf 10805715081) (lf 10805715081)) (node (lf 93696104703966975552176150) (lf 1026922976333267002) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825498701911) (lf 1103492968776024076) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 8559964871516177481748) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 1008918473160097832) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819316918) (lf 1008926169741606976) (lf 12819316918) (lf 12819316918)) (node (lf 135805324288167) (lf 1103503965503078436) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391835) (lf 7010591495007622332442) (lf 3391835) (lf 3391835))) (node (node (lf 1017911383462019235) (lf 8412724198492798189612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1486237360156401730) (lf 9150566957436944203852) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1648379043718709350) (lf 6051198663690790535176) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 1116987274916986924) (lf 7231952435987167510576) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 11074084997) (lf 8412526031313100505116) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 981884780365217846) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950551) (lf 9150666050922397696102) (lf 16711950551) (lf 16711950551)) (node (lf 1810621) (lf 666609713483513868) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 819754091852234792) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 8855419042361449857082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321437) (lf 1130491477466808342) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 7231862348601457147924) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305586188) (lf 1053965465221333032) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235326147) (lf 126452293746752) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243881) (lf 134701985955882) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539303) (lf 7231952427191074488352) (lf 3539303) (lf 3539303))) (node (node (lf 1026919682631049378) (lf 8855256909476329340980) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 963886876946251860) (lf 1679437) (lf 1679437)) (node (lf 16175186152) (lf 5903651732698609958920) (lf 16175186152) (lf 16175186152)) (node (lf 963872584167505978) (lf 8781695115361749106744) (lf 963872584167505978) (lf 963872584167505978)))) (node (node (node (lf 145140367032329) (lf 918820090991345692) (lf 145140367032329) (lf 145140367032329)) (node (lf 12550840499) (lf 918834387998048310) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1103473177297993736) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 6789095450437302304780) (lf 3187075) (lf 3187075))) (node (node (lf 14295670933) (lf 918834384642424872) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 954873077803057216) (lf 12416639157) (lf 12416639157)) (node (lf 15772442787) (lf 1103469879971020826) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 720658406570197014) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 810742495222071340) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 8265105225299742343240) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205353373736) (lf 1130514569493037112) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391859) (lf 7010555471708161441828) (lf 3391859) (lf 3391859))) (node (node (lf 126456052375686) (lf 8412616116499787612212) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040714443) (lf 8412724221582542372950) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 8560009900915381501960) (lf 2007219) (lf 2007219)) (lf 9329164352)))) (node (node (node (node (lf 1106053) (lf 1035953267949748324) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 8634085131775761973300) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698602707) (lf 1035947769519194202) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 882780298319052808) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 954848891365916700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 1035927978309894198) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853197) (lf 1130484879725854732) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 882782497342308364) (lf 3277079) (lf 3277079))) (node (node (lf 1515669) (lf 128649974513704) (lf 1515669) (lf 1515669)) (node (lf 12685107373) (lf 1008922871206674496) (lf 12685107373) (lf 12685107373)) (node (lf 7047274595) (lf 1130514567882424352) (lf 7047274595) (lf 7047274595)) (node (lf 3211601) (lf 7453367393773962166294) (lf 3211601) (lf 3211601))) (node (node (lf 123705863938193) (lf 1116987273641459756) (lf 123705863938193) (lf 123705863938193)) (node (lf 860233) (lf 1053952272424058952) (lf 860233) (lf 860233)) (node (lf 1630363545428901930) (lf 5534653800828964536328) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 102263909990440) (lf 8191210143922015158310) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 1089541) (lf 900805692213231644) (lf 1089541) (lf 1089541)) (node (lf 1351104630041640972) (lf 7822257256844736544822) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 1053965466563592288) (lf 1761367) (lf 1761367)) (node (lf 1693419988264484920) (lf 8781505937789120135176) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1204243) (lf 8855473069064303984668) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1116994970222854202) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 1130488178797658132) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522857) (lf 7010456383720266088468) (lf 3522857) (lf 3522857))) (node (node (lf 837755303000948874) (lf 1008922871206674472) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356228145) (lf 1035951066443415616) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076870068535266394278) (lf 137999849701414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539291) (lf 8560145018799807512602) (lf 3539291) (lf 3539291))) (node (node (lf 55528357437477) (lf 1026915281496997932) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 9150593979034708475980) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058063) (lf 5682272789415183171592) (lf 132507192058063) (lf 132507192058063)) (node (lf 1035926879402246196) (lf 8781505959779352690736) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 13221601413) (lf 819740898383806492) (lf 13221601413) (lf 13221601413)) (node (lf 1369155862660481064) (lf 1053942375476887606) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 2040023) (lf 1117021358905032810) (lf 2040023) (lf 2040023)) (node (lf 14093884494345342271550) (lf 7231790286609372577804) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 46732801187861) (lf 954862082686615592) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1026922978078392378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 137998775959574) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 7231952420594004721684) (lf 3424565) (lf 3424565))) (node (node (lf 121506840682651) (lf 1035953265466703912) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 1117024657037197376) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 134703328297002) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 8560145022098342395936) (lf 3359083) (lf 3359083))) (node (node (lf 1026919682631049348) (lf 918833285130879028) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5167947789) (lf 9150593983432754987092) (lf 5167947789) (lf 5167947789)) (node (lf 16175136944) (lf 6789095448238279049224) (lf 16175136944) (lf 16175136944)) (node (lf 1053944576715079738) (lf 8560199085085080240196) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 1269899) (lf 1026906483658850332) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 8634040096878999814198) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 1130500272620437512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3318163) (lf 6125039685380314759180) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 1008906378532012072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136351858475188) (lf 1035937872303685696) (lf 136351858475188) (lf 136351858475188)) (node (lf 57731139018789) (lf 137999044395034) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 8560009908611962896406) (lf 3162439) (lf 3162439))) (node (node (lf 270359) (lf 810742499382820908) (lf 270359) (lf 270359)) (node (lf 125908377182341) (lf 9150566955237920948296) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 1103512762938409016) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375481) (lf 8781478931584518651940) (lf 3375481) (lf 3375481))) (node (node (lf 22542605918217) (lf 8633995059783214399540) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583932489) (lf 9150593984532266614870) (lf 7583932489) (lf 7583932489)) (node (lf 2023603) (lf 6493992579054663139336) (lf 2023603) (lf 2023603)) (lf 1080973871060746312)))) (node (node (node (node (lf 1597573) (lf 1080990363735162982) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 9150611980239078457396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14698569875) (lf 9150666044325327929434) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 6789194527430081380360) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 963856090620674076) (lf 1187975) (lf 1187975)) (node (lf 9002857884217955877012) (lf 1080963974583681078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101304989) (lf 1103472078054785036) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7231952416195958210572) (lf 3522845) (lf 3522845))) (node (node (lf 1515657) (lf 954873077803057192) (lf 1515657) (lf 1515657)) (node (lf 12684992669) (lf 1117009263874179136) (lf 12684992669) (lf 12684992669)) (node (lf 6913024039) (lf 137999715483684) (lf 6913024039) (lf 6913024039)) (node (lf 3391829) (lf 6125039693076896153626) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 8265060173910305767468) (lf 2617548835) (lf 2617548835)) (node (lf 7047028745) (lf 8855392030659290234956) (lf 7047028745) (lf 7047028745)) (node (lf 137454927306978) (lf 6124949611188743929864) (lf 137454927306978) (lf 137454927306978)) (node (lf 126452897726504) (lf 8781650069469870669862) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 4630585349) (lf 85770363011100) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 8412553067204515938358) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967038163) (lf 8855473108646722584676) (lf 14967038163) (lf 14967038163)) (node (lf 1121531563521933496) (lf 8560199052099731406856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570207763) (lf 1053928083168247836) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841255) (lf 900822188511789114) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373654) (lf 134700106858516) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326251) (lf 6789122476433113088020) (lf 3326251) (lf 3326251))) (node (node (lf 981886983751221386) (lf 1008923970718318632) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35737953509409) (lf 123153758814272) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846502) (lf 1130504672680280102) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391845) (lf 6789149504627947126816) (lf 3391845) (lf 3391845))) (node (node (lf 88255274378863047984037892) (lf 1053936879261270060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 1026932873683042380) (lf 120410416439491) (lf 120410416439491)) (node (lf 131957436235982) (lf 675614713715015688) (lf 131957436235982) (lf 131957436235982)) (node (lf 100064886784054) (lf 8560145035292481929272) (lf 100064886784054) (lf 100064886784054)))) (node (node (node (lf 1122439) (lf 8486322014807327686684) (lf 1122439) (lf 1122439)) (node (lf 16107577516) (lf 8265042165009354391606) (lf 16107577516) (lf 16107577516)) (node (lf 16711852233) (lf 1130484879457419272) (lf 16711852233) (lf 16711852233)) (node (lf 1040449) (lf 8781316788803793485836) (lf 1040449) (lf 1040449))) (node (node (lf 12147925139) (lf 1026919677798285352) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 1035930177333149754) (lf 66524279136309) (lf 66524279136309)) (node (lf 15504023779) (lf 1130507970141470742) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230797) (lf 1080990361923141672) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 8633995070778330677320) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 1130514568956166192) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506539) (lf 6494001601647080685604) (lf 3506539) (lf 3506539))) (node (node (lf 1324114368224616482) (lf 1008905279020466228) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 121509793849485) (lf 1026937271729553492) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 6051252706886319079432) (lf 811091) (lf 811091)) (lf 119856096297024))) (node (node (node (lf 1206988891270258692) (lf 1116978477548437532) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 6863008549520194945170) (lf 8634058111277509328950) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733373595) (lf 1130507969201946632) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 7231844329804901122060) (lf 3178761) (lf 3178761))) (node (node (lf 14429905047) (lf 100064014286888) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814629418) (lf 109959619084352) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603336999258325028) (lf 1103489671180615706) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 8560036930209727168534) (lf 3293511) (lf 3293511))) (node (node (lf 516123) (lf 9150404810258172526636) (lf 516123) (lf 516123)) (node (lf 8412670170696942895236) (lf 1008916276150272072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 1130534361105285182) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539321) (lf 8560172045895129923620) (lf 3539321) (lf 3539321))) (node (node (lf 57727649128487) (lf 9150539922645040398388) (lf 57727649128487) (lf 57727649128487)) (node (lf 184725470281800) (lf 9150621006130030886998) (lf 184725470281800) (lf 184725470281800)) (node (lf 1859795) (lf 8560027915313891016712) (lf 1859795) (lf 1859795)) (lf 1035940073810214988)))) (node (node (node (node (lf 1597575) (lf 128651921178730) (lf 1597575) (lf 1597575)) (node (lf 1342130966965354539) (lf 9150639001836842729524) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 186922681647124) (lf 8634103170363527299168) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130775) (lf 7231952413996934955016) (lf 16712130775) (lf 16712130775))) (node (node (lf 113259362467974) (lf 8412724189696705167388) (lf 113259362467974) (lf 113259362467974)) (node (lf 34638441930775) (lf 954865381221597242) (lf 34638441930775) (lf 34638441930775)) (node (lf 8265136760400524181660) (lf 137998104870924) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195173) (lf 8560145011103226118156) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 1053952271081603112) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1026938369496236096) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777123) (lf 1103486373316771876) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539285) (lf 6125057707475405668378) (lf 3539285) (lf 3539285))) (node (node (lf 12013838499) (lf 954857687458938924) (lf 12013838499) (lf 12013838499)) (node (lf 15638012041) (lf 8855401037858544992332) (lf 15638012041) (lf 15638012041)) (node (lf 62129856929895) (lf 7010393326728413020168) (lf 62129856929895) (lf 62129856929895)) (node (lf 9329164328) (lf 1044936275599491114) (lf 9329164328) (lf 9329164328)))) (node (node (node (lf 2483200005) (lf 8855211860285916020764) (lf 2483200005) (lf 2483200005)) (node (lf 103365905588364) (lf 900819985864589366) (lf 103365905588364) (lf 103365905588364)) (node (lf 1108007568553951382) (lf 9150666049822886068324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056413) (lf 5682263784414951669772) (lf 2056413) (lf 2056413))) (node (node (lf 14161191059) (lf 900814488306286632) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 954865384040333370) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1103503964429336596) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 6125057704176870785044) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 1117012562409111592) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1117018059967332416) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 1130514568285077542) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 828750296124833824) (lf 3539301) (lf 3539301))) (node (node (lf 125906229502117) (lf 819754092523339828) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634004080183119200394) (lf 1053954471447314508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210993) (lf 7231799291609604079624) (lf 7584210993) (lf 7584210993)) (node (lf 102263910039610) (lf 8560172056890246201400) (lf 102263910039610) (lf 102263910039610)))) (node (node (node (lf 145138219294724) (lf 837755296893321244) (lf 145138219294724) (lf 145138219294724)) (node (lf 3691421747) (lf 7896125297933001785398) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 1130488177992351752) (lf 1843401) (lf 1843401)) (node (lf 925793) (lf 8559964867118130970636) (lf 925793) (lf 925793))) (node (node (lf 12147990677) (lf 1116991671687872552) (lf 12147990677) (lf 12147990677)) (node (lf 35737953542185) (lf 9150666026733141884986) (lf 35737953542185) (lf 35737953542185)) (node (lf 15772475619) (lf 1103503964563554326) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 6789095455934860443670) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 128651317035048) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 8412670170690432434248) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129453998121) (lf 1103486374658949176) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309935) (lf 828752495148089380) (lf 3309935) (lf 3309935))) (node (node (lf 127005875298467) (lf 1080962874132135988) (lf 127005875298467) (lf 127005875298467)) (node (lf 120960038027404) (lf 1117009264277127252) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023669) (lf 7010483398720960593928) (lf 2023669) (lf 2023669)) (lf 128652189450304))) (node (node (node (lf 112709673787525) (lf 9150485866255372320796) (lf 112709673787525) (lf 112709673787525)) (node (lf 1387139475112869908) (lf 8486511180285328752694) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 120410684874907) (lf 1130514566271811592) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7231862344203410636812) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 109955995140136) (lf 10805764233) (lf 10805764233)) (node (lf 103916399648923) (lf 1008918473160097856) (lf 103916399648923) (lf 103916399648923)) (node (lf 125909316706469) (lf 1103472079396962336) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 7010591492808599076886) (lf 3244363) (lf 3244363))) (node (node (lf 778303) (lf 837764097147093036) (lf 778303) (lf 778303)) (node (lf 179226167279682) (lf 9150611991234194735176) (lf 179226167279682) (lf 179226167279682)) (node (lf 1080992019110461640) (lf 1103512763743715396) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359103) (lf 7453277330577507614758) (lf 3359103) (lf 3359103))) (node (node (lf 31339370061861) (lf 8634040095779488186420) (lf 31339370061861) (lf 31339370061861)) (node (lf 5839167571) (lf 8486511200076538052698) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7010510420318724866056) (lf 2040053) (lf 2040053)) (lf 1117010364661170262))))) (node (node (node (node (node (lf 286739) (lf 1117015862219309152) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 981883683269722164) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698586323) (lf 8634112174264247173210) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 8781397851398063046664) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552966797) (lf 7896161312436369653788) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 1026920779055136822) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956382669815962) (lf 1103512759717183496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 8191102043237306908684) (lf 3326221) (lf 3326221))) (node (node (lf 10805747849) (lf 123151745286184) (lf 10805747849) (lf 10805747849)) (node (lf 1126003273486450842) (lf 112158642372672) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099004218327990436) (lf 1130507970812559392) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490125) (lf 7231979443291280621590) (lf 3490125) (lf 3490125))) (node (node (lf 1297089473536073756) (lf 1026915279751872556) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 598085) (lf 1035937873914544200) (lf 598085) (lf 598085)) (node (lf 61030076604459) (lf 1103512765488545886) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035913685262712860) (lf 8191183122324250886182) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1597587) (lf 810733698323644444) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 837769590544482358) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804037) (lf 9150621011627589025888) (lf 14832804037) (lf 14832804037)) (node (lf 1117028512710705334) (lf 7231979435594699227144) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11879456905) (lf 8855464061865049227292) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 1035930175722225722) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510338135) (lf 1103503963892465676) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 6051225691885624573972) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 1117004865827602472) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564858) (lf 1117012562409111616) (lf 1564858) (lf 1564858)) (node (lf 131407143526567) (lf 1103509463061299236) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 8191183115727181119514) (lf 3440987) (lf 3440987))) (node (node (lf 1351717) (lf 8855446056262632734764) (lf 1351717) (lf 1351717)) (node (lf 1486246156249423938) (lf 8412724216084984234060) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1648386740367253606) (lf 6124985639985762959368) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 98965375156276) (lf 8191183127821809025072) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 13221568645) (lf 9150395794262824747036) (lf 13221568645) (lf 13221568645)) (node (lf 62125695672361) (lf 1008906378532094006) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843415) (lf 1117019159881777254) (lf 1843415) (lf 1843415)) (node (lf 137455329837244) (lf 6493920523659648335884) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 14161240211) (lf 98960341893160) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 9150566947541339553850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321377) (lf 1103472078725873686) (lf 15101321377) (lf 15101321377)) (node (lf 3326257) (lf 8191093040436098662420) (lf 3326257) (lf 3326257))) (node (node (lf 88521223397525) (lf 1080987063388209192) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 1080992560946430016) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 138000520839210) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178857) (lf 8560118000500578123808) (lf 3178857) (lf 3178857))) (node (node (lf 1026915284114751620) (lf 9150404814656219037748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167996997) (lf 9150566961834990714964) (lf 5167996997) (lf 5167996997)) (node (lf 132507124957360) (lf 6051225685288554807304) (lf 132507124957360) (lf 132507124957360)) (node (lf 981886982677020730) (lf 8560172060188781084734) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 13490069641) (lf 954848888547180572) (lf 13490069641) (lf 13490069641)) (node (lf 12148170915) (lf 9150539923744552026166) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1130494775062216712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 954863182198259752) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614297269) (lf 963880277192015936) (lf 136901614297269) (lf 136901614297269)) (node (lf 8634112179769926238370) (lf 1130491477735243802) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 6493974572352735019030) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 7896017206044386557996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 963880279876485192) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404901) (lf 1103503966845255736) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424627) (lf 7010591500505180471332) (lf 3424627) (lf 3424627))) (node (node (lf 1035927981061849222) (lf 8633977045384704884788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 8486511197877514797142) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 8781370829800298774536) (lf 2056439) (lf 2056439)) (lf 918844284475113544)))) (node (node (node (node (lf 1138821) (lf 1117018061242564708) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 8855446060660679245876) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430134467) (lf 8855491117547673960538) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 909801896485928968) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980976582794) (lf 8265105201110486532124) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002857885867424759972) (lf 9150639002936354357302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853149) (lf 1103464381473275916) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 6789194529629104635916) (lf 3277083) (lf 3277083))) (node (node (lf 12416458889) (lf 131948912050216) (lf 12416458889) (lf 12416458889)) (node (lf 12685107357) (lf 1026937269984591936) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 1103509462792863776) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 8781532967083465801750) (lf 3244369) (lf 3244369))) (node (node (lf 15100813457) (lf 94566456229932) (lf 15100813457) (lf 15100813457)) (node (lf 598025) (lf 9150666034429723279432) (lf 598025) (lf 598025)) (node (lf 1630361895557480490) (lf 5682227753418909384712) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9328656424) (lf 8560145025396877279270) (lf 9328656424) (lf 9328656424)))) (node (node (node (lf 872488965) (lf 1008892084880736284) (lf 872488965) (lf 872488965)) (node (lf 1351106279510409228) (lf 7896044233139708969014) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839151127) (lf 9150666047623862812768) (lf 5839151127) (lf 5839151127)) (node (lf 16712130793) (lf 8191237149027105013768) (lf 16712130793) (lf 16712130793))) (node (node (lf 1543675923) (lf 9150620974244193681436) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 102263037624378) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195727) (lf 1103469879568367636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 7231817312605183361044) (lf 3162411) (lf 3162411))) (node (node (lf 981870491076804746) (lf 1117009263874179112) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356228129) (lf 1053965465221333056) (lf 35738356228129) (lf 35738356228129)) (node (lf 1071984270166999206) (lf 1103478676869480486) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3318163) (lf 6125057710773940551712) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 9150620983040286703660) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410282221763) (lf 1008918475173527628) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436268774) (lf 5903633718300100444168) (lf 131957436268774) (lf 131957436268774)) (node (lf 1035926879670681652) (lf 8781695110963702595632) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 11074183301) (lf 7379517370382741323804) (lf 11074183301) (lf 11074183301)) (node (lf 1369155863667154984) (lf 1080963973643763766) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15101239497) (lf 1117024657439916144) (lf 15101239497) (lf 15101239497)) (node (lf 1040505) (lf 7453151215494289850380) (lf 1040505) (lf 1040505))) (node (node (lf 10182836931262867980292) (lf 963869282075574312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 8634112156672061128762) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 1103483073842315286) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 8191183112428646236180) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 1080989262411497512) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 131949851967552) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 138002265882666) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391851) (lf 8191237162221244547104) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 954862082686713908) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 1008922873220038740) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 7010456377123196321800) (lf 974947) (lf 974947)) (node (lf 1080966174479351866) (lf 8781695121958818873412) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 1663115) (lf 1035913683047809052) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 9150548930943806783542) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350227) (lf 1103483072902791176) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326211) (lf 6493974566855176880140) (lf 3326211) (lf 3326211))) (node (node (lf 1237015) (lf 1026920777309929512) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1053952271081603136) (lf 1531963) (lf 1531963)) (node (lf 1603338648727339076) (lf 1103483074110750746) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211591) (lf 6789140491931134230550) (lf 3211591) (lf 3211591))) (node (node (lf 516129) (lf 6863008545114027376684) (lf 516129) (lf 516129)) (node (lf 8412670172896167502018) (lf 981894678385999944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404873) (lf 1130514569895690302) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408249) (lf 7231979450987862016036) (lf 3408249) (lf 3408249))) (node (node (lf 57727112241189) (lf 9150503893848021368884) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096333) (lf 1008923972731666518) (lf 7584096333) (lf 7584096333)) (node (lf 2056419) (lf 6789140484234552836104) (lf 2056419) (lf 2056419)) (lf 1117002667811340360)))) (node (node (node (node (lf 1138823) (lf 1117019160754192486) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 1026919679543509044) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 1080983765792981082) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 7231916385199915925512) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 8634058096983858167836) (lf 1695889) (lf 1695889)) (node (lf 9002857885867424645268) (lf 1116992771602710582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832804045) (lf 1130493675819008012) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 7453313345080875483148) (lf 3178785) (lf 3178785))) (node (node (lf 828750302433935496) (lf 1008916274136809512) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 851282596235411612) (lf 116556688949312) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 7449927719) (lf 1103478676735262756) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 6789122479731647971354) (lf 3424597) (lf 3424597))) (node (node (lf 2885984291) (lf 8855355984270085161004) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 9150539935839179931724) (lf 15638012101) (lf 15638012101)) (node (lf 137454927306954) (lf 630578717441228808) (lf 137454927306954) (lf 137454927306954)) (node (lf 126453166161960) (lf 828759092217905194) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 1409392645) (lf 6641602571436743295004) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 8486340043499488362550) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716439) (lf 9150621013826612281444) (lf 16577716439) (lf 16577716439)) (node (lf 2056427) (lf 8560289124092278980616) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 9150666010240467468316) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 9150503897146556252218) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373646) (lf 1103486372243030036) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375405) (lf 7010483405318030360596) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 1026938369496236072) (lf 1286173) (lf 1286173)) (node (lf 4362543137) (lf 1035953265466703936) (lf 4362543137) (lf 4362543137)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 7010510433512864399392) (lf 3424613) (lf 3424613))) (node (node (lf 99517413499043) (lf 9150666019036560490540) (lf 99517413499043) (lf 99517413499043)) (node (lf 129207314800843) (lf 8855473095452583051340) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 6493929528659879837704) (lf 131407344877774) (lf 131407344877774)) (node (lf 1035927979182309430) (lf 8781505964177399201848) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 1237127) (lf 8855256896282189807644) (lf 1237127) (lf 1237127)) (node (lf 131953275011216) (lf 8855337975369133785142) (lf 131953275011216) (lf 131953275011216)) (node (lf 1745097) (lf 1103464381204840456) (lf 1745097) (lf 1745097)) (node (lf 991345) (lf 6493929530858903093260) (lf 991345) (lf 991345))) (node (node (lf 14295408787) (lf 1035926877187244072) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558569) (lf 8855491099955487916090) (lf 35737953558569) (lf 35737953558569)) (node (lf 15772459235) (lf 1103489670912180246) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 8191237155624174780436) (lf 3408183) (lf 3408183))) (node (node (lf 88521223348365) (lf 1117019159478976552) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 8855355999663247949896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 1103503966308384816) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162479) (lf 6789149506826970382372) (lf 3162479) (lf 3162479))) (node (node (lf 10847144912192706764834) (lf 1026919677798383668) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 121509793800333) (lf 9150621005030519259220) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 6125039683181291503624) (lf 811059) (lf 811059)) (lf 123154362794048))) (node (node (node (lf 1207006483456303108) (lf 85770363207708) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1482805) (lf 9150566945342316298294) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 1103489669972656136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8781370831999322030092) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 102258876825640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629402) (lf 954875276826345536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727093284) (lf 1130514567479771162) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342663) (lf 999881586956910614) (lf 3342663) (lf 3342663))) (node (node (lf 778267) (lf 819749698637578284) (lf 778267) (lf 778267)) (node (lf 8412670172895966150788) (lf 8486529204579442917448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899593) (lf 1103492972534120516) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 8560289139485441769508) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 954862085505450036) (lf 31338833174537) (lf 31338833174537)) (node (lf 184725470445644) (lf 1035945570495938646) (lf 184725470445644) (lf 184725470445644)) (node (lf 1859763) (lf 747672307753074696) (lf 1859763) (lf 1859763)) (lf 1117004867103031372)))) (node (node (node (node (lf 1204363) (lf 1117024658312331376) (lf 1204363) (lf 1204363)) (node (lf 1342130966965346338) (lf 1053941277307781172) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1531270608053633044) (lf 8855464099248444571744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 7453313342881852227592) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 8486511165991677591580) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 963872580610555962) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 1103483073171226636) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560172032700990390284) (lf 3162407) (lf 3162407))) (node (node (lf 6107127827) (lf 1080973869248479272) (lf 6107127827) (lf 6107127827)) (node (lf 69823350956087) (lf 1035945568885194816) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108608643239) (lf 1130507971080994852) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359063) (lf 6789140494130157486106) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 8412679162496524402732) (lf 15235063971) (lf 15235063971)) (node (lf 127556839309448) (lf 963882478899740748) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826572574827) (lf 5534689829625983565832) (lf 69826572574827) (lf 69826572574827)) (node (lf 837764098019508268) (lf 882809985133166634) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 4630683653) (lf 9150359765465805717532) (lf 4630683653) (lf 4630683653)) (node (lf 103365704188044) (lf 918834384642506806) (lf 103365704188044) (lf 103365704188044)) (node (lf 16711868629) (lf 1117018060370149476) (lf 16711868629) (lf 16711868629)) (node (lf 2056381) (lf 5903624713299868942348) (lf 2056381) (lf 2056381))) (node (node (lf 10403111059) (lf 1008900880973791272) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 9150548933142830039098) (lf 135802505322647) (lf 135802505322647)) (node (lf 794719) (lf 1103466581167652886) (lf 794719) (lf 794719)) (node (lf 3178801) (lf 6493992585651732906004) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 119855223881768) (lf 18143888187405) (lf 18143888187405)) (node (lf 614467) (lf 125352782102592) (lf 614467) (lf 614467)) (node (lf 57731273498665) (lf 1103503965637296166) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359079) (lf 6789194540624220913696) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565637) (lf 8043600170231632674868) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478226456714) (lf 9150666036628746534988) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 925801) (lf 7453160220494521352200) (lf 925801) (lf 925801)) (node (lf 900822189384204346) (lf 8560199078488010473528) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 145140366778372) (lf 9150422815860589019164) (lf 145140366778372) (lf 145140366778372)) (node (lf 3959857203) (lf 8265060179407863906358) (lf 3959857203) (lf 3959857203)) (node (lf 2040033) (lf 1103469878763061256) (lf 2040033) (lf 2040033)) (node (lf 925761) (lf 8781325796003048243212) (lf 925761) (lf 925761))) (node (node (lf 14295474325) (lf 98964502642728) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023605) (lf 1080966173606936634) (lf 66524816023605) (lf 66524816023605)) (node (lf 15504007363) (lf 1130525562327777302) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7010456384819777716246) (lf 3440955) (lf 3440955))) (node (node (lf 6936696433977169445004) (lf 1117024657037197352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182403) (lf 9150539933640156676168) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500509225) (lf 1130507972423172152) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342703) (lf 855774093314965540) (lf 3342703) (lf 3342703))) (node (node (lf 100066766635142) (lf 1116991671687970868) (lf 100066766635142) (lf 100066766635142)) (node (lf 990904631520952460) (lf 8486484176279750525014) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056437) (lf 7231844327605877866504) (lf 2056437) (lf 2056437)) (lf 136348502523968))) (node (node (node (lf 95118293082253) (lf 900805695837372444) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363446580124630417428) (lf 8855446061760190873654) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224371956933029675210) (lf 1103503963624030216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 8191093036038052151308) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 112155286831144) (lf 1319063) (lf 1319063)) (node (lf 105015911276699) (lf 1026932871938015296) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 1103473178908606496) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 7231952421693516349462) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 918828887084367916) (lf 1318945) (lf 1318945)) (node (lf 179227241021506) (lf 1026930674659786824) (lf 179227241021506) (lf 179227241021506)) (node (lf 1117020816129425608) (lf 1130531063375659082) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3383707) (lf 8560081975002093977638) (lf 3383707) (lf 3383707))) (node (node (lf 26940786647049) (lf 9150548929844295155764) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 8634085152666482901082) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 7231871349203642138632) (lf 2007269) (lf 2007269)) (lf 1008926172627337306))))) (node (node (node (node (node (lf 548899) (lf 123154363039840) (lf 548899) (lf 548899)) (node (lf 31339370061833) (lf 8412724202890844700724) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295916739) (lf 8855473103149164445786) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 792708304429465608) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 8486457122796149047324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103916265447589) (lf 8855473083357955145782) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 1130534357481406472) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 828739301008556044) (lf 3178773) (lf 3178773))) (node (node (lf 1319061) (lf 125351036977192) (lf 1319061) (lf 1319061)) (node (lf 1126004372998078618) (lf 963886874261880896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099005867796758692) (lf 1103489671583268896) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3539277) (lf 8191210135125922136086) (lf 3539277) (lf 3539277))) (node (node (lf 10805813393) (lf 1035922479140831276) (lf 10805813393) (lf 10805813393)) (node (lf 7047028805) (lf 8855491107652069310536) (lf 7047028805) (lf 7047028805)) (node (lf 1630363545429098570) (lf 1103512766159634536) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 94567328481320) (lf 8560118003799113007142) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1597603) (lf 819740897712603164) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 7379535399074901999670) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295802005) (lf 1035951068054077536) (lf 14295802005) (lf 14295802005)) (node (lf 2039929) (lf 8191210127429340741640) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 9150611967044938924060) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 1053944574500143162) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 1103509461450686476) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408169) (lf 6125012668180596998164) (lf 3408169) (lf 3408169))) (node (node (lf 120409073885339) (lf 112158642372648) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564854) (lf 119855223881792) (lf 1564854) (lf 1564854)) (node (lf 135805726941351) (lf 1103512761596231716) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 8560117997202043240474) (lf 3473755) (lf 3473755))) (node (node (lf 55528088969251) (lf 1008900882987483180) (lf 55528088969251) (lf 55528088969251)) (node (lf 1486246157188948034) (lf 8486511192379956658252) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 132507192090855) (lf 6493920521460625080328) (lf 132507192090855) (lf 132507192090855)) (node (lf 963869285364187188) (lf 8560118009296671146032) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 10000375941) (lf 810733703289798684) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 1026920777310011446) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711868617) (lf 9150666053121420951658) (lf 16711868617) (lf 16711868617)) (node (lf 8523735135) (lf 6789068428839538032652) (lf 8523735135) (lf 8523735135))) (node (node (lf 7748434236364146507923) (lf 900818886352863272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 981886981804605498) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304993) (lf 1103473178237517846) (lf 15101304993) (lf 15101304993)) (node (lf 3375413) (lf 6789149498030877360148) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 1117015860944044072) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 1117021358502264896) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 134702522892330) (lf 66527500754985) (lf 66527500754985)) (node (lf 3228009) (lf 7231979448788838760480) (lf 3228009) (lf 3228009))) (node (node (lf 1026919682161262724) (lf 819754096684089396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5167996941) (lf 981901275455766612) (lf 5167996941) (lf 5167996941)) (node (lf 16175186096) (lf 6125012661583527231496) (lf 16175186096) (lf 16175186096)) (node (lf 1026922978950807610) (lf 8560289153779092930622) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 900799099506311300) (lf 963856087936139292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170899) (lf 954863185017077814) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 134699301552136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227907) (lf 7231817308207136849932) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 963870381587218472) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 1008916274136809536) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 1103472078994309146) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 7010483406417541988374) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615890572) (lf 8264952087519248678956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377247941) (lf 8265123239698251857992) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 1103509464403476536) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506547) (lf 7231952429390097743908) (lf 3506547) (lf 3506547))) (node (node (lf 26940786663461) (lf 9150485879449511854132) (lf 26940786663461) (lf 26940786663461)) (node (lf 130856783569098) (lf 8634085150467459645526) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023651) (lf 6125057697579801018376) (lf 2023651) (lf 2023651)) (lf 1026930675532202056)))) (node (node (node (node (lf 1204357) (lf 125353654730852) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 9150593965840568942644) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430134419) (lf 9150639022727563657306) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 999873890375516168) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980775231620) (lf 8855401011470265925660) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 1053942376819408950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305045) (lf 1103466580496564236) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 7010555458514021908492) (lf 3440925) (lf 3440925))) (node (node (lf 1319049) (lf 136347495432232) (lf 1319049) (lf 1319049)) (node (lf 12685058221) (lf 1035944469373550656) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 1103473179177041956) (lf 7047274535) (lf 7047274535)) (node (lf 3342673) (lf 8560289131788860375062) (lf 3342673) (lf 3342673))) (node (node (lf 123156108116112) (lf 9150485875051465343020) (lf 123156108116112) (lf 123156108116112)) (node (lf 7047028745) (lf 1080973870188331080) (lf 7047028745) (lf 7047028745)) (node (lf 131407411962059) (lf 5903588682303826657288) (lf 131407411962059) (lf 131407411962059)) (node (lf 117656804573224) (lf 8781505954281794551846) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 1409359877) (lf 1026906483658653724) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 8043618185729653817398) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376054807) (lf 1080987064327864416) (lf 6376054807) (lf 6376054807)) (node (lf 16712130745) (lf 8560172030501967134728) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 1035913684658733084) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8633977048683239768122) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245099727) (lf 1103472078591655956) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195179) (lf 6051252713483388846100) (lf 3195179) (lf 3195179))) (node (node (lf 981886983818403978) (lf 116556688949288) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 35738356162593) (lf 1080987063388209216) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108013067185963174) (lf 1130500274633703462) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3514795) (lf 6789140497428692369440) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 1035922480751755308) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206375243971) (lf 8634103159368411021388) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317913796814) (lf 6051207670890045292552) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 1116991672963498036) (lf 7231979461982978293816) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 13221666949) (lf 7896026204447548293148) (lf 13221666949) (lf 13221666949)) (node (lf 132503030833297) (lf 1116992771199598646) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950549) (lf 1103458883646619656) (lf 16711950549) (lf 16711950549)) (node (lf 1040497) (lf 8191020978444014092300) (lf 1040497) (lf 1040497))) (node (node (lf 10182981059645083369476) (lf 981883680853491752) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 8855473085556978401338) (lf 35737953558581) (lf 35737953558581)) (node (lf 7181475939) (lf 1130504671606538262) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 8560117993903508357140) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186389) (lf 1117018059967332392) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530505183301) (lf 136347898544192) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 1103483075587145776) (lf 62129454227497) (lf 62129454227497)) (node (lf 3441003) (lf 8560172043696106668064) (lf 3441003) (lf 3441003))) (node (node (lf 56628540153895) (lf 963869282075672628) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 8855464092651374805076) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 7231817306008113594376) (lf 974931) (lf 974931)) (node (lf 1116994971498381370) (lf 8781695136252470034526) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 1155085) (lf 1053928081825726492) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 963870384271835190) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 1130504670667014152) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 6789122472035066576908) (lf 3547567) (lf 3547567))) (node (node (lf 1252047979033059346) (lf 1035927976698888232) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 34638576050203) (lf 1080973869248479296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339044) (lf 1130504671874973722) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227975) (lf 6789149499130388987926) (lf 3227975) (lf 3227975))) (node (node (lf 778273) (lf 819749694476828716) (lf 778273) (lf 778273)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915977) (lf 1130525565012131902) (lf 136904835915977) (lf 136904835915977)) (node (lf 3449251) (lf 7453367401470543560740) (lf 3449251) (lf 3449251))) (node (node (lf 31339370061863) (lf 918833288486420532) (lf 31339370061863) (lf 31339370061863)) (node (lf 7584096329) (lf 8486529212276024311894) (lf 7584096329) (lf 7584096329)) (node (lf 2056403) (lf 7010501413119470108680) (lf 2056403) (lf 2056403)) (lf 1117002668079775816)))) (node (node (node (node (lf 1204359) (lf 126453166358630) (lf 1204359) (lf 1204359)) (node (lf 1342104577746755618) (lf 8855473082258443518004) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1744981) (lf 1117012562812010586) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8560081958509419560968) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695883) (lf 9150566931048665137180) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 900822184887844922) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 1103473177566429196) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 8560117989505461846028) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1026930672914726952) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 981902372551442496) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 1130500274499485732) (lf 7986798631) (lf 7986798631)) (node (lf 3473749) (lf 7010483408616565243930) (lf 3473749) (lf 3473749))) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 13490495625) (lf 954875279644983372) (lf 13490495625) (lf 13490495625)) (node (lf 137454725906634) (lf 6493884492663606050824) (lf 137454725906634) (lf 137454725906634)) (node (lf 136348770959400) (lf 855780690384781354) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 2483134469) (lf 774704902110019612) (lf 2483134469) (lf 2483134469)) (node (lf 103365905588388) (lf 8633913996089433210934) (lf 103365905588388) (lf 103365905588388)) (node (lf 14967038103) (lf 1035953267077333092) (lf 14967038103) (lf 14967038103)) (node (lf 2056411) (lf 8781695088973470040072) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 1116978477951549468) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 918836587021303866) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269340878) (lf 1130507970007253012) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440941) (lf 7231844334202947633172) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236565) (lf 1117010363385823272) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1053967664244621376) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 1103489671985922086) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 8191102054232423186464) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 1080958477025542188) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 9150621000632472748108) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 6789077433839769534472) (lf 1974385) (lf 1974385)) (node (lf 1116992772475125814) (lf 7453367412465659838520) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 1368199) (lf 9150404801462079504412) (lf 1368199) (lf 1368199)) (node (lf 16107577488) (lf 9150485880549023481910) (lf 16107577488) (lf 16107577488)) (node (lf 2040021) (lf 1130485978969063432) (lf 2040021) (lf 2040021)) (node (lf 991329) (lf 7231799293808627335180) (lf 991329) (lf 991329))) (node (node (lf 99516339626131) (lf 1053941275965161512) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023607) (lf 9150639005135377612858) (lf 66524816023607) (lf 66524816023607)) (node (lf 15369789635) (lf 1103492969447112726) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 5903651740395191353366) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638221) (lf 126452293746728) (lf 103914654638221) (lf 103914654638221)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642313) (lf 1130525564072607792) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244399) (lf 8191102056431446442020) (lf 3244399) (lf 3244399))) (node (node (lf 1324114369164148775) (lf 1035926877187342388) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 120960038027460) (lf 1035944470984310868) (lf 120960038027460) (lf 120960038027460)) (node (lf 679987) (lf 6493974564656153624584) (lf 679987) (lf 679987)) (lf 125353654517824))) (node (node (node (lf 1207006484530044932) (lf 7822320292945868685340) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 31339638464533) (lf 981884782781349942) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066907) (lf 1130511267736879112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 6789140486433576091660) (lf 3227913) (lf 3227913))) (node (node (lf 10134659209) (lf 1116994970222805032) (lf 10134659209) (lf 10134659209)) (node (lf 1414162721943142426) (lf 963882476215304256) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474425541) (lf 1130525562596212762) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7231916392896497319958) (lf 3162443) (lf 3162443))) (node (node (lf 516119) (lf 837764092986343468) (lf 516119) (lf 516119)) (node (lf 8412670172896167501956) (lf 8634103157169387765832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136905372803273) (lf 1103503967650562116) (lf 136905372803273) (lf 136905372803273)) (node (lf 3219847) (lf 828753594659717158) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 8265105214304626065460) (lf 57728185999399) (lf 57728185999399)) (node (lf 184725470445640) (lf 9150639020528540401750) (lf 184725470445640) (lf 184725470445640)) (node (lf 1728691) (lf 6494001586253917896712) (lf 1728691) (lf 1728691)) (lf 963886877550231636)))) (node (node (node (node (lf 1335435) (lf 136348502573176) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9150666023434607001652) (lf 1417261) (lf 1417261)) (node (lf 186922681532436) (lf 9150612004428334268512) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577781975) (lf 8191183105831576469512) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 8634085118581622439964) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 981886979388473402) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1130507969470382092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 6051207677487115059220) (lf 3211559) (lf 3211559))) (node (node (lf 6107389979) (lf 1117002666804314152) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705591) (lf 1117010363385823296) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726957799) (lf 1103489671851704356) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490135) (lf 8560027925209495666714) (lf 3490135) (lf 3490135))) (node (node (lf 12013854883) (lf 963864886713696300) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 8634058123372137234508) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 5682263782215928414216) (lf 69826572574823) (lf 69826572574823)) (node (lf 1026915282369413164) (lf 1044942872669356074) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 9463472261) (lf 774704906270769180) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580074636) (lf 954863182198341686) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761493) (lf 8855491124144743727206) (lf 1761493) (lf 1761493)) (node (lf 2007261) (lf 6051198665889813790732) (lf 2007261) (lf 2007261))) (node (node (lf 12013723795) (lf 1116987273641295912) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 963872583295090746) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338081) (lf 1130488178931875862) (lf 6510338081) (lf 6510338081)) (node (lf 3211569) (lf 6789140490831622602772) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305635348) (lf 1026943867054456872) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 1053968763756265536) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1103509463195516966) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408231) (lf 7231916398394055458848) (lf 3408231) (lf 3408231))) (node (node (lf 125906229436549) (lf 8264961099116549947444) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058123378647646346) (lf 1117004866230616140) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161841) (lf 8191029983444245594120) (lf 7584161841) (lf 7584161841)) (node (lf 918836587893719098) (lf 8560289150480558047288) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 1188989886728839172) (lf 837755301054070812) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 3959873587) (lf 8855355989767643299894) (lf 3959873587) (lf 3959873587)) (node (lf 2040009) (lf 1130491476527284232) (lf 2040009) (lf 2040009)) (node (lf 794689) (lf 6051225687487578062860) (lf 794689) (lf 794689))) (node (node (lf 12147925125) (lf 837769590141796392) (lf 12147925125) (lf 12147925125)) (node (lf 66524279119913) (lf 1116994970625966138) (lf 66524279119913) (lf 66524279119913)) (node (lf 15504007331) (lf 1103512760656707606) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 8191048005539336503318) (lf 3473723) (lf 3473723))) (node (node (lf 8117288054694580748428) (lf 131949851967528) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 954873080621727816) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 1103489673193881656) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3482023) (lf 882795691481841700) (lf 3482023) (lf 3482023))) (node (node (lf 126455045701766) (lf 98964502741044) (lf 126455045701766) (lf 126455045701766)) (node (lf 120960037978252) (lf 9150566962934502342742) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007267) (lf 7453205256490795139080) (lf 2007267) (lf 2007267)) (lf 136348770959424))) (node (node (node (lf 112710479126669) (lf 8412634117704157593628) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387137825643986964) (lf 9150593966940080570422) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675162) (lf 1130525561388253192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 6789149493632830849036) (lf 3195149) (lf 3195149))) (node (node (lf 12416376969) (lf 116553870213160) (lf 12416376969) (lf 12416376969)) (node (lf 1126004373065261234) (lf 1035940071326974016) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099005867797004484) (lf 134700912164896) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375437) (lf 8191183113528157863958) (lf 3375437) (lf 3375437))) (node (node (lf 4362346525) (lf 954857684640202796) (lf 4362346525) (lf 4362346525)) (node (lf 179227241136200) (lf 8634112164368642523208) (lf 179227241136200) (lf 179227241136200)) (node (lf 1117024664621465800) (lf 1103512764146368586) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 774704907143184412) (lf 7010591501604692099110) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 57727649128485) (lf 963869284760207412) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 7453232278088559411208) (lf 2007253) (lf 2007253)) (lf 1117012563684425818))))))
set_option maxRecDepth 524288 in
private def p29925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59a354c9fb03961b642f885e5140204bc7f886d8825f27ec03586d90c7a177431b85f10c6a18e468e812f028a1aa450e828f05ca4232354c9fb1a3a40dc011905f0c6a206c31c8ad91956072c035909d0db217c42f28275192a26cc500825d0c7a17c42f282cd207a09e418b86cd05961d7c0e686a904760904053820f0136077c12b85351a2f16ac2e14c95a06e003c011905f043e070464a901d1a2d32ae4fd806b213a18f42ee86370be218d431c81a519563474097905f028a0a4c8428a1d035226ca655c64d213a06944fd806b0c7a177431b85f10c6a18e4655812f20be0514149907d035242144c4c9b30ca62622842c63d047941f631a906f943a194c4ec4cab9a3a1b644fd805919563fc617386350ca62d1a68ec6d913f6016465582e70c6a4232655c1cb210a045236dc7790db527ee36b89fa968b1c3c371868493f727ec65586d90be2179408580f905892c46050823104a127ee4fd811113f61b64672816d1a260aac67849fb81921b6484e863d0c7618d467789fb05b60b7c5a28161168e21bc22b80cb1621312603480a1046241ba5a2c5f10bca03f4500c6d7058927ee06485f10c7a1774147863513f6286c3268a1c93f718dc31a8a01143a112c22e89fb0966129c67b4a73863640f2334c72d0cd129ae3af86a88fb7003c01f816702611b6636c909321311b6631a86390db23fc43298aa68db318d436c8a4b0db218d431c825f14d62d140d283230fb60b34539907d13b129ce3ed863505d2423a3edccf10c6a1f6c31e85dd0c6e17c431c8d5d14e631241474b458db218f42ee85f1168a0a4c31b86350c720c8c3ed8cf11893034c06d8130968b29ac36c909d0bba17b431a863914e60c8c4ec8d5d1a3a0bac0d68b370a0215c43278b4494e7427431a82d905a2286c22e865114151c8e3bc872294d71b6431a8b488db342742ee85ed0c6a18e41918a6b1aba29cc12f82f50db21df4363865921460ba43298a1d04f206940d68c390a0215c462450a38c6a42863298c4aa12b197c6154a738c6a4252535c639064618dc31a82e105aa2a345478a730896117453584b3094e35ba84ec635213a256a84fccf10396334a84ec65312151c4e3bc8712928719444a1509b84ba09ea84bc25d05e9424e31a8639212e424c7f850998c6a18e455390978c6a425c18c831f1691425e31a8a8f0636292a84ac653151d312632e8c48a1270c7451b509184ba09e2847c64d168d42365a4908b8cb2312a843c06b0c6e18e4843508980d618dc31c802d005e327c65b9087816e05340984cf584be0c7c17a4ceb99d6161467a4c7f98fe316a34ec09d0d39421605b9036a107042c0b050779a1605ac66c503d84ba41f2689d077197e05a466146ad8eea1ab264dd03d137132566898c95193542060cb851503b11a863b486a09a27089c1118d12a0ff1da433b505d83e2417283ec279204e0bd283dc77d0db141e65a3864d169141de0b5817119c91afe35786bf049532561108c94a0eb145469d50738eee19fa838c64d15ad41362ec904d0e6141be0248086a0d71ddc3574acf823e2b3a830c22704951a76034803f010d19ae31e863b007e01040b246638d3a1a8c331866b0ce61bcc830805e99d31da43774c3f8c7218dc31a85bb187e301c567821504961af4331869d20d6047c674506d87c212e2835c19703a541a61638322a0cf0cf42178380839701ac0e550658cfe1afe3bb86be8d8719ac361506382e205d466e506180060df23acc05705520772346c7590d194146828869ca0bf051c82a505d805e016a82dc7750d39416631e823aa0af1dd437550558c7218dc829c06b025d41463ba8672a09f0b8c81946898eee1a22826c77d0ec140060369000836309dc01d81b0a08f19ac351474d8ef21d320e5c6390c6e411a0e1c1c30022072a825c2ab064541260cb81d0a08f02f40995045917e1934460504380ae06640ee504180ae06640ef503f8c9a40f632c898ca077004c81cc027038140de31c8637206b01ac09950338c720c8a36bc639064919be33786d6a04f409c36c419f833e06842fc503181e60b1a364c7790d9140be3008261051d40b60ce8028a0570c3406d902a8da71df4369502b8bf6098c174828ea05315dc2e150278efa1b1a812c5ff04c6038c147502387fa106a3b2c48b0c891c863b285d88d1f1a3c38ac76f0e2919c6338872108cd1b86394872f0dc14086388901f8efa1c8280ec0a704a1406e23485d90e4a1dbc3b250198e221c763be871c860718e418146cb8ede1b2a80bc3ff08d1405624583b107ad404e308831d054140461fd8418a01f003c012836ea01b066c804500b8d3a1dd435e43058c720c2c18250098c720c12803c09509691a2e3ac868aa00b0c24131828ca007025c04c8028833b066c0ce85f8a0030f841e04fff8b863ff61f2809a9ff702ec20a4ff989220f6a7fbc02506820d0c07582850bf13fd624883de9fe726341858aac9fe318d431c8ad89fdf014c05280669fdb014c1cc80669fd7029c12b4fe98dd61dd43844fe781a606d40144c7f98f6119463f4fe5837e06e40144fe389323f8618986449fbf12643224fdd8eda1cce3bc87329fb712443224fd9874211aa3bdc77d0ef53f5e062812c881317cc2f481dd0a5d101e203840900513f5612f831905e53f4e24f83ff08cd3f460e782d5041d) (ReplayFast.packedGroup 6 0x4bc053905f022e072c2f885e505961b6408c863b0dd6427c6398d6d1a6a327c6a48585021a35cc6ae829d04ae0f6c2e083c71ae207dc47146eb814e417c08b86d903961bac31d83db0f6205dc66c46eb8c6e18e40358133002e045c375809a84ab333c12a43c199920f02097cc05025e334e682811702d6427a603c119158f044c639412f980a072c2f885e5059604bc08b8ac70db11f6e02087da958f072c66947db80d618f431d86370c721f6a3d8c255158e0e8460387b099a741dc0bb8ac6980f0a7c69585851a8104be6028cd3014a014c08b863d025e094411e803f00ce301c3574ccf87421ec2664c29b053e34ca3d8c7b1147904be60281cb0be217941658cd3014a045c36c863b19ba095c58885c107b6330c69d8d0b1ac635f4097832d03ee2382661c255074205dc6648cc3199e0cb414c8a3c99bb044c669c11902da317a665c119021e31ca65fc02706e932566008653164530fe07880c6981b06640e24c078c6e116c22484b2980b3014603811918b633c40bb80fb197d301e6028cf102da3392602c173180a0464639817101f6334a602c17302d2341251bc0530086019a3d8c7b10636298a517c65110e922562b68066909303fc16547b18c6e18d431c8a37145e0e84514473f90920c7442d467f85de1ec43e8831d0f750f066648299199d04be69d82991ac5046636b81190c6e18d431c873f19e2427c0358133004a0f0408c873f213e2254097867f1a6a35242c28d7302f235bc1f290708cff046439f909f19e218dc31c806b026602dc65b9055026a22548448d5120ba19d43bb867f02d6341482f8c9f15b30f1c03a4ad58b760fca560c3e320e11cfe31b873f02321abc1f084b9086e2b0239fc73f023204bc60281cb15b12b1e56a8ce09583046431b817702da1abc66184c50969225608c812f0c6e18d431c8895158233c484f8d7300d604cc0128ac70b0a0f066b683c107c205e46b74ac79a922b0656086371fd22b1a602c119214d2b0644a8ac1039604640978ac707c22b660bb8ce119b22b562c28cca958304640978cf919d60f843574895823218f431d86370c721cfc678806b20aa04cc00b80b7112a046484f8cf121120f8c1f28d6d1ade0cf45604ac782321aba44acac701351cfe39f8119112a1aba563c0a1014e059a560c38d085e01741bd8a9fa0ae19ca39fc1190dd70f94357c17702f633740e58cf684ab3fc454f421b8ec61cfa08cc6d702322b042e38255071a086c31b86eb02e642bc6b984b9096a16ec561842b09761aba561c5bb15a92b0612a838d0232086c31b86350b6216d42e5856d0ad62db43268b6a84ab046410d86370c6a095436b85c70dd605cc8578d731a920f842dd8d6d0b0a3032375c6370c6a18e464a8d5915822b1c2ce8ac284ab095431c83e5215e2b6483142558232086c08b86370bda179431a86eb0b8e14cc0b981751ae62b542dd8d2f1aae351428a83e1180a161412a4ad58c6e18d460a8c0d0b42301a375c63907ca0c948574677897a0fda08cc6eb00ae086c31b86390cee05cc61f86d7014e42bc04d806900da1f1464f8d6d0232424a44ac38d0c6e12e425a842b09762b5233bc639064a19da3bcc33d214919de3bc86eb043618dc31a8639071a05cc61f90af1a9235cc1f08d6d067a161483a8ac10df604643b49093112a19dc64f8155196e3606017805c8ef30f9485746eb8c720c940b98d35215e086c31b90bf097212d43bc842b097635cc31b85ed0bca18d41c68d810a2a14cc3758c0b180a1dd42ce90bca17f086c1f283e11ae635b428a833d216e41d4859c6ed0df31ddc37c43bd80da0ef26c0c38d1b0142c6127809aa0eb42946a44d8186f60dfc19b833d159a41d46c050af82e605d46b750718c6a42fa10dc6372166086c7f4c4b51a27111425c4c3f822e18e40b48d131a0a2b6615c832895ab18d42d885b50b6e1abe28486ae959b18dc31a8aaf80da0f02357c37f1fd20fda10dc17321660f946b983e10c6a18e4858821b0b8e1b5c6b68d510b0a16ec08f8ad484ab354c69d907503e230fa10dc17321660f84857811f02e642cc1f28d7321620e3404a86350c72161456c8aaf04362b342cf8ad50b8615dc838421b8c7218d41c68aaf0bda17942848529216e15b437682550eee087c357821aa16305cc8585093805a0cf41e380750d0219fc3b487770dde1c2c84950c780ae026a862c39107e1430e04a8250a18312ec1fb50bf8b6216d429085caa12718dc1c6837b21260fc285ec70907ed42ae855837c9ae71b5c6b950bb8b6e0fca85cc02d00ed42de19e90b5871a0df2859c1750c7205cc1928d6ea1631b5c6a450af8c720c946b650ad813e026a855c00300b942a6018805ca14f04bc6758cf8a14b16141d3507da0fe1c323bcc6350b6216d42f685e520f91d8e3bc87630bb1237e18d88de9fe318dc31c8ff106320c745634a9f8c6e18e45218b27063e2a7a851c1eb213b00c402d5099a0fe1b02849c42b097612ca847c38d00660172846cd6d0536358a842c4bf07ed41f62e0852e9fe318dc31c8a77063628ba68ec21f04a11ba63b486e88deb1b8c37a4cab8b82095a64acd4505de354250ec0a104a11d660cc8758940301cc4fdc05d136741fc34046a9814e40dc00b8023039601ac2f885e50dae0b2c0ef809b1a2e095a097c12f0c9a1aa240dd037016e)) (q (ReplayFast.packedGroup 6 0x43ee050808aa1f312640428166a1ef133427750f587f6106a879c73309dd43c606d828ea1df123c32250ed8c3a15c431950eb881611fa874c0b70255439e27690e58e6a1d3a1bbc6370c890db61b6801306ed438e02583d121c30cfc1b750df8ae2422286ec6d104f1436e2b884fea1b3098c80450d78e261ccc27685d3083143560dd8292a1a715cc27f50d181e6188c21d50cf8e2a1062866c5f30a0213fc028834106dd432e1308290a1931d2c35a50bf86ce141285ec4d50b2142b624583b108f9429e24690a5824e11fa851c4d90051427e26c84d70051424e18586448317062c04d508d8d2205060658140a1131354280508784ba0bda83bc4cf0b1941d61fe846aa0cf01a48565063801e070282fc64307ad417624584828437086c28c502580960222794c3bd155e0cfc7fa4edf9dbe05c48124edf9dbe3b740bc8f289dbf05dc0b9817b1dbd40960ba81731e0d403683986eca00b0cf41c78ff786fa3fc654f805e80e704f40394fef8c0217f40e34fed89b616427f4c49302cd3f9e019838906fa3f5e54f805c9afb00fc04444af895e102c23e4d71817a04aa23bc47718c935be2dc850d0b4535b606182630255358e0528d5d808a3fb26acc4fd072a0dc26abc40b090e12ac23e4d53886e03d26a8c039079601da6a6c12b20a6031423e4d4980860e6c03346bf8442065435f46698cd2074a354c4e30d51351624b86449a8308cc3224d3ba0d6087269ac49107ad34be1c7850f00c241440e94d2b85920dba685c7211a0b1c942334cf987fa119a67bc193214641440e84cf184c20a32195c32b045133ae01683910796339602e89b300e9338626a84fe99a70c94193830d19a5337602a809a99b30c9c669c2692011333e26d859699970ce41bd4cc98b52026a661c05106dd1a5e8398696996f00ec13b80cc993f0b241b94c8787ca16ca641c2bd056a17e263fc4d50b2d31ee12e82f298ef0f2c03a4c73804e071a637c5fb0c891df680681c08eef0f0c1f947758cda1b1a3b7c33906f91afe35f82188ed3012404f82350ecf055c043476189fa0dca38fc71f0bb11d7e17683208ebb41fc031415982ae056432242c986860d042fc42c1858217ac164475b809e3fda3aac0df1fcd1d1e08c8c7e8e431dbc39047358ede1cd2333c7690ccd1cbe3b487468cc31dd433046f78eea1d52372c7750ded1b4637286d08d771b9435d46ab8dca1aaa349c6e50d251ca639787288e3f1cbc38f47198e5e1c62382c72f0e091a4639786908ea31d7c3a847418ebe1d02381c75f0e051cde3af87368cdb1df4336474b8efa1d2a39ec77d0e791b8e371875c8e931b8c3a4470f8dc61c3a396c72d0eb519963bb86648d371ddc34d45d98ece1762336c7610bb1002633680088ccf199c00446658cca0022330c661001131ae1849024877301b41dc408f80d2023a045c069011514062fe85008523180414842938c020a4a0eec05703b90eee03683ba877f01b41df45938c6a164a0f0c05703c1077e02b81de83c7015c0f143018c720c0223fc63708fd165e31a8596890318dc24044838c6e120a23ec63708f903d602a80f4811301a4044408780d2021a046c069011913fe2fe84fe8a0f17f428345038bfa140a282c5fd0a0910a62ff84288b2b18d42ca45918c6a1642033c05300cd0a3e300828e852b180414a428d8c020a32319c5fb0c650c1e31c830685ff18e417f4c6580d63f5a096c06b025904ae035812a826301ac09844858c6e121262fc39f02651abe0b986ae98b718048024c5780863fba629c119190d301e08c8c7a980b046463b4ac7823231ba474c11918d5225608c8c648fb7046462f47b18232315a37ec11918a51bbe08c8c5a8db3046463946b98232320a354c4e100511a8e848822b06571b340afc75f0d7105760af864302b9095625a84b70816120a0f2c6e30df90516192812e82671b5c097c1190c7a17742f885e50c72301408b81cb025e1ec416286d9026631ec6b68d531ac633648468053065628940a28d4d042a225411d8237210e00fc04e8199051e078403388e1038e08242b48d7c828b17c42f28c0503961ec4162812f026633646a98d6d1ac60cac3548d3a8267301408b85f10bca072c3d882c50db204bc03581190c6e18e4351905f20aa04cc09a81450046005c12a909f18e6354464f8cb7014600d43ed8d490b0a088c6b980730d02026c0f2876907ca142437790671add1f6e12a8d350f6209546ae812f1aa207bc6028117213e0a7431b86a320be17c42f281cb058a1b643ed88e90742238a44ac63912de25b418d897484ab30140e587b10be2179416282550c6e18e403581330783005c44a4255980a045c2f885e503961ec416286d90d46417c31d83c107b60952351cc050d46334a354c29d03de2382351cc050f621a8c35481170be217940e582c50db2330c81b8053112b008c0ee47db8c760f6a354cc050fb6014c035863d0c7618dc31c9055026602dc0b3809d00ce0e5c1eb46a382321aa2334c0090cd21a8a354c6a918e51ec608c8ac7180a044c354c1cb0232301a097c12f00ae30140e5806b023218dc31c87b1014e332c0998023001e07740ef86a904ae2254603c17718ad1ec60978057180a072c2f885e51992301c3d84cc9825e015c60281cb0be2179466e87b1858a077401190368dd713ac5f1412f980a) (ReplayFast.packedGroup 6 0x2662f9207071a1e9c3fc81330706478408880ad00a6006c005880708a247941b783db02d6377c8e88009067a1d846a083791ba6375c01d819303ce19a2004c3830036002c1b783c3015a02640298ddf23a20cf43b08dd30076064c00486f503ca44bc1c083a51bca14242c185b48ff31fe400583830f4e006c1b78451100d1fe63d383d1079e0e34903811118be0324029801702d605e40b88de11b8611e48f8816702591fde23c812c8f57070428247a7871a481c088816b23f91e161c28dfc8f07024c8ef86450aca0944189830f0f4e1eac065878306f21e123d5c7f706f21fe23d3c7a706f21eaa906c4150bf1482e2f485f70595481e02a8053071a36dc0bc9207071a014c70f84c5100d482624583daa40f317c064805500a60452902c23304a1480e0498250a40304f403a4665832e19920a4c01702920be409551e58036002c24791e4a3ff17cc21451fd80a637761c28ddc9c5f0e147174e15870a38528fdc3851c3547e602a8053070a36ea8fbc22700ed367626984fe98bf317c0858d9c9a83024c6a08250a3eb04440b351f3842a3f528f8c017206a47be186812ca3db1c6c3688280a3d70e346d44c5f98be0e34029805502f236da8f4c28123cf455427a4cf783d633da8f2c49106dd478e1e483a2a3c3006c00585ff0bfa0dca62fc38d1b3a014c62f810b1c3d477e049825698bf3674403838d00a613140858dd900a601540b58db6980f317c6034d9d871a36726d0c45106dd36760298da91b3a04446d04d9d80a601540b58d9ca373134c28045318c0246e2296c5310bce14b28eec16b1c711d8600d800b0ec1476e1ea8d40a3b30ec42c851d7810a0f7a859d0b30745475619e83a29fef06b48484d9f9b1e36846c481391b3d363e7fb8d8f0276370a7fbc13d026e3632000c00700023fda8e9c05500a60e2c6e051d180a60e2c6f151cf889612da8dfc30d237d47361e18374a397133427651c98e1e471e1f8865b07e547161c6838b1c69470e38c90109fcf0ce47f350f7a2e643da84cd09904953f3e12d81ad099a43dc30a904c9f273f3c7c8850d1f253f3e28785151f9d201e8e188070cbe1f828e1c6510ca61f528e0c61d0c6543e618990f8a37f12340938160a37b07cc6f551bb861219128dcc3111fbd3cde79b8de103f23d428dbc48d0c8946d675a909aa03310c480c8418a36707c40f58f60a363015c8d7c4d30a5d1ee632087b8a35b198c0e951ab8be617dc0d1430184d20c2c18051a9812a16d28d3c3d1234b0cfc1dc51a3814e4686262818ea33f067c0ee519d861a3f7a8cdc3470bf112be24583ab095d466604e8066829f053c874519787c6163c1a383baa32b062c8c251938ea21c9a8c8c74b0d8d463e1cf858689d31b1c368866d0ee613a4315518d80ae077c00f809aa037097c08d901a8807100c8c5c6230bf146261a8841f0e2e1c6c39b86d109e6175413e518786a23fbe26784ec8b9f173c2e88feea30b124c26450fd85c643f28c1c34f0aa213b28b3c4d322cd1c163828738a1c3140427f805121c1439e26790e70b0d460613380d9052545fe1898085047545f61ac8365005145ee0d58243045945e6025808e999f01b46675177902a150c3cb5175899e13bc8b9d0dd0e7545c6064827ca2df18642b78632a2db01a48b5c1bb04791f163e987c4a2d33e6c74b82231f4d1c76388871d0861459e2b484fe9e0f06ac27a4e57878e0f1472b48098c3218ca400cfb11e0e0a747c547fd90021ff425388089003127c2518800a2cb007c0ee5163892245328b0c35322bf17648aec7190831456e24c83daa2b3169c2e24ea99d663aa409c8e46a28b4514367515789de455639b86cca2a7096c13d51519d5e04e471f4e8f844a0884747514f812e01b40359143096e12027b1ce7904463d8a3d4c7a9035206bc3c847a98f1206ac3d4514d80da01a41ed514b8356451e26784eea273195c3268808a26f133c10a8588a26b0e8423347d380da01ac24487d29fdf106c13d8eb58da21c6a3e9c40509050c86190801d0fa603d2732c51b0bf11f4e22587bb8fbe194c41047b99fde08f236fc7510dbd1ece39b84ec8f0306ac87b432186421eec8a387b906361eca190d1350f020c8489a87bb003a03d4036806b1cca1f4c205843709093aae73891389ccb007407a811b088a01a40358e650122063c78b813d01f23aaa738d1371d6a04ec73847d38cb21f4a8a4c6db0da9451e18c831f0fc544e689c8f16a28b1c6420d47818cb21e028a1c06d00d645062058482a27f00b402e89b3217144f632c864d0fc544ee3ef865f100944d6034806b01f203f40ae47cd8caa1f323ddd1350f7544e6755813d1cc944de09b81391c9144d632987d0a267012c0455131898a12da897c33d0a2a0e02896c51506fd44ae1058f7d1f0d449e053809a9efb449c70b81f51ef944a674b80351d9d449e10481ef040e380a88fc655223d449689091250c9e194c5a55125989a19745a7512397b6194c58951218caa193488fc6591699429620590a4a23b133c279511b813644660359008a22f0f1c1e28e4aa22b0e347f8837e95b300b456c46e38dc61aca889c0c3206944460288028a21f1374886c6210bf1442e04a85b0a213020411d5107832a088410c51058a1a0df2881c09503be004403351018b76093287fc0bd01e943f61308311051d))) (q (q (ReplayFast.packedGroup 6 0xf3438086ff0e6a1d2c95e52c392d6194c4b149ef93de194c4e552c193aa194c50a52bf80e20f328fec65723f94af627692bba546161a95cc5e10c892f663268bd8913f194444f52b79152194444d4ba9975219445dd52b58da209fa958d2b30ca229749588992a567266453192b1835e096c13f52af87c6026a956cba50ca22eca954c25124691eae1a3833f0f554a2628285010ae60dba86dc04901113366185863921b631bc2398cd9060544261348326a1b74844884907921b64a22900c65724014a269349263251217f495480cb25574a6491cc65924714aa69559295255a194c59d8353255206b448752ad987a0d4c95481ad12c14aae32c864d160a2cf41a992a7255336d4952c7390e761b4438c92a504fd4a9e0d68910a54b175c20e52a38b3214d42e152a18e32107a94fc60916411c166da870507994a76329922315014a6e168890e985330a490bc657242d4a6645b92978ca621ca94acb030ca62efa949c501232e170a948c2dd05be242a947c2df11f94a3626985650a014a2e17088c8a513121c8495287882604a423f52438ad6490a942c353202149ce30f8528a44b18e4134910ea1b71234093922487a70f4c2fe909309220f3c93485711b3a170c395c3e30b690f4e88490db06161cac1e9823d1fc24a0a395d109061618e41cf8c6f2126498c934921124e2178c1828117247641d41a5872b08b60f7c349806f028249cc3298659116d49ce435835110c1436e18582ff0bc617d4849849107a60f3c934823d21b649ca884c30b0c7201b41d5848b18de44249345283825a3362939c2ff060609bc93981c6a5032c9c7e98b20a4ff04b418251098616132484985e30bb60bfc884805500ae0c9c93ec111058d442685891090135424e31c9092a4f715742a2894aa4f3129c23352778e6a447293ac025155d49ce007812ca4b3126418986390c8a17f42fd8085073e49649348f2923ae170c1d4834b072a0dcc0278165022e48ec938d26f0ca61934592526f964e196460b46e18dc20bda936cbcd08ba484684586532421422e58a865917b52f2e90a8bca941b2884506864f14212886328865b144130b6845865d0cb2197c616508ba116195c32a8b2ea1172d2c32d8b30a0f341e4329908aa4d349a4935c6570cb219345995269a4ca194c933c65f186149965a78651166130a65a3865f1851498e931912b8cb244aa931ca230ca62772930c75120ed497e00981c6a4bb0d7c8eb40998036026292dc40d005149661f18aaf067e475a92bc4990626495631c91f8813302645575253883a494638c8738a49f0d1c19f84fea49b0d7c8b3524b817a04b2924c76d0d921c4c13d85d70835491e2b384d3248536762b38d9ca48b18c46ec52438c3214a2920c6cb050148fe16d82cf11e53e9679e84bf1f492e062ce85a1170148f60148271081f103c2fc523b87fa41d4810841897cb129c5f252398c9a21d291bc2db05ba256291ac3e30b8d48ce2fd9124a46348c4329865f184148c659e922f8ca22ca2903c6530cb22b7a843d1f7240e194c5085027a10e409c8484bcda45e194c32f8bcca45f2c2c3288b14a45b27d432989cc8b1b1c843a7858c985f48b432e865f185d48b691686510c9e2cba916cb4d0cb62cca915cb210ca22c62914d2071422194c4e94b8786a240425adcb5b170d488691090958ca64252910d2211659489e1af8504a44b11fc2f086372125488e1679152a44319445a4521f86d248760de8504a4370da41ef52199592194c55052178cb22cb2617cc2f0ca62cba347c397022904fe065841f0d1e04fa8f6d1ed083d485632f9213962a48463268b12a41f193459e52078cbe19444ef52058b8e172c2b285b49b07343425f8d8297972f2c3268bcca403193445151fd8c9a28428fcc5fd0c8947de4ee912b8c9a277a7b1c059225535660288d589a5f07e46974e8f9d1e3d8a8f8c5f5060d00de01b91f6a36707d48d944038bfe100a039c03500e528060168a00a3a712348e950f1862243c28f2c0352401475e24c91d6a14b1234852512f84c644ba8f0c51d0ec145b6187916ca1fb036c87e5199807e46628efc5151bad474e0938480a3a3049c23f91ad8bee4022897c30905fd1e0629e87809fc3008c00781c69bcb02849024767813e1d9a0eac19903c1000600081d49bbf17d42974dd7800246b20ecc19703b1370e02680ea9b6b0d4c88e45578c2618243078c448a9b15342ab4b7f96b62e142cd8b8a96b7167c2ce8b7e93c71884269852890f3278c5ad80cb10f136c62ab8b7b0ab2245a2abc55b0aae253a6bec09d1af936be2438c5f880a11fa421c5f9059220e626f802886770cec1e283a2906b0f8423c84b4905f0ba4319478f8f1e20bc41a81ad107120be0d481ab10851e3e411882f035e20923c1c4931fc11d862f385df0bda17cc34cc19f03bd1a560258086801714540e94009900e00241c692071b86317c8e9838323ca478425d805500a61ec400d800b022211442228dad06e60dbc3b084e7078636bc34a87831b691a56029805500ae36c40c981e70f1e014c02a80571b62079c0c9803b0126002c33e86950d321c2490081b307ea362c10f8247010e04d40c2478fa0b6074c1bc878e9b870e348fc4d41892a10a23fcc5e10bb610ea3d3c147011119a61fe84188013481c1c6800900a6015c088816b1ba9) (ReplayFast.packedGroup 6 0x4fc2459287028217f41d6839f245249a49108645019615c441f85d90ca21f54435840b0c3643ac31982fb059a17e426c84d300522cac1b489ef0a0e1d3c0d2924090d719449348571245618a41fd860f148a106c12d87110e3619b4368886a8bb320fc93492290196112c9348571245618a41fd90f514a21c6c38c825b0c2e1b442ec886b84fe210626581a50a0120fe93492290896194c32f80cb17da18a41fd914525391a468a291528c530b9c8764141827e122c66c8629028230e44359239107e1a444204c39827e122c3148141145e1964329845d116d28be60f8a2f10d1307e329865f11451a460d7886f073e133c34887310e96161c2cc85c310e621d42b589ef10d91b2e26785350ad613bc44e87310e9627ba348c4cf223a13bc1a5853507be170c2e5806f0b3209042c390c9045918a631489710d222d1c22e92208d23425422e90788c53336409f8b370196122c1cf86290d96307c3488c39035e3b54264817d1766107c20d834b07f2175c1ef847f04fe01bc8464ed581960e7c76a8ec304fe096c528865114893b56065848b1d811a46329865f1daa06bc8b984c902fa1a44167845d152945ce32f8653099e032c934929d0d9a1cdc3a8911d0b0e0d442cc902916e53b5606589751372269c91184590d9e264438c8351083d307e26780cb073e307c61c81af1d82187476886cd0e6e1d4495d84ee9d87133c36687510b0e166439b911d06a23b0c32889ef1656266c5734ed1850209fc16685d70c6614d420d925109dd3b0e36686cf0e6e1c6488e90f506a248ac2238af29d8349a4264817d1766107c20d835107f62bc42208b1e97671c5c38d87370d262ecc88e469181960a048f686cf06961a441ef806f028530e631c82ed131631bc7f9865108ba260a60fc39f0ca6197c60f81af1872117473ec1af099e252416d82810d9a1cdc3a8911d0f02161c1a88c270b32266c5b94c398ca649a461c82db12c130e68c4845b1721307e4dc89a708b223044c882db035a4622365c6cb167a194459d845d16511b2e329923108ba30f2314c0cb0cb2193459e84cf0c9a1964313848b075626340d78c1f0d961cd4140862909dd307e267806d073e1d3c2c3859924d21f8426491270b8d2f4e2b586329767050c1a5806f07bd2eae2b58ba985ce18ca5cbc551230d2cde931845d2451266e2b685c29117096c16782789107096c16781af04f1219626787370ea24af2324c5990b0d04fe383813f0c92222c32988648c9304fc66c86490f560eec1f186ff2421192609f922d0c92220a4c4c5990b8d22a6024808e8c93194c3838cd90c7248445e6897f25522bd45868487077601c40d78c6f004e004c1a2808f039211fc73e82f90c9239e2441c13f19b2218c9168707172e2f6c4cd8bd300e206bc5e98b97179a4aa41dd802700260cfc04781c91cf60d3c22c8b5e90c7189c9084647814a094209fc707027e191c423c8b30ca621ba323ccd925863364383813f108e262441f839f10c6220c329886b099e06bc1a992a91b6a0eec398802700260cfc3a581c91ee2191c2c3488390c622dc4548875035e0d4c32f8db511461ce422187192022224a431c8830ca6218a41fc83f0ca620da4c4c707247125f616991731b69211e423865310811c1e2468141861a474209fccd9027e05043d583bb07c61bfc83c414199b204fc83780cb026a0e7c4b88707131201c44be865324422cdc2438353028125f661c83530282121c910470799b22ea44be8baf1776121c3834b59868a466a4b8c62720f104fe66c92c3027d1bfe2b885c286631594946852d13c6410a09fc6ff019633641cf92c5027e0cc432889710c86121c239830320120c5c12c85eb0bea09a45ac80710e0a307c53c8611175609ec36686c70ea21b4c4f782a1183207342b5852e97570b4449f4b598ca22eac9568a5d2562133c0d786110d9a1b1c336873707f644745cc8351088e2d424b8ccd90dfe0cc4329813f073e4b14065813512e201c43828141069a48c459d845915d125c63298afd0e0f06bc9438cd90c724a549548c6f0776009c009834501d6072423f8ec505f219247604331827e0e7c66c86ff258a032c1988643090e11cc804825904d21c1c038870518422a144b8827b0d9e1a44260814292e30b444a84707977e2ecc95981af0d9a1b3c39b8719223a43d41a88b9d088e2d62198c13f073e336437f92c5019604d4943833100e21c140a08c3d069a2df422c923086632efc5d981af160a4aa432f83bb175a009c009833f01d60724761835108b22d6209fccd90dfe032c4be813f0c86121c239900904b209a41988651134625c4383827b0d9a1cdc6da8999835a22f2383c2d111790cc64d5897506a60cc4380c27b25421b3a198c2d1118104fe66c86ff073e4b144be80cb026a04fc329898506a6194c9438cd90c72262c9548c6f0776004c1a2833f01d611fc76a82f90c923b4209fd28719b225f406581350c7226e44d58c6f06a6263495483bb00260d1419f80eb08fe045c17c8ed1066204fa0a0c0cb079a1c0438387150d2610740a083f9022e11fa4bec9990ca625f2962c6590c9a40fc5828071167a1c160d783530e09423608b908d0d9d1bfe66c86ff25871eac960d2a907751eae01380130f554aa604a92a893df13442d085868dff33641cf92c1099e27bc1a992c300e2)) (q (ReplayFast.packedGroup 6 0xd4c91d811720111df692884f48e9f0d4c3a74727a4d24b2c73e8fdd061a18e49108bcd18de123464a83fd259e0e8422f877d022e3f643938751247630bc1a5925913ca27ba3bed02b185e15c41868c390ef94b3e57d865317594b361678904a59739f4934865f0ca22c141f4845f15e54b2627f805103814b1e30992c587f6457a95ec095096d4aee2068fe4a56f0f9425852b387c20ef2958c40d0bf14a0680f92809127096c0d48892a55b45f427f50838bd618ca762c11121051df6762877d0a0122f69568983049222f2956c247048a2412950c1990a5d4a761938302a5370f841dd5297869a40423bec0510ef91c0e3818716a5070e8491d528187fa3f6293cc011004e0dba886c5fd09a6443292ccbad069a2dca461c8c305ae0b6446248c391860b844dd521b8932020c90d5257a4aa45168a282cf2535495616e82df05a62382921c2dd05be23fa91bc2dd05b6251a902c3e1096d474613782fea33b18143058607151546564ef82e111b94576035830284df09bc1388028a28b23c416d8a4ea147197452250298bfa18e413784d90bf13f7624b830d24a93f4e12c82789ee3159c4044ed189462c5a762cc3909fd39f62fe886499b30ffc93c4c1f867e0efa60dc047010d2ff691b8b4696d3026422b8b6893df194c4f78b2a933306bc4cc4beb921e197c4a34be78c42137c2fc4bc3808e02840434bbb894e12845f54baf85c223325cfc269250602dc8044b77a03e4a025b4c4bd01312d7e2fa82fe96a70b7416f8910941711545c849eb9fba18aa4f2c4d30aca13fa48dc2e1001121f6582807113191c1630f85f88283050488e44bd88a249a209fc489080a01440268428813312f443e8099027e18e43828bcc897b246c43e85fb097a424a48dc13f077a21f41df834707c6490c04c844b16be246c3298bd706f22f0a48dcb0f06f22c1a44fc5fb0c7209a430e85f8913317ac297487d81324842423c269060d1d3e3a78fee8ea70fec1a891870e9f457439c472986a6336238ac3fb17bd1b2e0d781ad11710f4e1a9923a8287054c11e4099827e1b2c1e986390e0a1b2c1e985fb0132050c8498493108d1b2e1e9813f0d963b4473e8ec507791b2e09f809907a617ec0a187150d96227c43286928d9717ec4598865077a0f8c2e185770d951c5609f809907a617ec84984bd077a0efc04a83e3004e004c19f85c3038e15dc03386cb0e2a1ca43a7875310fa129c250844b17cd21f67b88e2d035a0e3448d475386a60d445a9474f98362ebc1f48b768e53282c4f583e913c91c565fe8b9f07d22da2365cc2b17760fa45c543d3a0f2026609f8639013217ec1e986cb0922424c38246cb827e0f4c04c85fb0c720efc01287050616424c249909487a702642fd8143027e0e7c851886507a6307c76892b7099e1b2c2cc85870e9e1d4c38a872910fa1944434489385a209e243ec8a3113221f47e9844711251b2e95b84cf0b8640a429a878f09de1ce438c887d0ca21b2a43ec89910fa435e1fe83510831428e04c85fb027e0ef41df83e3004e004c37f81c725520c2c849849b047a054c7604ed18f562abc762c3e30dfd219631c919c897b12641e94099827e026425e813f1d8a49a204cc143027e21949348ed10922132495480989da349a41df802700260cfc0e492632146435c3298639252e262c94a8ed11675435e31c8bbf187a26e476888b6a14719643268639255626345828b3d1da30c342498353035e347c3224865828604fc1cf927107fa4aac92c8ed1252a219481fcc3d0ca62cea768c64d0cb22cf44328b049d8b17f418590930926124494e4099813201b45578f290026027c8ca80869d8701441b94ec199a60c0a73ed25707a52ece1a990d690cb0d4c43287170831050e9508143027e18e483c92210e0b4aa48a283bc82874a8409f8143097b1eac9548aae828747449508143240a032c09f8639073e12f432986510e0a12445d980cb1676262c0d78ec08e0b48c49348983099e06bc761827f1da2096c30e8a44897b47449508143240a04fc31c8135073e1c149548aaf004e009400981c901d6451425e4bb3a146132225ec0cb24622ecc0d78ec5097a39f45994bb3931a197c4d34705819649c49348c3d13720ff424881af099205f45d9841a8d274aa41de4143a40a04fc31392a10e0a032c938926907fa1244264817d08361c6c349814300de4aa479447058cb219340658135073e0ef41df8095004e009400987ab011a0724075903f160a01c43828e3f03522542950c135027e0c2c1e9929d877e009484a50a389224aa46378aaf21463ca2941c269248304b4804522d85ba241a902c135027e18e48e883d324c648a48a2d2a92289474609a813f077a0efc01292a923370c2c84a51898bb6177c294517387c6170a8a2caaf1e5212442648c6f2147004c3b35095825a4a0c1814b5f979a484422c8b5f0ca62b8a846d239116d3b561fd866c99b3032c952911c91831964582486b835a230241fc3fb22891c1e283850106d2428a09fc13f24d9176612d827882834554140413f827e122c1d58cd9028217643839239145e132441f886b253130e62fa90088bb304fc24581410756336403685d9099220fc4358c391daa19343ee809a9dab1f8404d4c398cb2194c40f809a90d715c412885ca907f029c90247d58c420b1a2ecc06d0c72) (ReplayFast.packedGroup 6 0xf448998093012a4c5c56691a7208a100c7605045880a44cc04f8095092e4c7c17581e3263a11fc2289044a63b125c98e5045a33212dc21b9044a63f44cc04a8093009601a4201d181080611442028497096e11fc98ec1510c894c6e132826700514c5e188835d262d46061359180935f26bc2e35319a352171a4d7c377135e012c2fe91a90116126493481330c8a1d9c26492f787ca16d2822c91d0fe241124d7c4f70b2d267e329898a932326444cf8379135d1fc63f892f680fb01f42c9518184da00a248dc31d063e23d21bbc085062617f448d918121c60cfc24b8377077d2ebe16e8baea62f039c5985315839e3dfa989caab063e293a988c32505852f7e2518bdea61304cc3225195824a120a8c0c313233217f460393069663460414982650051283e5988a0e9fab2acc7ea8a5892370c4c2fe93088fe307f40f38df88f33207c3f8879912361f825a9d19516a6258416d8b4e9f4f38847d381f11f0d4c3e4888b430a922bca986c65112094c2e81a8164a61318d4983c645260b124c93449f393e62c4a981cb91069a2f6a980caf3160a0d3458a50318c4640c297fc08522b54bf606d8294a5f717dc1614a2d86360c7451652f79ef246cc7094a3f95360c7c51f49f3925a0b6c4f952f1863a0c6c51c4f7d9efa083410481f71bed4ba605c80bb0bf14b9631a8644a14b42947bc81f91c2546568ca8a22a53b18745d4523f891a11f28c1c8dd247e24427efc25d04b628c203ec31309aa17f431a859707c601f427f833f1fbe46dc1dc4fdf862618d47ef407d8626460c11b85c100f9460e8c184fd253a3674934529da30613542cb83e30b6648de2b89268966348dc59882df1209283e50788d105c2274a612c947039e309292ac41308fd479e4ae82db169545163038bf495bb193456e407d862608f411b807d04ad42960f9820b1bf13b06461914482a70c4c0a981271d81054e73e84d50b26165c1f183130bfa0ee419f834509fe42948f385c1212608ec0a9929ca3cf30bc8c1c5fd22c30c4c31a911aa28b45144e289dd05aa236a88dc4930c89429600d83130c6a09a488785b32236170403e823a91874954461502b9ff23ca41d4900099b3479c13c4af9871a36ea538c4cf230527be3068bf29377293c4c0c653152925f60d781ad117d2476776816b1e5d1fb62a885530a96247203fc07f08a21c9a004c0090fd924c63b6862a85a70fec498407f80fe189c83c89ef04d2098c2f1825900fe133c974865910ca4bdc4dd897d07fa0b4c4b78a3d035e29c24bec98114862be40d7897c937727444dd89cb07fa182c8b049ef80fe189c83c807f0cb201fc4f7864d131927be972807f25d2336481587270c4e124c186864d24e2498c4f781af214e0d2c1a883d715e62da4978906c99b319643008865061a33644f7c6270c9a49c44f78b0499b31c9c852864d16422c141fd8cd90e9d4ba6431807e85a7133c16952e5a24201fa58bc5531219220e1fe83fb162d01fe03f92e91105448e1a992e49107178c432826904c64bdc8919263110649c497c81af214e26c61a99294910726c45dc8c0f151a2d1c1a98882a5ef09a418681272539220e44192ed9d6a19a296ccb8f0ca62bba03fc07f25b241e403f92f725b24bec39390a5061a4bb493889ef0ca62c0a97dc07f25b24842852c4ab21490fd65a283f4a5ef01fc96c907925ee4be64c5865313714bde81592110c7214c49389263035e4bc4853835125eb2e44979c65315e1429e8538668a5e3110439352ef8726318296cc4430e4d01fe03f92e925b14bb660b89ef177d4b661869211205649c483c89ef25292dde0d5896080ff4ba483c830d22321c9c249863925b24494298902b25de01fc93892df24c6194c3ee898b163e06bc2539009022e051c23484c90e4a3ffc39a8b768c23183c3088a6ca5b318e44dc8bf917b60fec2988a23035e4bb45c8835125b14bbe7fc8b6907c23ca2976c45b0e4d4bae04a84b8a5d31c9c18684930c7231ba973c65d18294b961a88b56a5c70d442aa8f06a5c3470c36752df87fa0ffc5e05193a3263f6296ec61f0bf220e626e883885a7182c16952cf97ce00a2940c05106e2488601381c4a0570c3409390089dab2c9416d893a99b3154c4884bd39daa1cc2393c72724d12dde29a914694e30d4c6da92510cd113a6940873085a7096c169866d22be13a43b5827909d618aa508c61917a521ae0d7886a8eeb49446da47278e4e48c422585fb061a18e46a2902b19b22ddc1868a7124422f349678c9507fa0e843ba826913dd1dd62679229192a1dd43298b19148a129c50847758eea2cca5a8c35306a22d4296cc419214f494488e4b778bf60c3431c8d450cbe194466c8bcd14e240ac5938b0513be48844c683e906a60e8426781af15e613cc2238b770e6119c633887309a0b0e847b74cd9861a18e496c4a718896429a508d2dd1a09269e1d08cd88eeb30044d384cf15022fb43ba8a10911729c418e8c008eeb06bc12d83ff0c2e1dd444552dd84b6185c390486b90d625aa96dc53510114b6624c8c6e975718645d552058c3a0b945e94ed189423b428d6c4cf0b11429e093830d235a123409390a7240a120a96bc22b25ab1aec39d52d3911645548a352d1839e1462965c3e316b22aba92cd1930b0d48ee01384149fbb10749288fee987306bc2ec49ef8742)))) (q (q (q (ReplayFast.packedGroup 6 0x41e493192110ca62d045558b1f09a2097496247739f3249a400486930bfa180c982864d151e0c44351c5fd1eba180e31c830d2235002625e800924d217f431a911b06220c3401e86031fea3fe41a583b10ee62f6c4dc896114462b7c60b81a90d451dce32c8b15260e4bb45934603801249a42fe863522360c4418684d50ee640e430184fe8ee71404301c5350c06192e5c88c45088a4d1a301c659027f2d0c98386070da21dcc3154009a60a00f44c8800906ce0f7a004c99124d227a42fe863522360c44186864d0012101431a85fd027e07040ce860309aa066c0d292630ca62bc45a08aab0c960c7c3bd8a4e801300243e984d50c6a17f4282835d06d6267c931865315e22d045558e8f0c1a192c18f8a4f23021dee8c593448c974244363877b207a045c6d78593093a166432549e98bfa18d488d831113d1264626a9269007a26442828ff524d217f431a911b18fe06941889305007a27a47ca8f998c9a194c5898af1069a2c0a7cac31124c648448f680c91f29264693485fd0c6a446c188830d007a0d2c4c88ff907621934547d2630ca6262c5898aab1d1e1a8c5924991a4d217f431a911b06224c1401e8f99207226445478c7f1f2b06240ae847909913d76192812f0c89103e30f840e9eb711848fa8f5b22864c6a7add1f504ce0c449a14e8f93ba06a44874e879f2a3d6c1138e86951f135463f8505009e2a3a744ce8f1f2e3a241138f5ca3eb0c4406d91f521e138260368e08a6930c4406d818702cd4d0e06d930a951f2a3c944496d863a0c6c4b6533b81220942994c3110bfa191431b8acd077a0d6c1ef45458aba15144ab530793be24444c681a9265149560929254a317102c8c5416382c61912981c7ab07754c0626a92f18b4e164a964c5c10b254aee10a82f2a33b014427f51598aca456281cc05120720dba7ead1a904a131de01c8c76932331fc7ea8990a0db17d40cd92c8a0c7098c1474fd58b5248d485e4f9989aa31fc2c985c121c1206e011906282c7206c0b14e09867e00a2682c3bf09ae2a3e19f850493df0044013928893d313542c985970b5226463d583b88f33028498c46fd8b0a0862351d2ed21210dde566812e82af0d141dc403da4d2114401e407d8bfa4cec2fe9045257500f69838377233216dc2fe926900fa09d4188911b01b630140c486fd007a124c25d813502c2072c3d88385015a0fdc06686890e15020e2f9848280fb0ddc4f28083059a3b0403e85050bea136499f815080fb17f41bb89e524d2020c0c4849300fa01240ab84c9088a4bac045906d07ad055e249863722361da426484ab02a34d245a94083a4d2124c03e837713ca17f435185050a0e132c2f684d709b2135488d815102b6055c0418799132219343298b03164a2bc44ee8aab16822c4c1a6825d0c1a0ff48af4991a0be40042644799899240041eb8799137225845118bdb17222efc20181a9069a3d7a3ccd07924e2498c32c898d12222c1498081a91a091a8e03e80490382009c4f446118aae27ba041c5350bea17cc249806908fe120c25684ab0776020c30887990052031c08180f10d4626e44b08a23080606a47ad46a386464664037919d0d4626443158f410eda1b6c9a58a8f13be06a44884a8f951e38247cc83891fa9184629a85f50be601a4037864d001200a4063810301e20c8c30886a31e824bc44ee890f0352262a7a0cf2302d23d02762c2c302060b2a4f4d269092601f41bb89e5233217f402481c10046136427f853513d23b1431e876909924c5c024863d0382008c0d28415269d3b16249911b1d8a2b1a4f4c0490a6a070401181a5092646640378637223605440ad8769099212ac9a1811501ea4d442f4860309061a8c1d885930b824d244c889e90c5625845df8b4f04864c0c7d153518332066c98853438c6e14d402481c10332066c0d282eb02064d0c9a7c19d0c064d244f4862b269b31145c8934786f22fe24ffc653268d1a8e9a4899113d218ac5118adf08061a8a4f4c76d0d924d2c84889ff14320de44f4534b95a62acc1bc8abea693194c326934795e22d049a2c379163d4d0e2f49341864a0b2a99fc1df2061100e20189b8a67b2b7c18c8a94a67709848c55339875a0f5a99ac2e105ae23ca984c38d1bb101f62fe8313010a01f49348493223618d431b83bf261148fe2468413024a48fc94d8482a47f123491f847f077604948014715a5be1c545e2407d810a0c4c1bb85fd09ae1414118807d24d2124c88d8637266a4c22762d0371d894cde28a8fe6a66b48d41de532b8b4e42f2983c5fd0c720c34983437786ee4a342b2932b0462172a999c5eb04c24cc68cf852ea65f1884996d1810bf14c4e9789312a65728742e54a278636289a994c9df21222ab2993c8fb264b0b744634b85970a151c490437786ee087c50e9324951f0c6410a8a8ea64b49a4992845121c54c961bb821f24d2171c249804b0bfa4c243b384c907ca31fc2da48f991e623e418c8910923719a490848df9236237c47047f18fe237b48d98f54a64727f45fec93705b62c7a50dcbfd14354c865d789cf263f0b7c4805243a486273417088caa63b06a484844039896085456f437786ee28742015317886610d40ce51339aa60452822c623081d100e20185ca935f14042fa828c81af035c014440386ee012c03485fd09ee13f44d790e3067e) (ReplayFast.packedGroup 6 0xc2486c42279b2a37a41138e06a78b0aa41935379804200348b1937907394f0e013802504e54f060128411025641729dfc30b23a14ef61d584ad08f94eee26a802504e2164c63f830507c604a41dc53b980da31fa90ec36b24394ede185928f276b08f49d9c0a101114ec616685fb0c023b040798449233204529d7c3531fdd4eb61c68c80a75717042c053a989d6234a96ac22d25aa13ca2eec63f0bba0954035809aa74f0d4c464531f8c9a2c825d7c5fb274e2ebc5fecbfd05ba4c7a5d7c5fb0c0227f45d789cea74f17ec4f453a59fce3352639c4790961281e326892e92cf234450381ab12cd268e0288c7306e526664cc89a3035224fa9d1c1ad10611d0e3268a808cdf19bc3a153a18c0217f40e186412332315c11d4bc98bfa17fc3008bc9125606b44f8504d899a413427646e7a0ae1b9a9cfc3d106e94e762fd85ff0c022d744f380cb10f54e6e2fd9268a73329fc32f8a4ea72f194c5fc5395a6fe170a463c8c7019620aa9c9c63f0bc2025c82284b0a5a318549685391a49e0eea9c7c2e521d94e367c38f01053e3eca9c5c5ff062635129c4c1ad05a2096c8ba53878a66467c15985f8a70b0d1423a8aaea7070acc0ee5381808e023a81ed03d00514dfe1f29126a6fb073c12f82a0a6f7261c59f821515494de61ba844d06e14dde013801f0032004418691d0a60f17fc31b84890c894bee243849302594bc6321823a811700fc045513586ee0cfc097467187fa133c1a984ed074219c27f6c31f04be0bca78ac3ff22693ac626d92f08a7f3ac429f813b1e293c6624b84289d6f169c7f64eb1827a14fa730c13d026e3982756c50f1efd3a9e2f492fa9ccf2d0c552831f1491398e30a81cf260d30ee61d813b026e39ca61dce67027a3c624a9c9531c8130ce75681391d6d254e75381391d6114fe73781371cc514de29f8c3b129e257429b89549297253c46d81af117d15660d481ab142514fe2ac8953129a14fc4a549538a72152c4a945598a8e154c2ac8c3298774ddc61d854318694dde29e854f18851fa62aa8c3a8d2f16143f441858d2e06128b2d16501354dd61058062833f078c0ef82b1033d4dce1f0847923494dc61f091a4a6df118c096536d8c9a24e276ec16d1db94dae82a86eea6d30cf41be5367805a017217ac25f05e94d9602184ff038d274e16a82d113a54d8e428882d039e22729b0c4d30ace14029afd1e120821412281d34f090611fc281935d867e4a6a9adc3b120b94d660659152a133426402f535783b607029aad31b0052034c147535386120a4a8e0c2e523814d461728632a67f1374297432b85c60984195933ea69f17cc23f8483068e4a6a151c2a102ee0a8a9a5c637091a31ba9a3c3e10771062e300818a8a57136c2955235a46a16a42c8534580a2382299fc2e3267d460e02a8303017a00a24e3d183138e0b4416d8a50938f277c16a89c6a687067c0f0533d84960fcc38786c4a6670cf41bd532d817a1fda995c4d50b2510b621682a298bf122462f483f907e454a6f0cde1265305ac6df443186c6459a216c42d0cd91006056840108614c961b190d29de30a6c14c8ef0a63b0974336530f8a2a37e2983c25f06320a8297ec30b05fd47fe8ff8504a5db2d7c2c952c5838e0714961c30f04c20b8c14752b186224bf2947c30b046d039e24380e6a4ab123492a50638612418a939c6030e4d480e38b87371e0d47d61878644a363013c1b751918b6a170a8a2c06900da0f72822c06b00da120a81ed181208940e615685f89fd316ac9394f998bd217ac0634f95861a01ac669915c811702740454f5d89ae0d7427f4f5b821e059a76ac5070a02135c1b74e8f8a4e17e2501c4d521c231fa4f6c6210a5d00f63108407265900264f6849700120c4c01e85fd140649a26d7c3bf025d2ffe26c81b70a012f7e189849923f12eee5dd8bdf17fd355e99e8b4e951f3dfc0f58e1893db0024189803d0bfa4c144f68a038312058a4f6c46113d3111493449d189b227ba4e5c38f1401267e31192b09207034461f46a38aae4512004c4bd007a002416686a3133e240c98289cb26021c9c4f2835b251a01442b290f10bd646c47ad49cb80120b34351899f1206134c2b285fd219a438499590fd0e4e0b34191812f266643c24cfd28d13ca014426985651d8207044c8c62103b614ba351c009059a1a8c9348903862217f488d85f121e11dee3bd82e126491dee4e482df11f51a8e93480090d462d4a3b9c64d16a51a8e326844513fd1a4e4f682db1249184694789ca8a633b54501432b833240c2114c9d105be240a0c5c261221d04fe10a822881cf12ac8754009a60a00f4934800926022794946856506960694073916306ce3fe42e592a92406062c7949329099211e40ae80c924c647b490840e7801217f493486032602039c188911b0c6e1a4c0a240e780124a344f2926908a240e2004c5fd24d2180c01e800901ce3fd47fc835b25522b342988773027d039e00485fd24d24c140738311223618dc34986a281cf17f493486030012039c09fc13f169e26e44b08a2315be100c12181a906564c7209fc659261e04fa073d269007a18443bd831101ce06247f4477ba4d200242fe86030ee719344cf907924c6194c5a08aab121e13442d08215263a46442c446119f321dcc93480090bfa18dc88d83112586355c301864d0c22)) (q (ReplayFast.packedGroup 6 0x7241c587a483930e2c0e4838d1b8107262e1879b039216a42338437089e026a3d2c4670b8616a42e5879b0392449c1c6816b1bc5113e975844f096d1e6e3cd87a187160e34717479b8b96119c05280670b9602940068ffe8393003401093b903920dca3c6c0a50eff011403345c588ba112c259444f8b86172c233844f1ffe02842e283b1232e17722e2cff90b891776870836c8b8b31fc1b645af879e11bc9b844b18022009c1b9446788ba201a00ad13d0029111e17190ca887b025c2da4367892a0d9c8a243ed801a007c0e343c98742496423343218bd617d42944083805a158c02f87490cf5005604180150f7509568a88ea4844f39a4788813b1d5d005600a861d1bd1005600a878d0ca61e6a0e4c0970fa6113c21e84b0802b005404b809122ca003400f8327044e381c9e3825103820722113c015012e01b400f806b0a6a089c9e78255079210241904255a79e025c036806b0a1214f42a4854304aa0c862418487239d09569e780970be6102c1c084b70b6a11643f386ff0fd5089e190806b064e3b7a0e4c1f9041608147a940838a6a1dfc2e585dd0efe095404185c508ba14d40e4861d012e4ee42d7801f03be0244034801d001a0fb48a692f109321254319818f05ca07040758227088e1e821f6c01f03be1e94409880307da1fca3d2c50d0a1e38123cfc26922311e26035826906091dfe3c4877e8f2b04ec73547898bba020c9dc80970a6a46423bfc09104ad177612a86210a6a2ea43dd4255810614d412a8097002a02448b291af0c321eea223c069088e143c034806b1bea379c6d282251b1e1dfa12ac08304aa4ee404b80910a6a464412b45c5a2ee2072223c50f1b2509561938254844f01a411384471b2208846cb4447844608946f54255810601ac29a84470b8a1edc3ef82550bba0c843e783191b7117763c485dc84ab095440a45c58106111c29a85c50f1609543ec45c58106111c9dc80970a6a1e2c2da82550b8a025c2da8813102e1ed4408859d063a38aa12ac50f04a91e2e26986190a5e1e2682191b88f0f01a4744467f8bd6377a2eec06b060e47c444c446d890e120a041c083088f1eec0e4c091001a117c0334083888e020c0e4846d102a205c3e483250fb20c6c30e800d003e14d49a881df0f2a071c6fd81ed1bdd11b60e48447010614d4287846d0a7a14ec2ee93c91041177600f861d064a4d440ef879b0f161e946fd446d803e203c3e383250fae0c6c0ef8dfa8393111c041800d003e01ac7038269060a0724236850f0bba1e7c3d481df1bcd1776287800d003e0724041853d003e077c3c48787035e379a236c00d003e381c0358269060a0724048880b0f5a1e840d781df0f2a09448de8de6888f020c12a850f0793205c32987d884ab007c0f0809700d637d46e382550b6a0e042fa83271bf60c1c33f4255803e07840368dff04aa3814286859510210e06036859684ab37d42c28e048107111c0418621064d020e12a87fd010603b42238535070217cc21d83271752136c03688210ffe20643fd842f1c620e843fa916310090e0629a852f088e4f1431993ca84ab111c036806b0a6a0e0412a84850bd217cc29793c50c6644ea12ac447070214d431b8097002a0244036806b04aa12dc2ee864308da187c1e485f522320c921e4c01f0a5e4e0c2fc438180da01ac29a8487090617a42f9852f278a4de4319880d0f2e15543f740838a12025c0368069004200343f280831b1636f43fe84630fa60e0425b83c91b76458c1ba43c9867a0e1c1e490b306f90e063e9846300da36f419e80691b160084006806b0856102c1c0905d0dda0dd437c91e31b751ff604b84b509724f3c220838b0fdd020e2238535086e025c036801d00d603d425b84b90572121c04189ec8fcb111c036806b0a6a1f946e48e0d1b66383c2328d948fcb1f94036806b0ffa37440ba8e308ffb14d42238d95003a1ff41d08d8d01ea188415582b913da136c31988189b1b36346cac32700da01ac31082ab057227b42f984850c661ffa3fec33d088e142400e87fd1b2a0e8c37d8ce90d420e041be842b070e03d414b82b903b237f26cac33d0a1200740358d8d01ea365435286f506fa0e1c6e784651c59363619e850900d610ac6d583808ffb0cf4223850900d636343fe83831b560df23fec463088e1424010800d00d60dc41b987fd1b571bcc8238d95064d1ff619e8509003a0e0421580f505560ae48b187fd1c3e380422b81f70f2d365614b82b903b2371c2328e009b1b0cf4010800d07461bec674837d07060dcc3e984570ffd1f960358dab02ea36fa3dec42706e5111e03593cb25b6040c76f92db0206373404b802106ee01b4034806b279e1f4c22387bd1b2a38343f293cd04a91f960368e0d00d23654010800d08b20dcc3f28e0a8f7b4f3c3e9806d00d20084006806b05de36346e887bd08b20dcc6e787e587b20e2c3f247bd812e473a223d3cf012e00841bb806d00d64f4412a84b70c86111c181838b0f794f46036806b08b2121c24185f707160c1c3de53cf812e12d422184b89b9b01ac6dccdcd02e236e23f2c3c90fc94f3625b848b088e0e2c1e387e49bd314d45d447a5801a007c0e3806b06361f5c3d2878d035a37a29e5c535104220343cb855527931fbc9bc88058ca220126f4cdc505de37a29e3c06b21b30c2c1814e0780d6) (ReplayFast.packedGroup 6 0x26465c85930b8235e40c7845b0cc90f9e2fe85ff00a227ea04cd29b077e0264095847e82ab006c649802d071a017433d870f043e280409a8777049e16dc1fb84bb031d006e118877700b202d42ff8601049e16dc1c681550b82349400d839d07ce19946578815808e03aa332c5fd0bfe18049ce88790aa620521f3c2310eee178c0a38ce7060a05cc647401b871a08c403485fd0bfe012c1f38375204a006c0a3937f19ce05d469143e78bfe18041e1808507e603ac3868caf20fe36020aac231071a34443bb824f0b6e170c69383e714ce34842c2833d02aa0f0c64883f282ab17f42ff836d103a40942b6814702aa077c6738caf1a1e00bc057805d0cca19d2533c04b0bfa17fc53343e78462344469385df0b260e3403487770b6e347c19c8c9d1a420f9c02b93371a1d0f9e1f383e1224d32761e28c4f0b0a324638586f907490f9e3008d2302f6346c893832516d20f9a647c3251a351dde1c6877693f7473489f47778eee02d42ff8601043e27ec6478c911a0e32845008135027a370c65c4c918bfa180402881c7033217fc3dc8375078602d410f85b71922370c89f8c89005e0174518ca310cf532462fe85ff0f720dd41e185fb0c02087c09a8a011932325c85d870d20fe1a8403181f903ea329c64e85c105d632a414b9080991f17fc3008cfb1a3e324c5008135027a32bc62cc04f01d527ee3bb85fd0bfe08c468f804b13f6299e19f939e93f71ddc1188d1f009633ec05a85ff0c0216dc69089fb00ba00bc65780eb029a323a4fdc5fd0bfe19cc33d90570e1e0fcc1e1836d103a0e5485b8d250a12143c0ef8d0e8eef087c2db803314ce27ec118839100ba41fc33d870d0eee313c6904777846216dc37a870f210a348c1f08c910eee177c1de8c590b2617046924c9188f2323e0b48ce698b30ee41de8027066e3ac40ef837d0a1e343a4fdc21f14ce00cc1a5863f0b6e0f7c4fd83910f72017433d870f210a32945f783e5189e328c1dc847902d2323a627c3c507e52fbe2ef859325360fcc1e28ca293f7087c1c8803313f5299e0198cfb16220e4464889fb93f6354240ec5fd0bfe004465f480f8bfa190430090b1101701a41f6823c816b202c085880b016a180440e80b7101e17f47f08025001e17fc5338bef07060dcc1c88cf302e233525f7c5fb144e2ea622d926894cf33140b88ce6944f1804100932714cd207640580b5199a041c0b58d00901718042fd880b01e203f408180bd1d82340440bc16919d9202e30085fd1fc2203c00b801d2162009400785ff0b6e202c6578cc5005e205c1c1805d0cf61c3c0bc83f31a460f0c1f083751a420f1468f48178bfa176c2fd85ff0bc20dcc68f8391211e19ec38783f307ee0f1425d8d2108c20f8421d480b8bc217f44078017003a42c4012800f0bb617ec2ff824f0b6e00c440e8373144e202c40b805d0cf610ec38790c108c1289e2e08a27157f19cc1c690a8944f17ec2fe857d0dee289c28485b70b4a19341c68a678bfa17ec3008b7b123e06b44f34a278a123f9c6bd481d901e00c402c8025001e008c2fe85ff0b6e0e0c02e86730cf6416c38783f307860dd41ce85c10ada077c40e8cdf198e14549d2481d903a34dc0bc83c51a7a0f8469c481d83d6064c0bc800b1af636141e283e11afd203e007824f103a019c1cd824f002e00742e1880f0b56026a407c81d0046176c2f181df144e2afc4074a27944e008c0ef881d0bb6178c5338abf81e2044c1634a678bf618041758ec10a1e34c2513c02303be207430085fd1fc2176c2f185fb144e044c0808d19058e3b02513c02303be093c40e800f00ce17f42ed85e30bf618041cb81130202112416388171d82357c6b28ccd09d610bc5f7481d801e00942fe85ff144e0dcc1ca881d118e03c462a8017003a299a518c70f07e5289e513881d049e231c0788c55002e007410f8a3114cf170c9bf817918f928c663a88c701e2008c2ed85e3146215b40ef927c9463231c0788c550bfa17ec2be850906720df437690731aa205c40bc8c4f18b231f40a391a0944f003c01285fd0bfe289a40ec00f0bfa00942ff881d144f0e0c1b98913870a31d2463c5fb0c020bac7608c6c903b18042fe8fe118c2093c0078025002e00742ff85b7103a205c2e089130e160fcc1e1837518ea0f144634913990a005c00e821f20d6319c0ca82190b0a231e63c889987c2026a40ecc5d02de31f240bc017003a3ffa40ac8c71225204e820823c90230404163480f8bf618041758ec11acd1ee601380130f71202e1c28383101646641c593ac90170e0c320824f101e202c11e480f870618fc32086011af232841c98c752742019c089810f1a3e01046af8d070406059c65c8277027a2092405c63f0bfa17fc1b6805107b60cfc1b9452b8c32169c2954807900e3da47c381eb1c41201e40381f903da37b2403cf55040a37e2402ceb103c5200e4018f59041a379a401c2010406380a3ffc2cd1de220023fecf7d214a3e9a3fdd06d03851fd64ab865312111fce79681f91ba51fbe10281ed1ba91fae18d831d14611f96329930c8fb3194441947c98f6a1f1e32f865112211ede061812a8f6b241432989488f5b0c7451347a994ce2aec18c8b148f4b2afc537831916411e6e46286cb120d072622e81c9089f113c579865f16e5113e329865115cd07262e5879b0f1a))) (q (q (ReplayFast.packedGroup 6 0x36240eb81ef0226391a0ebc5bb0a2a075c33286c10eae440432985a48ccb145467486a106fa001c00541d78bc2362428a8383146e028c08981011c7a391c71c8333053a440480581d68bc307c42b0c38d23bd0f9e71e83b381fa38e213bc3c3191209dc724817302ee38ec71c8479265a02f4432903484ef0f8464385b5064a16dc2c182ed07e6390c69d870a841309dc3ab86f719d21c241be8ad5066e0ce41e182091c9509de2dd85a30b060ecc1be8ce90e1a0fdc25d883504ed0ece19b900108f209de71d817302e2392471c82b9064d08261f0806d040639449b8929b08f2160c71d8d5902d205c471f8e3d1c7201542dd809b0206028c7238d89040e1afc7214203840609dc880820b041207cc0ff8d891c8e390471f810d0eb238f40b68e4884ef09dc105820903e607fc6c48e471c8238fc08687591c7a0cbc72442778b7614341c582770e1a1d5c1fb86510b4909de2dd850d07161cbc32c8560840714341c585bb0d821af43628ce90dee1c3c882837f1ade169456a83f7066e0cf425185830786393494d8e4e836704046c440ff836639440fb80fe836703fc05281e91a9238fa07fc0ff1c8d06c628f8e64834314fc75441819cce2b4c18c8a8a82fb2a1459e8319159505560aa8a47063e2a8a0aac31d063628ca0a6ce67063a0c6c51a4147828e25bc4bb831f1319051e4b68975063225ea066d3131aad02d6522831f1541016e58988730196277201dc3ff0791006e1e583c51c99006601381a113de0dd2002c0050032006c62e811100360014636801918ba231c2ed85e3049e041c07e82c718aa015c4078baf085e00ec63e8c6107ca016c820403b98da314413b803b0856025c62a80ad00ae17ec2ff842f18fa13148d183e11ffe118409a8c790ada033419e81df0d0e0644330405b8bf617fc5d785c3085615b42178461098a31f200dc0190bf6180400d82eb1d82016a00dc1130032006c02dc10f1a01006e08480530032176c2f1824f021e040466082c7028e33ec1f39199072e0e6c5d785c31a1a10bc0aa4019800a02d400c810900b6051c05a80570c82093c00d803f0479006e089817d00ce116c1cb839b0892170c00d8181036206cc10184bf0299080e25f8d64836717f42fd8601141e33346af8d65085e1baa0d8c5fb0c02359c6c18a0e83034e4c7fe4155802a3ff40a6c2030bfa180465d8d7704ee4ea200dc5fb0c0234646928a0f002a12fc00d41478086026205ac05b000a040446382b902da31c204cc5fd0c0206640e3405b800a016c63185db0bc617ec30081131a622044760405b82fa001431f85fd0bbe176c2fd824f00b6015404c88c701e6203c04b810318da02d422d84c91ffe3ff4299857c816b025c31f85fb0bfe18042308a0f097e31f47ff83e11ffa15b41ca83d718f2321463a83c50a2a060457f40998202016a044c65116a5016e00280190226176c2f185fb0c020b1c760805a80373ff4691401982d63152002c5fb0c02006400282eb052e022415482ab003633dc0b58cc68037001430085fb05d60224154801b052e006467b8cfc8113006c0028103011233040bb8d0281130014081816b02da334200dc111000b02d43328005049e006c07e86010bf63b042ff80690c7e176c2f186410bc20b1416390c70112468c0c78325212a11f41da93bd07660262044c14719a5006e33280050036051c6768cd302e6356a00dc00501fa00141278ccd031e13140bc8d64800b0014680801b00b705ac6664005800a116c00c838d144d006e02a80050c7e00646a38d01032a132440783e500b500160028d010032351c0ca801b040a07ac6b38d310b82015c02dcd6b157e087c356821902de16144078d6507c2358200dc0051a0200643328d47032a01a401880b5049e087c02d86750cf61a6c38781b302aa006c044814d102d02260188d0100b619ec38780590bf617fc08a80550362357c0448353242a2f220d8c5fd0bfe16dc1b68383072a42147ff8d6482ab16dc1e1838d07e502262db839107e5006e31f85df0bfe18042f085b7204a02246af801309d6359c2e08593072202646278d60800b199400c803100b202d42fe85df0bf617fc300824f043e16dc1008a0f000a20540aa93b108c20e0c03086750cf61a2434d870f07e60f0c812839d0a6a17042c9801b0306241c46288ff1202242c13b835307f63f7200dccad0036341a002c6010bf63b0400c866500b2087c09a8005022a05340d88ce302e233020d8c16b02d232f2002c201006217ec2ff80f901e611841c180610ce619d482d86890d361ddc65981b1000a32da3bbc2970402065482481b1196232b415c816d1969199600c81a507cf190411e41558bf61804412882905ba20c2067c0f9058d006e2fe8601036209dc00288d3274e033a00cc38d003605543dc85b707ce199400c8ca11462423a00cc01b02aa1ee41f386650bfa18042db8051038e066464b801919520fcc386851519d241fc8554019803605542fe860100a2071c31f85ff0f720dd41ed801907c6203a332c5fd0bfe0f0c332805106e919961e18c990b6e328401983c5211e328c339867b0e1e19942e083e3194e0eec7589041192e065c6974665a0ae2fbc65283f7067212941bd43e7803605543dc86010eee02d431f85df0bfe1784127821f07ce0f7c89f83c7079635d450081351b86) (ReplayFast.packedGroup 6 0x1bcc27e81990d86071410f824a81df16ec3718d89071a19cc33d90570e1e082202ac00b04821b8c6c490411c7e00c40fe80610cf21b0c36281df0b464632005ce451c86079472686e31b120e3408e80551ca203bc72091e1231a002c863859104ae15b434b8e5281df03bc3718d89216e1bb483580551ca2065c6558e531a3a1bf20f2c257023a01b48638e410dc6362402a8e510b82394c15881f51c8e07ac71f8c8b19120f9c72781e50c8a08bc14381c320764cac27e83df253507963718d8907ce393c07785af0b79047607780551ca2079432190c31956095c72985b7023a3904409856d0aca0c8472683e10d150c863718d89071a42dc674870d189e0fcc72583c3084a0db208ec21f1c860f9c0cb811c85631b8c2b08d8883cb430c10f805501de39446458c891956095c72985b70c8a08bc7218e3f032a0f9c08ec6891c9e16145654061871a0182077c0551ca232ac72980ef0a2a3902077c50900aa39447218cab1ca646343718d89208238fc01881df0322001c1f38e4f07c2393419e90c3043e204c4bd830b06261ac4359812b0cce079471d811d0ef1015600a80550a121afc077850f00ab1b8c6c482b100ae39040fc879305620c8431080570a6a19fc02a82c70dc625d46c4432185620c9c02a801d803a3922158c0150dc636240038c8b19120c840fc8205041a390471f8e472086066415882a70eee16f67f38e4a86430c8435e8e4086431bac35280150a6a431c19086e31b120e3c00a8007191632242de8e3f2086066431087771c960ecc0198ff08dd7005435e80ef9c8203bc8208e3f0b7b1b8c2de8d888d7b1b8c6c4838f1bad1a9600a86e31b12026c1c983e31c9a42dc37a867b0d7a1afc80280311c7e41043528e408d7f1b8c6c481f9040a39048208e3e8d7b00543718d8907c6393485b86f50cf60f9472783930d4a3904293805d0dc636240038c8b191200cc0188e4b1c7e410c0cc8777056e28c2352c6e31546362234fc22104950ece1c2876e83af39040eb8e3f0766394c2f086e31b11075e0eb8e5307ca1a2e1f38e4e876709041f28e4f0e1236241d986ea8b47090472983e51c9e066440e8e3e878305e40bd88c481df03bc86342778a424102077c0ef03c506ce6a98e4e81df029c37b40ab83e21d7200ec1771c71005e26a8504801714848c64007800e002c71e4007802e043c35e8d89101e02ac72086bd01de394c1e08e4f002e043c6c48dd70a121a7c1f281b31c760094999837b1c9a001c23c82770771005e0778e53015639041e08e4f002e00740058e3d021e4dfc6c481f11c89002e00591dc81df002c71c86bf0782393c00b80ef1c8a1a7c0558e410a2a007489380a70d7a0f8412b912d1c9a16dc379872d13de168a077c0ab1c82002c71c816b1c7a043c2f08d8881571a7c0058e390156008c3528d89071a28d4284837f0de21a2c07781dc8d4b008c46381dc8d3f002c71c842b0782393c0d98e3b02d605dc71e8e49098a12cc09483248ccb0f84639458f8a12077a1e0c00b146106ce00581711c7103fe14c8abe8017002c72981b30782390405e8e3b01fe05a471e40ff821e1af48ef8d88801706cc5238e490782390405e8e3b018202fc6458c890016160c07f8e4d064e390c14b819720921a7c83586f9043a047c4fd40ff8b1e03fc2fc400b801616d428481b30782390405e8e3b02d238f408786bd1bae36220d9c01d0016291c72483c11c8206cc72986651c8a20546c481f51c8e0aac19341b3817e0304005801d191632241e08e41153e39440d88a471c9216cc19385c1055639140f78e4681ff0af4193400b948e39241e08e41017a38ec05f8095001606cc3328e4501fe36240fa8e4720960c14128400b8782390472180bd1c76002c0d9caa11ca5002e0cb80bd1c76002c28a86a50dea05d40d98e4f067a2b2e1f08e4c957f040c72341b3a16a06ca551c1f900c52a861f281751c9d2a7e0f981f91c8a20546c449fb8b0627ea533caaf0776122c23f4a47817a05cc71d43c181e20f0251ac02303bd28ce2618644946305e471c4a278a4a3a3a4fdc33d074d27be2c28e4287cf05e40b783e692f7077c72181910df925de1c28cca92eb0a5c4bb867320b6040c71c897b12ea39024bdc38f03f2143c0004977871a018c85481f91c7e3904157d043055e38e44bac2a902ee3922463c10f0def231c71e4677861e40ba2dec0310726018433d870f0ce61bdc82b85bd1ca616e428683f7222a42dc72683e11c9e128c2d245bd80620e4c030867b0e1e0f9472785bd0ced25be02b82b70bf20b24060840708291b8e08786e31c7925b60518d5c917707f445d48c782d605b4462ce390572392243cc19503d6074a412c0a70d7d20760bc816f1c7238f407d83b31b11205e284850f0b661704728481580a6029404d48119c9e03f4375480f953e018a3dcc16d1c7907460e8905100c51dde16491108dc705ac371475fa092390a3abc0950b651c261f28e4f021e1bae0b78e3c8dc7040471c43b38d7a39140fe803100be19e4361867320ae1b1472983e507c6393c7269333085e0eca362ce4503fa16ec12582211c85082610483f68d7f05ac71e421784421d7c10b40ef852e03ba35ec38d021e362234dc509208108261c690b706fe393425282091c9d1a2610c86e30b451a1e1f093848ccb079c71f81d78bc2)) (q (ReplayFast.packedGroup 6 0x3f2a65ac16f02f23baa14ec29d1e1125ae43588dd035606b44b54cb39f8614547c34cb181f641a2657d1812071203e1ab8a348b3b16744074cad8922172c1ed80a10d2931d62b98c7517fe45f2566c3e1206e0094566469587b61a541eb475d87fe046c3ae4ca98b824caa652d28d0aca328e11785ca993b0c4c94c44f18a7a13c264cc2db1fed30fe1368c3e85eb046c17a4c9785ea32468a48abe991f11149354c8b806e41948304ab38f5a2aca644c0a3146d32162b491b8903f194c32c881e98eb31d427f4c79804a004c0754c75a13e06f42834c7397fe4ab25fdca510c9a293a39fc73f10972fec425887498e31934989484b863e212a628c4451897112c9344c47818e20e217bc6db05ed307e9898c4c89d73c0477684eb1df90bd618c82f497f70c6c18c885897df1944582476f8bea1dba5f3cfa10b763ed20f2c25d03c909fe16e928a82fb3ad413f415582aa05f25eec0bf01e92f26095848296cf182c3028a6e96c31144598c45724d12b568508b4681c32eec60b40d581aa03840144ad3831e045228cc60d0a312b2e1d693c0957f0b547314a9f80462a7a523c1f1148d14ae2b5852a80bf00b402f4aa38c3e4cfa351c6270d452a861f084b4953f003c91f486b84ea21aa523c2411ec528d62459338946318dc8c546a38c0a1a8a50dc26b17cd282e2c18b6893f7154493d49ef96c22db42518b668f4f027c3d349d9809a40b21b8c04b067e0f441b8497b88f240023d9c4cd0a721eca4bac61526f9235e0ef904109b214023d9c7b32021231e0ed81a2918b1ecc5c34899899a4b42412c3530f664a1240ec5ff21dd205e2b985ca9027124426447b38f661c5a408c1c92321167e50d929111ae0b844ec459d8b3a310c2d08c468b3b16742cf8c40901f3114626859b18950f7624583ad06b60f72403c2e326aa037c817451989a2168428c4803962a032c43a47f3861a4d2a3f7c0bf04e51ef61af90d28f734e542e54793809e1ef2382c4d30e091de62b885008edf1a64163475f85ca33c23aec3a12326161a384c11b05e91bf626682b080fb098403e46fb84be1d8a37bd02f19e2037c60646f580c617cc9ad46f18d52165a20fc44b05d50f9e20f83e68dd7193c4b046e38bea09b413592ac8dbf097466c46c589aa018a361c52103c51afe1af85068d7b14e487b41b387c206ca359ce571e151a9e03782231d0d1a96011802724f21c1c1b9469b819647b234bc5730a011a2e18c831f15e51a26048818e8cff14d428085368cf30d4c7ee40bb8176496a337d3bb02a649fa2c4d37d0cde4b42179c5890dbe0bca2f0c26103164b3a2dec30f03762cc22d1c0b7025916462c884950b46115c5df45a38b22168c22b8a0a8b5f0b9481745a38b22123c1f4845718611646313848f24d1163e20984111fc9140e300931b06ee17e2276ca2d1481138e2cb823d07c6469a238cbbb1861107e40381f710050f9e403880303ea07a46f943c1835a085c14043a78046003c0e24347861608f2190c347077d0bbe24a8c6e837f06fc03042058ae2437c0288ce083db0bbc0f687f3097e3d5c0fc8df083db1fbc10281ed097e3802177c2ef1e6212fc7ba42ef85de07ac79c84bf1f210bbe6f184bf1c690ae687986a685630d4c27642af8b4e266a154c26105c6037c1484217a2aa13c2104c26105c640c2101cfb31f360bbc79341e5835a45d20ebc62724e1074618790d483670cfc5574197a3de0bfa02bc06d00ae4aba0cac06d1131052e5ee84a317f505262f485f7058900c602b8030823f032c8da841e823b18dc24580ff8c0247d2077d0890a0502ae10a8fec8127138c031c3b10b2d015618686390bfe351200ec5f50bce0b0a005c3d1183d001e2d685b307c6165a001c63105d50006001809301221b8c6c480071916322400e80ab1c82015400082a905660aec7238201001500060008e3900061b8c6c490431c7e07f4031406184c64d4a02ac0550cf21b0c33990570d5a00740558e4101de391403082b3057603fc71f8e430006441c34f85830b6e16ec8858e5281ff000c0498091000e322c64481990062392c2c783b280c3015433986ad003a02ac72080ef1c8a390c0308195042d02ae055801d00aa19cc82d8327052e1d7a077c0011c72209400140ab800238e400186e31b1207c4031c8251c890076000801c80c3410c71f403183321dda000c00101e6000c01880a71c7a001c0b781b280ab1b8c6c4838d00c500c6371800301fa02a2005ce3f03321ddc725869b1fcd00060008003012a1b8c054818d096e2042000c00701ea0a5c3718d89071a002c72482b90556390472381f500c619cc82d80010006025428a88171ca5002e00180a70f71000e72180031c821b8c6c4800b03e20e346eb85090bc2394c0eb81970062392402a8e3919ba01ac0368e3b1c9a0cf42da80ab0b061ac437d821d023e0e9a02ac007191632240b8817902d638ec7278e3d00d6026c0a48645029611c40964031800639040cb86e31b120e3400580031c8207c40e881771c72000c07f8e408007015c00580031ca2005404d80310406394c2d183e503c20f0472740319ca214243718d890726002c1018e5307c6393485b86f50cf64dd2001c00b0dc6362402a85090a42394c2dd80ef000607f41038e3f055e391a001c6e31b1201840158003006600c485a8e4b1c7e) (ReplayFast.packedGroup 6 0x31ca403c467100d1ee623387b88de3119c37845bd88ce16f2371c4670dc5163e233858e832b119c0ca46a588ce1a9205dc467017520e623388389a3b119c96e450388ce140a2f0c4670bc133262338cc88eef119c3bb4d1b88ce4d12688c467277d3436233932e9a13119c84f4d0788ce48f2681c46723a133f62338e0880fb119c03e4cfb88ce4c6a679c467230109be233826e8e0f119c383484388ce210a673c46722f933662339126992f119c8584c3588ce419a606c4671ff92ef62338ffe8eab119c3aa4bb388ce3f9204dc467013500a62338028880f119c203440988ce1022359c6010d652e86249830d0f064b9403f4b9b87f6184c266915e81e703cc6da4b9395c24a145724b8d8c020c449724b7b9a9a12025bccbb312612d9e06d90f896bf197c5b74b558236325a580c0f3228d1d9e025876695df1e040d5824301e703cc39d49198aa614e448c49178a8e245a178c4cf07420ff41a98b67250a457c38b82f124c126be1d090e687a70e7c1e94999804648ea4b7c0cb198a00024b3c46726b604a485683b10de216547fe807b241125365af8596918b023c8bc8049002d21065ae912316f51aa62fc80e588ce1aa206bc46701ca035a40fc08504791fb60dd89ae8fd306ec11f4727a5ca1c9a3f0c351099a23123eec53d1f9d1d8e29e91ca8e5b121c972471d9f92143c7c746f38626021411f46bb81b6418a233c467103e1aea373c1ef1bd50a6e28a8f6a85330a6c14c8ef2853b0a747c646bb8d7619343f046bb88ce1f72359c3091fb516962d286b3186a15545c146b38a9214f45bd45a5923e253c29d89548a9f17d42f585f10bee4cc22a6c53d1fa114962fe8639205248f226ec4d903321402254c25d0d9242444208762856f0f1c85c425589320f7a113c99912cd055e12a8227027a04dc72f40f79d2e04f47a240f38d7604fa04cc0990fda36c45bc855d1299026604c8b8d0fd2257204cc54d1b62153c48f40659e1e05ac7a84053844239da01ec19903ba410401e82e300a60194039c10920c501961928ce680a7014c02181990132019462b8067012a055c838809103ba4104292803d04c224043108cdd0a4203dc4b784ff258900f60ab90410a4206640ee929d00860664032904118ae071c0e09199007a0adc0398aef0caa2bc2039c6590cba2e3201ec11300a6010c0cc809900ca077403380912082055c2928c57012a41c40e3852119b200f40e0919914f601ca01ec35d007901ce0cc80652332315c02180672082055c0e081c70a42336415b80530132077404886210a4a025483880f309523224039838b1dd605dc1928f4a80e701cc1c5818582d63c02039c0430382087c0e380670122315c8cc8053071601cc25d83ef07d21184480918106b62c0432c8bbc80e705ac77c8e5b066604f40c28072895306640328c570086019c82081570a423364029809903ba02443108525012a41c40798c8902120e2c75c816b1d450ade652823a81e70adc0798cdd12dd055e021806500ce410402980910332077426e919918ae055c0cc84fd181a071c187823a82af055c029804300ca019c82080910332077426e850918ae32248cc86b309521b9c1c283b30de61cb40848509258a159c4f2816b1cea16ec2d2864d17191b9e2548065233232240ab816b1ce512a60cc8065008607746448067208214240ab80530122137428e8621013212a40b58d0902ee05e47a38f4d05664e1c2198cdd25d512a61d984a90dda139c8398c0d043e3542359c04302124b1427386b302d639b2359c4a902d63cfa0abc053008601940339041012206640ee84dd0a12315c64491990202055c7728e5502124b1475084fd027a3bdc63b900d0765055e029804300ca019c82080910332077426e81010a12466408492c509ce13f40ab8e5d1e1a12a61e58039070a0ce41d986e706a9055e021806500ce410402980910332077426e8109258a13f44f28567020232242dd81570d660e1425446b395de19645c644a99dd205b4782415780a6010c0328067208202440cc81dd09ba042496284fd13ca159c080851d0c4202548cc809905661b5c9c38cdd12020fe420384611fea055c3598bbd16aa2e4c5d08b9b0c120e1433484a90e3933b623a83e102ad2d367038324936f26dc1218b4c8b4b16ec2d24b6787420f4a5a2cb1f169e129c59249b5848609244da4a418c122d9a03bc3c707e22d1403b499f880e10a2480c99f20790b5e52082d7163e0b6448042d785ae0b5449b4cd38caa2432520c8e714da0b845204065a08206641cb806519b2010c084811319a609840ee4ce78c42338a032c0651a91338e13082e305892c261ff8b0899bf00943fb4cdd8c6e17e4208c413082200a266cc043038e134c9b2418b868a062a623c5f3188d1ace72b86b307963962669d16719a5287e8f38a1e8d271a4c58144dd8c4206644f18529181a071c26e830f100d334e0cc8c0d038e3346187828e999b2d2c3278b4e848f257445f8247121d2c5e59c8b171695332e1f284b8998f108c7fd4cc59b8631642824cbf8b2e0f8c2c94cbd831a02a265dccbb02e205ac0bb8f16997732ec0b481731dcd32ee76e8ed694f70c2c11d4197832e0c1a17ec2fd0f6d217e1c68dd69097294c53d837914d11cfe39f884b10bd13c626681ad09e132e6250849f16c932de7e68f9f0b0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fd469a8c49073e171c2cc85870b1613449bd48678eda1c4c94b837915fd1d06282806109961bec556451983764a3459081bb0eda1c4c433901121ea0d2c06488930a0905863138ec1126249ac03f860b0aba189c228845b0c561db43b886c90e261d0428c8161160d146690890110696279428c93591be2272228cc8290a3221b20b0c161139d24c6498897f8c9a374a498cd8924d6230c305855d10c624c43998b9711ff116c54b488391062c22461c45124d5224e2fa81d090cf2b8c1bc8b0e82c34d64433407fa4d60624249807f059a224c06d831102ce058487f811508b64662449c8c300fd105e1ad8cfa80ff49ac03f845b22420bde313800880ff49ac24981890c16157403f82f711260c440b08d6b0c561db43998713082e0c4430086b31026446c1918acd025d224e03f855d24d6062417b845b0c1618ac3b687330e26105c87c86c91125105e20b8afd230e2e4a17bc60b0aba032406d845b0c561db439986c922a627548c389c880ff49ac24981890c16157447f89eb0622058408b845b139a1144586807f0c562a6c4bf876d04be0bda4f5c55d24d6182c47f845b139a18ac3b686c908a230e24e6c18921f211444f58a71161923fe06e80db161a27349c488fe95fb2c3458d8ae9252e2bf2538caf514e22b8a35fc5730d7d28d61ad8a349bff06b42ec4dfda4ba00222e8c2790ba218aa146ccfb05191bce7f586f28a33073c28c88749beb073c5954df386ba33ea6f8c37913ad36ee0f89098998f18dc24380fe92c707c47d0489392c6241c4c2889313a9258e8a386cb8d961e6c0d5896292ff2a6c10a897e998719345824c39961a25fc61c89cc8dc3180466140d9a2da3d745ff850706d60362352c6370ec9169637085a4803f007c3524019833200624a6c30b12992f761a08cc6953f009454f466b89ae36ea15ac2b517b900fe335800f20aa18f431d86390c6e00fc020930a89c7138c2c945898c2a1622683c6391a0d178630085e09bdf01a404d478b8ace1e2a353c2410d4d1a9600886a48033004400c4deda2ba460a6f5c5730dc534469e38d109a07457468145bd8c9a16f26f4ce2907123f1261bc483077643a461b43758592013c1ba4be5a51a4492211c5f90592108c8d84b0996122c1a4a9c23121f5223e808888e8e4f18e439347eda04643d45f04795861e1fb20c0cb69090105360a681808a9f178c2a744a192a639843ca8f128297052c2508be49bbf17d4132826719ce434a2a3c5470a72154c4844d3b87fa34ea6ebca63156f2c1418c8ab681af035c1494dd58622035c67d828e8abb35ac2ae4dd3a66a244416c8a509ba3046c9414409a54210226e7c6591b9b19345284dc984b61c022c6c25f0b190f3638183cc8e03032c3804dc781c601822e4c2310b91370636386d3202515766b0855d152d2d963298b6482fb096c0be495b890e2f224a1c94312b5237646e865111a136fe3288a529b2717f427d8d929b7b0c4c8fc4dbb86b613fa6dcc08107b536ce06082c49ab70d746ad4d6f820e13222a2c5452241356e269836b1add330e188911a8b7b196443e92388a8b49ac22d926b08a2151206cc0d90b79151666185450a6a172c6ad853513c616ac00a8c9686ef17f42e185cb09220ddc6d983e32322422411792e49b673fe40998ca584663f6a1bbc5c30bfa27942d58ca506b63f6c36b83769987189c6ad800924d615142fe801513ca4a340288cc3004a0d0419f903b02661782661c9e5251a014426986210bfa005429a852f198633cc0ed85c30b9632b466e85a70b5631247944db1a18646426d5c0150a6a339c68484fe9b4b16a48d24d978cae283a6cac03d235d330e27f8cc30a01364e21085f89b1f17d46c74d91802a14d4383c50706b61c1a6c7d06d0a01363624f8c269b17315c2e54b858372201a2a2c64d0a8a2e126c1c5c31b0632b25d0c6391741362632c920e8d6718e43594d858c9a2d0a6c1c599231d360620884849aff121c32249fba45a234a2a3cb350a8e241a0e2c0270026071248cc91913f505260a48698986f317c1f0848293f725442a38c36923314e42a989568dc327ec48c89fb0dc1120e2028489179202dc2414d7b8be611f26bbc5a70b8535d62ff8637080a17e26b7c5ff080e34326b5c6271751212642482c28ee7189c3b94d618c9a19644884d5b8c9a196448885531679036607480d89ab3122c904847d00f610426abd2fb0991354607e84c881b303640144d49834a424220dc0f1005105f61fd80cb02fa106a3aac30f04c24b0c17187550519351e18592ec881b103468e4d458ca62e425b1ca9725e92ace4f784a1094e2d8a54bc64d0cb22bca3d6c49101fd1a2e3d68a3b0f5a1a2c54b47ad95660c643d68a5896bf097c235c21508d5071e11d819d0092071a575cb5f15d52dd61ff87dc8b1b08542c6491784b61af2370c91716e911ae1d083ff02361b842354727a71617fc24b830d0e4d34ee08d8fd89a73038c2234d37842a41da141c2830eed349e69383c7078a3a4a693cfb707963a52692d2770db9348667982c6903f0c4c40f499f825a168c1d38060811b028404646aba2aa13c22a6c1ab0f02090c39d86ab0a99119e233899e99bb119c66e441188ce1042623c467188d240623389008a4b119c29249d988ce276206ac46701a931d62338c74995f119c6574c7388ce) (ReplayFast.packedGroup 6 0x170a0b0c6350d51023604681610c4a180423580df05ea18d4072899688d7038c0b0421b8ae6141a046c1610c4a1804071858d00fe086c705885d13a225cc68281e108d6023440b85731b61163631a895282c349a4148861708a2058217ac07f147e484438a885d05ea16320b0c3230262116c5b185a50afa0db451e83871e563f1434e810d1ce221fc0b04617852618f431286010c2e116c2288adb12a62744190807f03c2382c42e88bf1079267e1218f96932f17e420a8b590b2d185e149863d0c4a180422889530435091e30b824692a7135456d45e18822178245acd0919b922064cb8bb7177224945818aef15691d76095934e8c2f26d45a589b50c2d1c860d58b3a8e13034c06f80288df7098c184899f20111bae5818b4707422c9236ec04912a5185e122898a8b1f17d462345438be6163c28242d387fa0b4a274c07f27310bd617a8a891472215c5308a750a7a046c27493ae85eb133c30b85430df6097c375872116821b7417a46fb95a214f43a746eb84be134437d87210daa1c9455f8b251a7621ca2a1cab511022edc5818b551745086e03f86170e2a1bac2c68a2909a2086c5368a3910ae2a44530875d14e9086e26888b504be086c39085430e1128a67048c428437073c268821b0e42166c384c6dd0e111bae03f86ea8c2f185c53686131511185e30a861717e526b69dc8a29002d268659d890f13422c4a2c6c07f151a2d1c2c688b0934326844c548bf811a11aa42ec85d117d26865278b41163e2aac12f8615099a2f4c3c0497982261282456c07f17d5225e583891e90bb24ec4ac8831126e23c447b8b5f124916364bc8ad688d7225c440889110ba22b442b88b125be0e84309858c811b25cc1218a65011a268412f897923e6324423549a194ae298453a8a8d069a37424bccc0f16aa3102046cad114722b1455a8ad7039e0e840388f7b011a3a0a4b9c8bf107b25cc4d68979107a2d544d04a65978a29945ea892d16aa2ae22c6c4d10b192b365668ddd06662b2a56dce030a0922d6555865d15b51c2645a8adb183e2a443848c12987717d467d83690a0930de3969268936326c49084b9588ba30ba420cb95108111ae2358ad085eb2b444568c0905ea2a22619cc330cba197c60e446b915a2fcc6048bb708d626b2619cb290cb62ce2241cc3716b2120a000cc3b18660002705c98b10e6293c5818b1f15562c945af8b469c1319745a0475d8b361d72702c5f9232e2f22701c2c9241937ce3cc80869647189c326865924e241e41d08b04803b2d3400e434988220d2243fc34d06a221fa56ec06d01221a521c0cadd07011bc601483b70de12b762f990448fd70d4c82643198caa2b72179c07f019a262c5a08b47149e2d3c1798aaa816b0c643f580b49117222c5914ddd871a37726f8c48d222537a6556825f14a10ac61a992530561378e19382fe9aff03347554387870e37a2602ceab145d0e1e1c3838f1c4928f651e868a97270e147d74a998ca62caa51ec155029a30143d487e108e128a61b58df2863f28a418f831d153128a6514831b1479105e1b484169593190c1ef4a9d8d1611c4516c37902991e967ce8f6d044a3a62270c4e117250c665648b3306322a02276c08b1eb511c63d284ed063e28b454e414b829611c265ccb410ca6311265bc64d25e50d261db834897a30e347144bb1a76a08da5cacb9517622f425becd89207d28fe03f903e94574aac329898b00e22c0a3d4c7a9147e0c6c18e8a2a95d32df43298ae897630d341a88bb0972b0d3c1a88b94973b1e8c10a87ce95ef131c07f4a67890a45cc5334a5b973a296c18e8af6991f18dc6bf4c399d564aaa602c14d0a7605525ddccfd0b2d2e5e1db895a8cf30ff433c4b93875e165a179c25f042a1684179414b8296302c24f8bf488e3052c61340e1977611c4070849f17f12c3e30d86328f6318ec31b8635025e44d458746ef89fa15f20e5c16902d61bbc0e587b0971f10d42fc41d183a206ec2fa8500894312846cf4b1b80a22c6a5c5c385071a3892207cc0d0b8d1036207840d0051006e00d91171da52e06012837296ff22fc2aa89a88943055c0f584a095f30e346fc4a55870a2be23c2ca5514b107be3c281ef159b0e3470a49eb959a27aa5b9c50f0a1a3e225b3c01719fa31fa4aeceb1265615f2375c6eb12b9164e003859296b7164c2ca806d01c9200602783728fff13f458d429f8ffe200477f829f1f091e161c68784963748841b94b0f87be0ef22c2c585071232da559c207040207d47a94a558c9e29524f7cab313de32e45b94b0d856a0452584c02f005a0002566cb7f159916167198e110b0a38da204c5f30bd21022583c93706f2255257fc38518092bf61c5838d1c412b365c08b8e9143228432788a295970e348fd4a9b80d201b41ec4a7186a21df45c349eb96b62e2a4e6d2451bc5219e31b8866924f1934493497184d22b2c6794931a21e20e46864125824a00a203fc07f1b9d119e23391fe912712542ff9092910f174c20e4467837a119a03fc971191e01fa442c45b001121de191812e90cf17f48db47418c6e46da2c5cc75001101fe32c807e8a3306245b34161910a221c1bc887680ff44843268dd30c9a230c935893102c2116c03f860b0aba18ac28c8b210eda1d34389864d0c16189c90883fb202243d41a580c913ca2a5c3a088670d66)) (q (ReplayFast.packedGroup 6 0x14e432686591ac2373c93487ad1d6226340d58b430f0e13340e787310572083c39e82411312217a3c3cb4312221e044c645518a2a3e3229cc5390aa201fc32686590f0e2a5a3eec2410b951e1e1578b428b0f161c89046a5864e340a2c3c62724d201fc758858718a21134132ca970c9a19641328b428b0f0ed403f85871d62182c31392712422498c32686591b9e0ff448887dd1685182e8b184910762182c1ed8081046633242e3458780fe1934758858689b7136c031460b89160ec435285df23b236e466445538b32266a2a5c3b10b2e17cc4b343b589ce0ed22a3c65112890ed63139269076a182c2a585510aa6151a305c4511b9e182c3268dd30c4e2de490846bd804a04b21a3d33b0f0d0236947808d000a1cb2046c347276e17d4009848080c303a40308d888077129c01d4061811a018466182e1124d0186935864d011a01843f18d390d791f8e32c864d011a0b3403085450c4e1af4678844524222c84488830f06a64a14901898c8d7b189c5a9461186a61072046c08d076b19646614347868e4edc182928f0c22003c09692fb197e12b41da8d7a8b7b01c48bd408d811a018432c864d1ac20b8c21182a9061e023c2de898d035639da046c627097a01842a2864d0c4e44ac32c921110060d4c48881ad23d101866b0806105b2373a030c659198619646e68d610aa6189c326806104ea06b412d87e905d63da435e86cd0e6e13d41a78a97224a15b45a140618c4e358432688751b9a182c4ef926900c2116c579406180fe154c31a8383069e0184187881d16f22c52030c7e301d2189c43e808d131a01846e381ab27020db473d45478cb201fc3138547162e0abc47d45878c4e19646e792631686161c4c6485f8a7a22623f4c2d11bfd1ea61678dfe8e9b07c442f426b89be09aa06cc1bb01b11a8e18787e88d2702446ac43998732365213fc27f0d2518460508dee8b0f06bc48b44818b2e32fc1dc42f786a613d217ac3b516d1086e035806d090103a607482f508b61ea410d42f5a2420bdc43f421b8c4e086c93442f38d4618aa10dc627224a0bd443f855d0c4e0024179821b0ae60d641b284cb09b2170c8c8859907ca400c92a84410d4618ac3b68b230e9a161c83c42f590fe135431382f484ff09fc30848bf89aa165c6d2932a90ff230c43f801d0ee522de1ff931c916b193458a487f803a157443f48819006277a43fc62710cf498c90885cf247121765b48314907b19644ed82df19a51ea600e86271b2d1dbe2f985ed0edd1e969748cc48ec311b49ae847e886710cc264426b84d6231a3aec4b707ca171a276c10909d91c8618988668b9f032c2e792490c551c0e38192be89c70c2c27146a9945a1a2a34bc643047d187e9db804b068d185e30f8d068b1b171c2a1c18d1991120e1ca846088d7135c384442385c633c217ad12505e71a5c00440d7862217d426b84d901ad0a860ed83251d4d007600e80e9a51a448200ec0e90c4e0a8400e869722490a8632682a08547358c98c877e8543189c4f4865905272d0c579826586f22c8200ec4d909ae0b8c22387090ec20072074c0e900c2042c62d40e98c4e157432686591ac2373c8928dd31bd2182c946862b16861dac0e786d3054205340e782a2811b27a40748265011a12f417a8a2b0ca60bcc4d88b3a8513121c23f408d81d2099404691251bbe4a344ff426581d222dc5df89b900e2099461e829305122f6c1a982f38646033473c91791ed90a265a7845124cd0996074808d04ca17d445b8bbf137201c44b08a95064603345a7865d189a4a3428281e1188a45e40e78e8081d30bcc25e82890c9a290448c8dd31b12484432c80e885e70234179807f002e422429a897f06961934520862b0eda1c4c908865920222c821baca8f1ec90bce4d6807e811b0234007808f08460c8c0668375011a003c21184bd224a00949469289099613541798ba9019a0c8c047836f0ca62efc4dc8bdb17220d343d2442380fe055425e808d0846034c2a182908847023403f84bd004a003c26a801721124a2480785690b250dd61ba82f5145639e21bac8b7177e26e414980711cf102360468323097a2f9414480cd24d20bd422d836d10823db217ac2930ca6243c390898a852730f45bb89b8851301fc0aaceb1224903a65bc8b04811b1804312808d0c6e0a4c07482f506ea05541918a3f00fe220406689a124220e1c1a98f6d0ca606ac4dc41558c020a4c312808d01d218dc17a837502aa2684144838705aa26021c3c65312c10a2606683230c0249a4396828908b621047d7415592fe0c8c9c08155070e16f474843878c020a2461b42f58c4a023414980e90c020c8c17a807f019a16344e880df11690bd6312808d052618dc30084d5002e42241ca842281d318dc30080e91aea03942414293811a0a4c14882f508d60c8c30b80cd17520db41c34617811a0a4c14882f508d6150e191861702aa2ea41c3cb630afa044c1c3415582aa1ea42a1864d06a6375a30bcba906d9150e0aa814d08e21ecc3d4446ba4d20234149829105ea0c8c312860108d601fc066858d13a2116c45a81e100264b044ad854322f2225c03f812b022225e494c458d84a616b4123859d1f5511ae14886370c4a180446284d50bf2116c2cb847b0646044454e8c3885eb190c31b86250c0211446ba840508aa1d747028c2d12ba) (ReplayFast.packedGroup 6 0xd1c0c5415182a211140444151800e022422e818b02a2134c10082470bfa1c0c0ed928d13ca15945a981bd06ee114413f900f06de14c42ee90cd252e489475b871112b6167c80f89a7045105460448445011211740a841db8112117437b864f16a5062e0ed82068113062c0448a0e88cf11d424b80dd08cd1c1e87692688e074c849914531a48627ca114c2290a6116c62d892468def20f450f4001870a000233bc82d106517861cd81148b272ffc01481bd0e0d11d626c81b70a09100e2f9921d080d0d266d985f885bb127c1e442478ee6091a114c22905ba21f21a3c88522490cb694b834d0e05091e1968247038a0d1a196c1a3088a0cb21a3c5e103450cb60d1845d06590d1686184b8865b4c8c22d820106f232e2195c93712c2249449d803b12b1006646b935f0032077a16fc4d513a24a2428280251775091e0d1800708ba081e4a78a1305b62cea100c77b123e279c16d8af083f713542c941db93f60b8416f89d4838b18844f28565251a46bc0289356834749a40c5c2cd02c643b46174163800e48c20b0c5670c65055627f850100a22402072c04302023482071c49902c5037e0fd8200819f001c619404d99fa0f6a003c007009a081c3dd40bb9c0e1f3c4108cf10fbe2d34187831b068e1e8a003c917088a251487e891704c2081c300804d059a001c0728677061e1d5406480d301be038c6788027034a02ec38a89410316033c90890790eea4a52067c491019e31242e588750b8d03960038917128a0984103804d09ce0b340728155205e1bdc07c87d482ab139c0aa81a521fa0c2422d816111524a0422884e710824be4908886b255641e494a911d00e21ce4745871908064a5c65b416188b60c242288643038a3b0c1ef8049064a076a072c207128a013416684e7122e001c130860119e2316c8658d39055218f4069832b126220e401480bb06820d142cb838708b634d442080e51ede3d7c3758653080503960d592f8819f3f6c6b786372055001e0038917040e01340d2845108b61ecc9084007922e081c4a2804d09ce0b3467890cb061e001c1238643019e171c2da83e51add033e861845b0afa4642003c2cd128a245c06780070552432c06980e519e2190c1308b5b0b2e068c67e83e300520d2425c8d6e800f251415482cd2196034c0728cf1061e34e487e8917040e013427382bb03be2d6c01380070a86116c2be85a5100205849c0884112563e7c74e8f4f1f8a0894196898a82c33fd45e185ca819f432c0698cf1055234e4130860102c2033c072864303be2d6c2cb8999000e11d42bcc5430991091e29b8579048e094c4a94387870e243a4a9c5ad0b3a3eb24a2c20724c6245c22d820716a601344a28917040e2d4c026845113e6081c0268653196e243c0d68a71088a2ff24a2c653196e15544874941840e4492495c84106da3dca48bc20724d12436065892c840f1174103465d8cba1f864af865312191976327865d1221081e10382cd0fc219dc1878423185e21fe30e8bab01f2098443f47e188be1f82467cb3305b625223f0c61d059a115c6178bab0c66112c29a8917119e1f8449589e105b62b9a495c92b13ee0de4504492b86a20b6c5958b19123313c49288b868fc3250449987e11229233e467892a922f113c49387c724520b3430e86330a6a112c16d89171231249e22b8bcc922f06b453848cf93e20b6c58548c3918625122a3c8c70a8d081e22f8207253a14d422b844b124e233c2278bcd14e2194c5f64207859a081c30e81a518b6432c07c88ff864a338a103c20708ae112c166861d0c6614d448b88ff124f113c32f8bcd14e224663288b20922f1f1c48a892b14e224ca47fc8cf05b627844fb8a7113e1233e5738b0b14e22c62373c5770c65081e27381b50cbe089a0a4c61d0bf6052416042019d7a081c6d141fb83f608046d341e983d22acc3738de683d307ec0f482011bed231e32d88c38c9e2522416c6511059226625683ab16f51dd63ba86108fdb0e84685825d24c51ece65c886b0fda1ecc65b486ba72e2c7a3f6cb9117f231143d9c53b14e11b2e13492fc8c0b2efc1a98bda8bc31174892404d8c4e27a402685450c4e193432c92691ac22c844c681ab08a2484453888fe86570a8449842098c0a4a7a0dac4e70d95013689e926b0ee60c3c1668cf10c021fb42a2804d08b644847ed85cb18ae1ae2026c2090a8a1fb43b982cd0cee0c3c67881b5009a226493542098a8a1fb43b982cd0cee0c3c67881b5009a1d5446186271ad644840c5864d0cb22a5c9088b21168621ac3d940bb8c6e1782026c0d3009a0984300832b041202ec68e803d0d71106e8cc8067008a0f7a0edc62119e63b1416281db0835151e2a3895e8fdb49ac2228773061e108c0d282cd0cee038c064926b0a8a331c46388cf199e1fb2467d121118e49ac3b98cc7061e108c0d282cd0cee038c06485450eaa1fb40c5c63503163ada463d26b0c4e139c22d857c9133331c0d280e301921fb644c864d0fd9226631387170e6e451c83c487fa0820b1a43ac521212621d23f6c7ed162a0b84497487d85c2233a43ac621262121ae1a8834f15e9217e0228372900733242e147e38212043c87c473da4ea40d22c3c5871db605e4792458782e205d477f4539897e089a1dac64d10d50ae6013925e841f25fc31391250c4e161c03f8635076a))) (q (q (ReplayFast.packedGroup 6 0x2724571801b10c11f9e6448105021a0a523efc2631bc51f5e83f93668037032c00d47d5a2523ef403b8e968dbb11e49a342dd88420dca14ec3ff05b90a669c682990539187e23184b28ab3252c30f855912fa25a230fc94f0ab226a22a7d2091ff2401a271c01309c6153c31c8877002600940138cfd15fd153e00984e30c7240cc34586d889c718e48cc8067012a0ca43d841538042153c206401789aa054c00b84e300c6187a327c4d30ace1864821852e8b4f0aa4033456196ca2b9223fd03b0a9e0c246f141d983b22e42239c0e925e911be0de8d1081df020c2b88573001215942fe81b70616077c64780ef060206e21dfc0830ae20ef62b98b6286372bc45b58b9113ce21ec558811b14e50bd608082c083b30c6c55841b983b211bc041857105d6087c0dc808303b213f42b88573001216dc760807f05ea28dc86d814f195211fc565868a85eb06e403f8635010615c42b980090aca17f404a83b9004a466c9e18b5918a218920dcc08303b213f40dc857105ea02541dc83bd0f560bac23983be88ff3ebc7bf8e191f4200cc1c48dba877f15c4760857300120efc6be814f019a3d02239c5711d8213f42b98c89077d11be81d92a907710efe56592f485eb07640418573146e13f42b2857105d63b045658a571722247c5788b83063a4c520ecc0830ae215cc00480e91a0a005c8d2809507c635740ec861f05d63b040668fb51efe38641ba856083b3341400b92a9234906e62b88573001203bc68288bf002d03be27c86bd01dd053e185932b0b8208ea077c481077d020e036924f01060efc1dc80951005020e2e58637249e01b42fe80ef08f64a4c04189e509a601446869043029e169c296414f87760f8c296408388de4a4c82086dd01de11cc23d879b106a18dc927806d0b6e17f40ec9255024e2ecc10e87fb21860eec26a8ce1140617e4028901d102a19140a7808303720bd420f822885eb117c31241b98bfa18dc0dc85f8843b06f40db802883b34a4c07784730f3618dc0ec822f18de49a20ecc46f252603bc239863703b2493c10e8a0305e90876927847f1ae204ac874821c88ff338417ad0c30775087640d84fb0bfa191480e828704510766237929320821b74077847308f61e6c41a8637249e01b42db85fd05da4a1c5d98dc316d2282c3fd82f509aa338440a85f921c2014467e901d07060644041844908be189414b864f08fe19cc33d86ad20b61c3c0ec817902d605dc7a441d983b2421410e8ef483b33bac77081d91dc5193e6f0817902de36b2041cce119fa06441c181030c9e001c3e78b0908fe19ec38787d5210a020a3eacf851a5e3efa3e7cdd90f7705bc70f447f96120172237c79b166108360038ec081df0834280820d09fe18dc03685fd08de190c077847f21d617a42fb841300621eec90581031d4d1eee07a8ede841b493c2f984d52536299a0fbc1f7041a37ea3d1ce191efe07e47d9446fa60e43843cd845f24d110e67a58ddb03f23cd2077c63708f233b423780ef23f2170c8cb806d0f360f8427f833f00a21e8c117850305162ecc1288f9908724af23d9c26f060d1e8e27f8051045e0f843cd85fd096e4c5c0e0479b8b86465c228845b21c11e5e18a87fb060d1e460cd87ee833b236c4b0890f14e623da061c5f9033a030c68d477b97062e442d08b888eeb15c4408452383c6148c8cf41b5836a1e6c4ea81a913091d261cc916683d307a43f8474580a2012c11e472f84f2498a232ce1d1c3e11946e547158832484237bcf7f1c32477c7da46ab9656158e3288b428abf1e84227413f842a04fc86491ac871f1aac64c424b98a229b4544837914ad082e2e083e681073d141c785452112139c0418f3d0416158c2af81f90a124104799420b9e8a0e3c84487490cf62c449b38e6e83b3143c0ec40839e76338484480511e8a005419f8545052e139c10580830ac639bc3a2872f07a2416c360904904963ccc10f84dd115200a46ea881a8dd70f14862468f813a0f62344c38507e5193e22490fe8bc3237c47c45dd8cbe24422d8c83b049220da2cfc63906462a7436c453191f6194c4904347801e2e02196cf8b1c4e07e47e342c38dfe3f542e54283871a367a0b0c601050505161c68dca819f0e346cc4089870a3b2a003c0cf000e18e40368144800f02240678e07000e0b0c22e8b4d02c24ee48b6913d02a34cec3cb87df10421f3c3d181510636267a161d26905861884067808921fa1a241308601012e02440068007059a115c5d5916f04ae019c19693b90b610cb600687d7193e2b343f342c3819e025c0448b4d04c20244166918d058606e630e926882c31e443eb82e1101905465ce8818819f31440a880cf02c227942b281b90c72345c192913483730544310816109a602241308601019e4a344f2805103723374166910d0eee2f741a481dba0c60c920b0c00701120544067920503b5033e16681510c42033c0b09124819f449422e80ce865725544ac84d1065509fe359926883472bc45898b0310e62c7c4c586eb065905460a881a308b6091c13f82e10c9a0a4a13fc1510346116c6b0824793fe4d32114c5e10d1e13fa103c30f037633c20a8c15101124e3c5ca41db82c6076c81f4151800e05445be41db85c2483a0b1c9510c9a253a0a8c45d02c50226044845b02a1062e2f3876e82a3022422e8151000e) (ReplayFast.packedGroup 6 0x39fc7c0804b0f4e05c4790403382de3e1401c8033006a2be48cc8e7e80670dfc7c28187006a39fc025806900720eec2b080371f060cf40618ec7032a37e4017805d0ce6415c1be8613006634c46998169012205b47908f7f017a43fc60682bd1f120b2428880290322198405880b30e3e10020cac187007200cc3bf418787763e0410c81870cea423c0ca42199f0200dc7c184bb043206561d48df8830f00dc7c186f9030d00e60ca845b077600e20cac383006e3e0c19e80c31d8e00cc1cb83951bf23e1c017805d002a19cc82b837d181a2dca01ccf81006e3e0c01c839b1bf2423c33986e5030f187c19d40399f0200dc7c183c51f0e00e4344870d0e1633a437c83b306762dcc23192b68073005401985b9181a3e2201bc0371e66061c1f08038830f01b40ca408b9afa1e0c045413d86264b9201ac0c31d8e04f40618ec7006a0a140c341958066026a0c3cdf919d63e0457c8ce5078e3e0c0c382851bf1061e15a8187006e3cca0c3c0c31d8e04f40c34037806e00cc0bc81951f090ad657c8285821e1372111c5cb18ae140210cd08f20fa1baa075cbb301d5061e01c802d26ce19d4839807515b205a41e183f68187041c79980f906fd02761428dc280ef096c6e0922280bf15c437f81c907ca3dc48c8403781fa3bba019c0370066017a01bc09d1e66029c05180371cfe00cc03b8f84813b00cc01cc16f1f0900de2c98033806600dc01c8f33012305b40b58f7f056a3bba01cc09d1f02024404a8cd91ef230d473f80a31bf200cc2f585f70a6634c469993670ce61ab401c83c3078e3e0c19f86dd25363c842c18575140204ec76380b913b23d548838f76813b025461a8e7f0796024466c8f79014637e401cc5330aea44fa01bc42b006e3e0401c8df9211e19cc82b8976807300dc7c0809d1cfe00e41e5842b12ee1bb437c9073043100de0198037086e3bbc1dd8f3302e23c840c382fc806f10ac01985f50bd617dc2998095012234c46998f7f044639fc1af8f33014633646fc81731e424d9c339905706f64ccc19b8f830dba030c1e1803686bf05b47bf4223813e0eec7994219813a39fc0518f3323ca3b1c03a835f026a04e423185a31e4100ce29480331cfe37e410c853326ce472433d40379ef23d542ce89b3006d08661e18219006639fc1e38f8307963e0419f86dd1e4202541118f33226210dc0b88eee844739fc6fc85330b5a1c341118f8109820fc40b483c3078e0fde79093731f050d7e8f2807523aa0d7a111c3cb238d00ce10c8533013a02846fc8f7900663e0402582230b3a01749ba802f1f0e3b1c1ca84270fde02043ff42238432027c79983bb0a660254339867b0e1e088c1fb84bb096d0eee21b837f82d63bba111d057043202740198f8101423de46fc8d311a6616dc2dd85bf1f123e1c1ca8c870a1206c485b842121c63e0a019c0a11ef202746fc853300663f9c02e85090ce619ec38782230b6e16ec6438f888447415c4bb842b013e3ccc2998c4f07ee3e0c25d866502d23c8210cc22300bf02547c284bf1e6630d473f83bb1f06086404a84bf1e6630d473f80a71ef215d404a84bf1e6630d473f80a31bf2029c7bc853321721a043428ce920fe1c3c02f859d07e616dc252897706fe3e0428484fd072a15ea1ddc4bf1e66029c7bc8095186a39fc0518df90a660cf41e38575056e1a0433e8ce90dca4ccc24f83a284473e142c98e7f02de3ccc05180a700ef088c03b8f828447028c6fc80a71ef214cc10c83f10e1641cc2ba90b88433029c7bc80a31bf214cc04a83c307963e047bb833f0776160c10c87d70d6108661118219220e06447aa8d1b02ea05e479080bd1ddd16b629987d68b27164c7c2459d9bf207a484e8f548b27027c0b78f3280bf291c02f40779bf200b47bc853300ee15d61118f7686bf3b1c1af8f828a672be4294c0a309bb3ccc1d4c16b02023bba1afc13502723c8405b87f6839713740ee40d781ae1de20b2c5730011049620891950051043616788ca820b41748d5841081f72f0455e811f13f9038e77d81711e45034600585fd194a3fe2005c5ed010a002c335850109fe0d7c0688c492332172c47486b90b7e0e2c96c40d18c7a03443c6823a81a318dc2f685e50c6a1ae40998aaf07c60e2c2e1852913d6314a005c5ed0c7a18dc31a80d1047a141411b800b1ac6301a068c63b09fa0f7c0408085189218ec27e914507ae034407180fb0dae049207dcc5307c6026a068c0d1010a31242cc85c701f61b5c01e936b02e61b6207dc4fd010a31242f885e50c7203ec082810d196104162cc85e50bda14cc31c936b11d222542dd8ac30a2a2b3a07dc63b07ae0204042914520aa17c42f7809b032a0ea410e80fb215e4daa07dc0fb020a031a068c5ed0be2179431a86d701a2466401e8849249a1ef42ba812500fe1672092c5f10bda179431a86392332212492687bd0aea01fc2d680cd1ae5038e560803d18a503460e587da810b17f4189808501c6126418985fd25ca021424c83132436475c8ad914d06b603440b2881f036e0874091812507c645fc7f586ff1bf903468eb835b0932453406885930de615c46fe46f3a3ae0d6c24c914d01a2087437941258e7a0f74092481983763b540e8804f0a0d1bc609486f0902313cc406c719110d200e7e0842f1e051fc692693908fdf13f41b6401b95c2)) (q (ReplayFast.packedGroup 6 0x17a427e8031235e0df203ac16d11e500de24586370006020417e8047038647e401b905f09fa172c62483da806f01d424586370006020417e81c30bfa1b1403683ab0d0e028427c85650ae200dc1348a31257a026a01bc20d00fe075445682eb197213a40e780368143070c3fd84b72322027e2fe870480eb020400180470c6e122c17e81c30d8a40ec03a809f12f62da204fc0810006011c31b848b05fa070c03a91f90d8a0604256868700f61fec8c88797221a0c9a03dc4fd0aca0f7c0248df280eb32b427e8d34808f122c31b8127061a0cdc322400380061b1424580030c6e39f494682fd0102011c03a8b6906f901d6946847900e9011e2458003008e39f431b82fd00f6027c946807f014232e4175820d0a0242fc282834b024202bc09b815783c600ca09bc1eb053502be1a580ae82431b0c2e08033236602be478883111b63724496407b80064a34023848b00fe18dc17e8181014232e4175820d23f2020403d914d0f72078c04f850512da1d9c0599209075616d2050c09f0ef101ee245863705fa000c023807f0d7e39f4946820d05d632e4050807b015e000c02386bf251a027c28082a30a0902be6ec8dcb1b3204e40c340a1808e122c001863705fa0834175807b07ba450c875840b095e4a348c883df09ee0da421a852480f7000c946848b00fe32e473e80810d3a372c03d914107a2141404fc32723e101ee04080031cfa1a746ec86bf251a061c09b8da90f32306a023c48b000639f4946808106fa000c03d8369146a122c8a6804704d2001c14b86370bfa1afc94682fd01020eac5b4897b0d0e464427b82a30bf21ecc97b82ad057a171c019901d013e33dc48e409f9b6e05c46e5407b8006122c8a6863723f24a3482f83df07561e6404d40478916000c31b928d05fa020402380031cfa4a34040807589160df2023c5fd0f562da44bd86870676211a001c63709160bf41bf809f075a2da44bd868706be000c0238269108e0aec19d85f9144e14742e1404786be2da4343852303c6467c29385c280070204001863709160bf40da865312d625444d581a91429000e245863706fe027c17e8b69075a25ec1d5808106f605fc17684630786011c001800704d2211c04d80750b961ee48c880a513da01ec09082ab08b6042c0ab81770b1e064c01580af02e23a7a03dc4b72062042c03d40758916011c1ef8395091618dc17e837f01020dec04f83ad16d225ec343835f0006211c023817f07be028413485b70afa18840d893870b8e40749348007078612ec3c9815702420aac2c7802b00ea3c440b58ed880eb0fd403a41219e5e05a478e40a184d218dc2bb861d113e15ac272801108ae327a001c04709160dfc04f863705fa2da41d6897b01020dec0bf82ed08c60f0c1ef8003064e0c1c3d9827100560d84027804501421ee40ab8177032602bc75d81211b45064e78d8dc502430e4c0fc882a815f02bc090868d0d0601d603a81691cd105de79881691e3d028603f85350142064c10682eb02ee3c7473b813b1d7d064e2b591a9234102862e08193015202820bbc8451162229c42b93891061000e19385c30916011c1ef85c71ac618dc1bf809f05fa2da41d6897b01020dec0bf83070f6609c40278177014e000c89941778b86122c1ef85c71ac602840bb82cd234204520bbc0031eca05dc77640a181ea11140c7807b82ae28ba023c48b0c6e0dfc04f82fd16d20eb44bd807b008e0c9c18382711aa501ee04f848b0c6e0dfc17e8b69075a25ec1af83ab01020dec0bf826901361e6403d80a104d6188466e85cb0a36171a023c08106fe0dec34e809f091618dc17e8b6902fe011c0508bc303a62ef2023c08106fe0dec34e809f091618dc17e8b69075a25ec0bf85cb064e1ecc03d804703a746840c9c0030229027e040837f06f6027c0bfc48b15b9041616686330419027e24583db01020dfc1bd86950142171c2e5837d0a42027c23e91ab0d25027e24583db07ae012c040837f06f61a5405085c70b960df429081050252147c2b68509013e1a7431b82fd0b6e11dc1c08645072e1e3c0bf8d431a5a31a40f5838d0cc621e20bfc17f1a52318c110838d117505fe0f3819303a61a84360824d0d3e05fc67f439798c234543a68d0e8703190417d884286ff122c1d883810dea024c2cb85950de217cc664847d00f6153a1bec3db0f321a521bdc12724e60d7e320833685fb18048dd411d8ab219640da408189160c2c31b864523f2047417e80050616202c11d8081081d0cee15d8698866f178c80442fd8916086c17e848b0c6e0c2c95c847c85fb152c08e8b6884cf099c5d98c3a856b001c4dd4285800e19445284257812a025c5de825684330e2c5e841fd88f631920caccdf0db906464e181cf11b100a626a8597036e06f49dd83b70051061e448837910f505469dc8b4d02a105be065889a82db194447540df952a0b545a740c391aa242416788ee81674c3c71140b1919a06ac4b2409181be3afc76481fd1b5101767568fb280731b7466490bc806b349c49281cf14c100ce0198f3301fa0a14017c0371f06030c7638df9005e00d457c8fd7266500d66fc80351dde10ac2178f8515f200cc79984c501863b1c01780371f060cf402e86730cf6415c372870f26d247541d283f30b36118c95b8f88806b3bbc1e180371f0600cc79983c7078a) (ReplayFast.packedGroup 6 0xaa419280cd17164bd201cc0010032204c017928d0922015c1be80430f320f84043801300722aba02bc001005e4a340218019102608cc97b85c6808700bc94680191026458c248800107b60f840218c9700ad010e01786bf1fea0064409800120560604946849107b60f848c884f70546000c1b4833f12f61a1c8b1804280af16d42e34043a51a0c9418a801d0a06189400382e325ea010c94c402f8032204c8b18491000217f402b863d005e0f6c7fa902b067e1a1c4bd83e109f613f402880030b96464404583251a1a0c5403f80cd05163aac94c402f80ae12440008235005d015e00c8813092200042fe8c8f0c8a40ac005802f989201ec2e54019800217f400c8089012215cc27e802f09223fd43b486450012002c03d402f898e00ba00dc01b152e3512017c091003215cc64484fd011200bc10683bd02222b2a017c0190122022402b8573191213f41de8aff0122171c0178325003209dc2b98c8909fa47e41438acb171607bc00385e080af024400c857319120004053805723f1029e31b81330dae1b6495986ae812300642fe84c70b96024480e822f21261914192879b025d02462e584c700324074045c22f001647e2044c571011213fc37f808b0dae04bc1f19134811715c426385cb014e0064637822f04a102262b880190bda131c2e58c6f00af08bc80e40498646158423882188033117400081890032007402482cd000e0ad462d80cd0646116c08784c5088a114408386d905222bdc2fb85f51ada05441c385050512105c16a81a28093131c0248019003a00bc22d810f02224bd4192838d1c31012600c801d098e00bc06682e3020e432a017c63905f90066017820d0b8e13140c68189021e131c088844501fa11440838057203a4a3400085fd21260c9400c82c10091015e1068ac723f2170c2b985350b8e4a3400085fd22c6015c8498c97046622641ef90530696022417986590eda220c38987148113327407d80890115012603f80491971015e42e8694805f13140c681890002131c6b7845b021e044422280fd08a200bc02b8695041a2da4563831523f1015e017928d000217f4849800b06ee083419291f91956024403f82c100ae35342c34091841a32e464e838703d2024402b805b1a6a3534071834b03b20de407d402fa51a17f407489d11972033c849820d03be0c941c3802f0582073c12540cf84a22744074928d03be088201dc0a9093a00042fe84b921860f8484980d115aa1344435803b177e305c56f83ff0fd900ee26885a124e200ec94a40a98c1a184c5fc408b8ef6200a044c0cf028a04ec8f5404983c603340598375071a1bda014cb47164a2c7c01d8b0280034ee4000858d01124074000c029000217f424892e51bca00a402482510113000426a92c906ed0126000849107b60ec44098ff525d600a4127800106b60da426a87bd0bfa124497293b90c6a110c0bb800904ce09bc18a4029888a0004014849107b60ec426a8813246a12e2021d309019e04e40a2402980021354014850507a2165a01cc003062900a600085cb0ae2059440985fd09224b9426a93b90c6a13f480a8ff51a6a08d40248087075e4bac0bb931704ce0702000c001005206d402180492772074c12681d4805306d49dc85c70a8611140da881722b21354000820501d200440ef8cb90a0a01142808165030e0dac025804f0052004c00793b9015201cc01c84c9090e04c40df81eb040101ce2508896805306d400081bd09aa14140258045246a4ee465e809a800306d440b9159088a135431a85fd032615c4077808b00ce028c4428451000200a4351814f00e64bac08981090202083419280890a0a4a248078341172d022627e904118fe022416081950a7e1cfc5c94073a5e21322000c1b5102e45642228265036a205c0c980ef09aa019c0519159088a09ac08984510ae22214000816d198a32e42fe86350116083463f819500e509ae07781b5102e064c03380a308a213542b88885000205b46629159197217f431a808b088a355c08981e7841a01ce0d08186800303bc000811300e500060da881701de064c033845105be13f42b8888503ce13542fe8635011648d463f92ab014609ac01280d3077200042438195099109ae051812b021200020f3c1b5102e064c2b881e725e908065ab898f10f601c45ae816d12de279a0f3c1b5102e2a5a077c193036a15c440b81e716c500a6014819304d606ec0d281b50bfa18d43c188170ae21354100829b0b2e19bc88480ee85372a5c18d4029832609ac9dc802918fe0c941df426b836a205c2b8847283cf064c2b881b522b211140f380e9197203a40f5c37910d5079e0da81e70b8e064c2638493277213f46ee826b037613f42b8820d1596040c0b58a5483cf064c2b885fd03ce13140b281eb09fa0a6c0dd9093041a31fc1928acb032a040c65d429b836a15c40b285c7277209ae462824d81523322110c1e9070d07ae26a8505036a205c22889d1201e2d9a0f3d3b90af207560da85c683a706d49dc858c836b32a40c9c79b18fd0606243817f895613220bbc4c908662e3a0b6c00f004a206c944412192c63862057c8c1177d028695592630e024842040cfb302e63c9a023c8f1121e0c744b0403796e632ca001c081091618dc17e8003008e070c40d85fd23f21b1401b821b16d2060423e905f05f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c1bc8b18810b2ffc0f0803324d601ec31985eb064e021497e80b4810b017403eca99184d005e91485710aca283c175801708ea0784019807b0e8619646fa890480f7309453f40178aca15c429a834b09ee13f40f1803300f6005c53f81cf1971005e03f801901d2005c5e680852432047c9b1407b928e01ec074808526c501ee4a3801900e7173c5e6405f8c9e4a3202bc56b1aed010e1ac9166807300e400388eb259a234201cc00713a6291416d89be806306bc10a9091204e1b1c83d817318f500be0658bcc80530ba495840259c2618c470b401b900a14aa00cd0bf01d1004e24890928003006c243801902fe00042b880290aca32e42b980388003116c00d802f006a010c24380310bfa323c000802500263d745e48ed50612424c81d40018036121c0178035008611f4256800123224a344f280511b41010e92780428063006c31b80010e421b84018805700be00240e282c280bf01cc02f80570062000400d87210c6e170c40b86e3221a3f52039c031003600bc22d803480bf00c400d8487005e1f4c822845b2199015e018801b090e006400084c9095a464402b928d208a410c2f491ae80af00bc00d87210c6e1b8400084870032132425693030bfa180c19180290b96464440a928d039606948d784090c3211b417580cd041a045c3d1819c806b101486640298052189c4424029805e03a401a84f90ae600a422880010aba006c243807f00ae086c00380e913ca189c31b886700fa099202bc01b006a15cc01489e509560992021c01b090e00bc00c80012536132201ac02f0002006c243802909fe4d3c01a84d70be62794960847d095a464201ac4ff09b2179c2fa89e50bfa424c0ef807f1ae24d02014c029005e03a402884fd08a200042fe801b090e116c8079279219a1d840959093038100a601780e909f613f4228801b090e18dc17e845b201e4334870895a80371114014845b0036159413240318ae20592014c00108b6006c2b88565006200bc65c802917120de42228bf6805332e426885a10ca611140144031803615c42b2845b0c95006e22d802f0032000422e8451003617942f585e70a0213fc01d900f006a042c021881905c60a1c370807f2482023c19281310061010e22d801b0bca114401785e709fe00d4166834b0bd64334222845d05d6443402192710aba0bcc3b687131235010e2fe801b0bca179c280845108b600bc27f9279007607043c1803508ba0bac2f590cd221a0b341a581a5088a32e493181870d36484201ac45d08b6006c02180090bca00bc22890cd000e179c28084ff201e00d400c85fd025a015c10f87951b860454641830100e5015e22d801b0086114401785e50bd64334886800100ad010e228802f08ba0004222845b0036179c28084ff201e00ec1b7807f006a00640e580430012017c40c847f03460e1c19180cd08720cd43d1405f9b8603d408a4043888a006c22e8624806335fc955401b803613fc017845108b600ec1b78021201e49e4280804300be00c482781608063116c00d85010086017c3ac91af005e114487090cd08ba00d4018888500f61ae482a8747112a15742878c0880f717f42fc82a505d5017e02182cd003613fc017845108b600ec1b78021201e49e41a590e10a02433422e85fd025e17e40b0800904b20282021c01b09fe00bc228845b0076403c93c90e10a024334222845d006a00642fe8043025e17e4004809d022a017c0e0820d043e03d4134807388ba116c004802f08a200ec28081a521c200d425d85cb15fa4ecc3ea855d0635017e01784ff201e098407a4043803613fc017845108b600ec1b790e10a024334222845d006a00642fe8009026617e43ad8b0c8037114422d802f0bda13640218ed50036124c6de86e10381006e22d8451005e134c000801b1032015a00dc45b0bda010c01a805f08a200bc2fe85f51a560004190845d0b964ecc3d0801a80bf042c07c85fd09a6000402f876f00fd017e22e845b088a091a021c0010086141c0de84d300af36c42e5404388ba116c004845d09a600bc02880e91972012c26b845b08a246c422284d9006a006402181152496077c0398186808700bc02880e90096135c22d84512362003c2698445219a117401a8031003217f426485ed033e32e40c392fb00e500ee8ce8500806b116c01785fd006a00ec28085070bda17d42f3804508a234aa01dc03508b6362a01ac45b0002159401a8a3718ae4c6201ac5650ae200bc0748cb908b646640188019099211448c28643021211140898295006a403c97d81e6806b00c400c84c90c8604240898295020200bc31d85650ae203a465c80011a0a116c8cc85fd0a0a17cc2f3818b2686083401a8032807307ac97a40318986111402f80390aca010c0188057197200bc00092b30bfa424c01d8325025e03fa02bc5710073111401c805680bf11141a2804280af4bac5de40439996171a01ccc51012e12e2018c02f00024acc099802f01d217f4018822f146500c68618d12805f00644099163092200042fe802f0ae2116437f805f0b960ba41f2862f0b6a46bc9b08d9d0f161d64153808b103644d4018402f910a00644098491000217f4017928d0072323c32285ed001614140d9837c807300bc35f801910264a34248800100861e6402b80870d3a0df4009836907c22abc0018039003a) (ReplayFast.packedGroup 6 0x1c00e8acb006e00f40849063064a0bd201bd0cb021200740038aca803b03ac05d80eb01f2001c17180eb003a0404563805121fa18049619063258a2c6c6b8845701fa041c50d857d0b4a3d140b48f26803b03ac08080eb05c6098400e80f9051d0076171820721fa05440758261000e2b1c30082c9057e18741a1834119060cfc00e80f1061204ac0bb86ef18fe00dc2a28080806f32e41c380371faa1ff20bbc0bb01d50546075800705c6081c07881770612054405dc0f9088d0076171820701e2098430080070c424434164817706123dc40a88447003a0a8405d870882a313f40a88bb282ef0b8c0038423170a13f40358015169a02020a8cb4d267605da075c0eb064a0544310861d0c46062c2be857f0dde000469c848283170b8c16081510c4218742f3800703321e34015803d0b9619fa075c1510c420b8c075818b03be0b020c5c1510c3a18841718c5b0dde062c00382bb006e06640cf878d0b961d5a0ccc2e3000e2bf2075c02701d5054617182610c02338c1638b4d11fe18e41848c5b0592066440340eb80460044703830905c643f4635906301d60dca077cd61070d039e04a86d70f61037e1a981ad010e05442ea85d709e6494430840cf87ca12da044cc5f01c24712043c08905aa0b6406780871999033e0438b94819b43c435d8df12691027e205809e810f021c22d80e6810f033c25e808701120b6416a80cf16762bc42aa80cd0c022c4c06f81b501de0fec0d3863724ca1cb47ed8b470e9e2c0a0d3c0cf01de021c04482d905aa2cec1a88555034e2d1433483790ea61c4465c8b47203e3adc1cf8cf8836b1114073c0cf24d1037e2aa808905b20b545a78311061e0c24439898b155606ac9718a710e622c7c934907b19ea045c08d80e7034d033e166845d1422022416a86ab0896117404482d52456117422f8379089d033606f80cd0aee0832066c089019a0b6416a82cd13ba2724508844b019e275a06fc2cd01be284410640df81be117c10640df8112033416c82d5059a27744eb89c9161e033e1bc89ce810f021c050c00124d1021e000808905aa0b345088571161e117c1498651010e2caa044c089056a0b8405080071ad628ea044c45f0142001c0448a588143033c050864d0569028622e80a0819f028400380cf08ba037a050c007037e028416681b515262844545844b06f229ba050c1bf036a0e0c00382cd0ca229f450880a0837f0ad432680cf056906d6003865b2145033606681b505a20b6c14241b584ea117401c41b38ca22a120d3c0070366290c16d89bd0ca6069a0d9c2d905aa0616592845d01ee194464a40f7964e075c60b818501ee2db20d3cb2703ae305c0d3861d030a2db417286e725cd069e49e8a77034e075c60b818516da0ba48b78c0b039e055a0d3c2d5164d061693781b30c32115c5e381a7175615ac02f882f1806061459341a7982a11740d341b39816112c1bc8be0834f196c60040f788b203da0c2ca0524e224f422f8b6d06a2061453b8bab0896302c48c8be0830b24f42aa81ad0fd24b4c3668c110e6e015c2788c0a81ef197c60040ad9d0e1a9c1128f60805700ac0518f4502020612015c067008246640158ecf021e03da015c77f1f760ce403380411d9e28dc7b4802b23323a5c1e58c77070a1a0429886e906aa040427581a7015a199a0d4c90d11b505fe60c893f039e29e2096d22701d1003e829812d001e05fa0d1d2d71b69067e51b85a6833b3e4c65c419596ae2dac5c4829d16e1064e7ae84808323000491440fb824603ea0c6c4d518fe018c194808283170c240c58cb905ca1d7c2d7887f03162e5465c418b8cb2158c5958d8508ba32e20c4c545000e18ac2e885cd22ad061e0e382368303308c0e78a7c82ff340c35e8302826f243c4188183128d02ce09b80b282ef0054034806b040645a43ce41738322285a0a8c1ad06a609f436686cf0e6e2042058c151016227e20a8c1ad02a105b60e782d1006505965fa8a8b17ae255c1fd82d10d21058645780cb17ad00be017889c82a7194c58e4151835226720a7c1cf14b9051612482431349050e003832282770c4c0a14139899a1fa40d6853d22ad04ce0658131835a0a041e0880d0d9d04be3178afc81d703ac1464077859e01da016c02d19c9047e36181ca82171d24642410786820b72053c5e7014d03ee136890281df001c16b40e3800e271a068c4df132102a630380a8819f001c6e940cd800e495a053c5df0edd027631c84d30bfa2ffc01d8617081a09a40a940918c6a18dc2718dae811f1e8c0fb8e2903ea3e32044c653147502163c28a5915d200046df40178072117c3c5801680fb0244522401780fa005c914808505d6112c044809d179a023c309861514d1023e90c808f08963f7c5ff81e101420c8c06780a7019a24cc2a48550819f132c2e9877909fe12a40d2834b0daa42444ba86cf238624ca066c0a7126615242c440a787f64b1c98e834b0d8e352428340a18896212a04ec017010a115c17540918ca62a02047c44b14a624542b08b6f0c2a25d436a84a907f6249a044c0170112141c27f81bd09ae0c5c68880b4811348a400b808501120baa045c4d1258d022618b844b016a02243bc85f525f9022605a830b06960c5c0d281bd25fa340c12c835d179a1a6c04490dd0e35022605a86692022222c3f9888c810f)) (q (ReplayFast.packedGroup 6 0x834175803300fe0c2c88c852d0b56325c04583870ffa07cc6448fa507162dc2045c02b0ffa2faa032c01501f6041c0be84ff069614041858001043e02dc05e80c51eba118411185cb05fe0c0c12c85eb21fe18cc0828111011632d4032408b962200045b4808b0fea058409a91d302963cdc0608e8513963802060c1f92651022e0008461034a139c02880c10a92158404281cf0116142c0748653258e27d2062c30b02fa00ec68140bd864e02de07d817d002a13fc00086cb016e3d741a0889f08c102de134878902fa00ec280830b0c7200042fe821d060a048c06280bd016e32bc06a824f2352172411d410782fa2ffc0ef817d17fe07740be850109fe18e45ff80010bfa1e241348621221a356c3bb80c5060e1d64508846081f705f400a84ff06b200ec18580fb1f2a31d41378123201103ee00a80fb064e005499287bd02fa00ec5b48bff0f1231d408381270141041e0948d8081f705f427f835908de140200ac5f5002a4bf2070c11101c101d603a8a1881c307b43e340158bfa424c0838327012a0c2c2fa911909ae17cc5b4817d253a038400a848b090a04a410e823d204a141a070c30b0bea44642f9800901f631d200ac5fd21260c9c18585f5223205f4000801508aa126c09b86be802b179c31c85fd09a617cc083869902fa0c9c94e9093012a2da40008461092a164421285cb0a0e010c00a818901c227bc32c85450b0a3b4459641898c9a067209bc4d309ae179c82084fb073a039608980e4820f134c0be9190818303040c8869b020d03c64e281cf11b5035651b8ad2818f000c5508b6880f701ec09b40898f32409203dccb900f6073c527818310ad005622a8a37034a000421f84b3000e172c063806b27721e2421e801501120c6a063c22f087e3d7422a8a37036e06f42cc80010bfa101c679821d01aa03c406390550c8a109467084ff0f42164426585610c9a06520bec001246d05de31b8bdf153e162a0b4c4d5277631fc63990e082a7054c5fa4161834a058408589d7163a29240be886c82c300040b041658ae2095c3ba4161a452194c03ac16102c901460b8834b0ae2010c01680010bfa01442f08727061a1fcc4328de3117e096422580c100ea0b4c30a915f09a2250a028c17100a22c442b88043005a078c000813509ce05a434587f3225e4ddc0e0821f010a112c2e281cf13de3a145008e0082d3112c2b880430a921ae4043817109f617f40bb8dbd0c8a05a42e1830d0046066c7ea812f1b26063470141778ae2010c0168001091a12cc0bd91c482e315c4021802d0a0e13fc2f685f509b205a432182ff0f421a2a016c571005a0864298408f8a1a1542016c57103c60004225802d091a12cc196821913dd00b62b886d903c6023c22582e9000204d42fe8dbd0c8a287486182c3061a08640a884b709aa165c0c681b913de0f0c0168e2682d315c42fe8dbd0c8a170c1888fd5040a07020a8ce9b1d0207e46cd412d9bf6272c7c64127861618e46378001093504668e085770039042e909845d179901d6000807481170de4576808b15c5041e000867681d3184c12d85d90d8e1b4c21640c180022f32021cc570f1a141a00cc64d1575005600a827509a6006402181c5020d010e00a800701761db436484d30032069484880c10bfa18840db8403008618ec7e985f8818302ec3b6872327720d9c3e187cb0f8a1efc78a84a70fa1010e2698019036e010c0d2801501761db4364840301824154074856513ca3d742138c3f043903a600380bb0eda1b240744043892e189c021810b0012134c00c81b7002a001c05d876d0d920694848877114d615143e684030182046409382410caa084c3f04127a0b2466435c84fd08cd030626985fd0c42001c6ad80c10bf1042e00a8275038a134c00c8107800e02ec3b686c9034a03a68488318818317dc12c91710851010e22a80430cb2134c09681a5002a09d405d876d0d92001c060863904d2443481d881b082a041c804812701d20a02083c01509a604b432c80c1061a02ec3b686c9034a001c140827501d3193444040c1800e02ec3b686c9034a424432b921900020c62021c015000e02ec3b686c909a604b40d290910ad21c4c21884ff0696010c3c487c320221f02021c5690a8a188408586b909a613fc1a58043018210c432c80bb0eda17f43898d0d07f2106445a401581d20074171801481d347f4068c001224103060de921f01d102ee2a280070c5619643268627224a49a40008b3d041202ec93192a7031102ee220801c810317f43d24069a01e49e4139401589a615a427f856906b201a400a836519e618842fe84d301a2001c6428399158e36ac97483490102076c0e040818c4201a4642800707322b1c00a856906b20d94679910d01a236ac062830506b201a400a836519e618842fe84d30ad20344642800707322b1c6d58325069101a664284d30ad227b401e810701a202ec1ce8569000e00f471080691f7a0f8c3f840698ad211241c18509000e4da419e86ed0df241cc03486e3056601ac040406986c615a40038d6909a617f4310910d0182339c701806908c63a5c1d182b700e22b62060c0070182031478081711e4d041e2b484d301a249342fe8621277200ec02186e319ba120205dc56913c5007605d801d01d7117422740bb803a4bd400e8a96806f06ec283401d85c6) (ReplayFast.packedGroup 6 0x3232025c05f246600142e5805d070616dc2fd8601072a040c07e820d1abe3594680804b211d017e0298c550bf61804081820d18d90176029863f0bf617fc0238c551aa2118202ac00718d9014e07687f9246600142e385cb0bfa180402981c304ee087c02a81790bf6180438180052466172c29a85b70bfa17fc63e8d551a7a0e340f8874d267a24d449b89290a2e2de202ac0052466172c2e386010bfa014c0e1821f04ee14d42db85fb0bfe10bc63e8d551a7a0e340f8874d267a01742898055104a24b202ec5fd0bfe18043b986090c561db4399864d125e1bf44a84053800a17f432085fb0c02014c11b811d085e348a02ac5fd0bf6058a029c5fb00a64db449b4053800a190411b805302f2348a029c5fd0c0202c2028c653021501365e780cb1149007e11f811c800b007c0268053006a17f42fd8099000a15745bf401f80a2014c2fe85fb2756014c02e8c812332315c00f405180ba014c2fe85fb0c0201442be85a51902361c05280670022077c69f851519721dcc0898d6680a3014c2fe91890bf6160400286470bfa18040e1805d0bf6017a026c5fd0c02087c0e18055043e014c31f85fd0c8217ec2ff804d00ca02946b1919900a2328442084ed00c1019610f805d0bfa17ec300805f823a318202ec053008d01360298035009a329c8cc93ac809b014c01a85fd0bf618042ae855919264664977401f806a18fc2fe85ff19020e146bc836d068e007c022804c80ab014c02a80350f1a0e34633822518c1015602a806f0c7e0f7c02980350712087c31f85fd0c8217ec2ff884100c2017411284ed18c1017631f864109da319a02acd1f044a352a029c45b2735014631f841a809719ec3879084809317ec300820c808f0e3401a4043889a49a201bc109021e46640d0403581d62d8a007c17d001d00b674380ad00a63a32010c961035630f2007cbff037607442358500801b0004934800b8ae24a7422f8571001a0724005878b058500362b8929d001a002c861857100be46442b88327001e020c63f400f801a15c4225805f08be010c0f183270002003c10c8531065a1b144f7400f8ae219ac006800b2112112c02f845f00860c9c99d802105d22ecc0699063001e1a2a010d0890896363c40d86c5032e2a7200bc5dd12910056047871c801f01243548218801b15c42e5400b801a002c26a817d00d20364004400d801613540be85e70c66117c174800d0b96010c0078bff09a6077c0708016801f117c005800f02fa172c27d84d3064a18a40b8400f801613ec2f684d50bfa17d42f3800f0dfe4b2c0be85cb04620f6411791f90002115c24d400f82fa002c2f680010bfa1c8400787650b96005427d845f0086157a00ac5070e8a2ec2007c00b09aa17cc321802108fa002c26984d50e561bfa005c17d0a02328c314800b0c6e17f43b28457005a00dc0be84ff08be00d4870900f0f16172c0b2812b0909002e22b802d006e05f428081bb09fe005c000821f0c52117c111800b0c76126c1ea83230dfe047c22f80470a02003c30c861b02c218bc097868b00b9003e28086ff023e117c00086330102044432787c7001e005439f82830d15002e314845f006e31bc191800b012100de0be8501037617f48498069001212542448192805b00b402a8068805b05f494e845f00be05f411183230a02172c028814d0059005e0be800100ca01a400b85010376012a00bc17d09aa134c035801722da0c3c0dd80d7006e02248b5401782fa179c319800100ca01a400b406b80ca01a40be85e70c6617b4000806b002f0b9c00b406b82fa0c3c01b80ff07aa45aa034c17d0bfa424c03485e709aa18cc174800880d305f428084ff037600249dc8169079e165a032c17d01b23d7403286390616002498382ef09aa1202032c17d01b20004025c629002d011e000803b810e1f1c01c400d82fa000400684b707ca170a006c00d02fa000401d84d31fd212d431b809e807705f4004800d17fe028430d863303be10dc9a0841e804305f40008c5100424a348c882570eb900860be8ca2801b00340be85f51946140200ac15104323aac4268aeb039e04b2006c17d0bea00ec27f85f700020034035802100da025c02584b5087e4174224836e801b0054032800109664af40be85f50a0213fc2f585f100120034023877f00d21c1c3c8406980020454213808126961182023c5f518ea02e405f8228801b003422f8deb05d500360be85f509fe17c400485fd001a0b9c22b876500d100360be85f5007600041758cf31eba1182004c009008e00340be8bff000212dc1f2833103bd00360be830b001a2ffc04e81de801b0034010879f0d49019600092bd0966012c067818f0dfe05da025c097096d011e000817d001200540259191012e011a025c0cf0a59011e0048001002a4af40be8bbc802b0004625400982fa2ffc2fe800904d2005431c878902aa17cc868400982fa2ffc0ee807f002a05f45ff8009251a112428085070be6179c26b804b008610ec193844b0206083465c83e7008e0172025c30b047e012c21d83271bd9002600a807f001205f42e54009837a0c2c0be800109ce378c2fb85eb0bea13fc03286a506b2010c21d8103161e03f4004820d197200cc03d80f1070e4c240b6808480cb0c2c0be8aa30d4900560be8001002a140407d810700ca46bc2f586190c42))) (q (q (ReplayFast.packedGroup 6 0x23bc0b18a8280bf017c4778159150d017e02f81650fc100d61c2803482e30e2c01a4169872200d20b2c5490069058e2aa803482c30fbc01a415f86f200d20acc55b00690556231841482a3118c8294049876201220a5c3b70091050e209804882831234024413d890e012209bc637009104d604381e4825f021c4ba412d810e4292094c0870421049e0438ac68243021c0904125810e0dd2017c02f245101d63288074823f239c16788cc8173439469b409f9212275c59a8aa503ca2cfa04ec65f0179026e0d78141018a0d2c3668ff50e6e057c0379147045a14d43ee409387fa133c33892a30791023e90380f4811b13cc38d85d5256902160d580ee80270fa401a4003a4d2116c00185cb0616021431c809f0002171c00985f70bd6098c05c40138c724024632808f0af9000e127830b013e021419387890136024c185809f00920214009800116fa18e440e808d013a000c931409d80022df429a85c30b3216ac09185a5088214f408f409386162e7c9614003a0f2049c00181ad013a024c0928678811b0c2c04f8085002600048cd8fe10119049e83c92ab24221ca408140e18c72050c563400380060382010c0030041049600181a88247000c65c411f80060caa08ec0030c09041e00192f8820b000c435410380064a5202dc00300b503ee00192de81ef000c3d740f580062aaa078c003160503ae001898a81cb000c5a740dd80062b7a068c0031861031e0018a94817f000c51140bb800621ca04ec0031249025e001890e8127000c496406d8a7600d2034c03d01c9018e248809080c302840fd40438486293200cc88f1111000e313926901a236240018007041d000e00180190086083c2a280bb0eda1ccc031806d00c1018e07580630bde4e2c00c4063841e018c00c8069089a49aa031c0190006024c03080dd012e018c00c80030126018405d876d0e66151478c834b1fde41bc0d686591215025e00c80030126018424b80b701d5024e05d876d0e661514021801900db069427a834f08aa00d2031c0430a8a02ec3b6873309ea00641a78035089a451c90b4019841e189c908854501761db43998019034a0bdc021c6590006330a00cc0bb0eda1c4c6b580350032018c024401981d6000c03083130139000e075820f0a8a000c13a8043003218e418580932242025c06392ff00d9024e07588930033314407a864d003203ac049848b0c6e087c32c8ff300f5024e10780bb0eda1c4c6b58035170e182400186c90e661dac2a2825d2136032404984cf1fde1964336834b07f235040854093841e02ec3b68d6b006a1c4c5c380430c4e19640858451185100660218003041e02ec3b687230db61b243b580eb0092006405f809301e2133c32688b30236405c0bd909681270064049864d0006083c05d876d0d9210fc84881ad127103d632c80bc8127083c05d876d0d92000c00c9091035a1c4c6b580350092435c50340198032195c22892188033083c05d876d0e2635ac01a804921ae0062021c62700864492031d0d710c5010e31384bd1ad600d410780bb0eda1c4c075862724d6182c02490d72421000e89580eb041e000c3aa91632271000e107854501761db439980eb22560c3c21181a5228e000c03492c30192010c05d876d0e26203c024902317b1000e075912b041e000c54d84e10ea9000e895806906ae0d84075830f0c6a448404b820f01ea000c24583b10126453c09284db00c503d6107834b01761db438980490cd244ac03480eb0c4e010c1878635012e2f2a031c63512e210449ad80631ae20c942f380ad059503c630488b681d703c41da80eb225503c6075820f01761db436487330a8a001c31384ef0baa1cba075c20f01761db4399854501d61964326898d1692452c48840eb80d2083c05d876d0e66196489082af0c9a1e1a074c297063e2ada070d3a3108903661a6803481af124c03940d59a4a4aea069d1bf0091033e0099268818b06bc14040c19f5e3ea41998f46817b48ac22e80bc817f42440d2881e817b4c7c58f4069803a01a2002c00522c102e60028186816f001409e40b1800a476a056c0050d31027e0028c8e813b00143a04099800a2e8204bc0051fb5024600292e4811f00140d8408b800a3f8a044c00502b10216002860281070014974407f800a467a03dc0050c8901de00285f88087114c0214073800a424a036c627210e01cc900406b89160122034c64d00d2003488f4069841e3622032c4a31f61017e2a0803480bb0014432405587d600d2024c04903ae0612029c1cf00ed012e1a880348093194c07b4013800a004a00fc005061218e40008c8f0dc21bea002c01f022601240028d4f0096014c6b385cb0b7e359c0028d4f003e17f42ef85db0bf614dc3f0852f03fe00f468c40538736007a025c03500960e146af404b803e18fc2fe85ff008a0db41b9833f23320f6a00fc053003e012c91980050eb9007e22d801e80a7112400fc035008e244c023804b0bfa17fc1a3801f18aa10dc07a810300a9007e2fe85ff008e180402989a3000a17f432085fb0c02007c6304053800a012c91985c707ca05ac61a8c5c8097012c215805d00a62ebc636405380ba014c0818c5480bb012c22480468097014c91980050b8e172c2db805d0706017c0258cdb072a3354847867b0e1e421462786891982335c1e583e3186a) (ReplayFast.packedGroup 6 0x205cca110001006e00d8000815f052400040ab913e0002054c61d0001028e30c80008143159c00040998ade000204bc56b00010256319800081270b9c0004091862601ea047c087000e047a042c087000e0212022c255008a0d1c2588cfd22b5020e000862d09ee020a00bc05b002d023622c800080af197c005c001185e002c610805702c6252202bc00108ae00040409229119e30bc0058c21179a012c02b8949035a04cc451805d175a0bdc39c873b0e321b4413c85d70831015e0008c2f001630845e6804b010248a490c89490002002c6108b33071e04d461380571855021608688e481030004174801480ff21540b688aa80ef021c025813080e305bc5e6406f8efa4042032c4f70101018e0e18f671e8614e47dc4061808e36a2024c01300aa2692021c16100aa248a014c80900010056000805b008600a400a8651010e1772014c015010e016c3da40158002117c0248029002a017e0238e18809301241914051839e0182014c0010052016c021c119185d01060b48fa2807b3dc40004029800200a402d803d029a2844617403d8002112c01580290a122a72015c45f000100a6000845f009100761228042802b00541748000802b00048cc8015062200a406d87e7146e03340ae40158092005451b806700820a443db8001002a019c020810f08ba4664024801d064600ac60240158002112c00080a32332039c00a80490c5a042422e92bd00c60a44668803d00be0544095814300a20e9a02fc00108ba4af4084801d0202028c8cc80490646017a031c00108ba042400e81012332012419185f71ada01fc02fc02b1d56017c14f8677010e05d4791405f803a0124191884f10a2209c42c808700c900ae024801d0bc21cfc0438036802b00040849083000200740248323052200f451b8c570b9618cc04a81010c3216cc031805f0056021c2f0801511dd018e00e8049064605c414c405b88ba0002007c087001d014627c807680930c2400e87de804302f45948905148a2dd4595401fa45219443298b2b148a04e44824005801a30ba000d26908a20002001c3fb0c1e19b2000d1250042007c002926324d24844329804900022d4c38d8b7d0da2014490380030132041c05f80c480a349a40008b7d193203ba010c01f000a042c07291f7004203d4628810524d20fec307800116fa0124388931d099a133c06a404998a2404408240218216000c62880bd07f603ac00291f7003e49a40008b7d013206bc02d92a5011a107200fd21124d200045be845b0095001600f800301ee49a4908802102060124903800520f2014409b813d01fd0146934800116fa133c010810318a204141fd80ef07424a14178874f0e2e155c0b187510c92266a002d26900022df418780030009012607b801f24220084081926900022df46288105061e000c07280f5009241e4002c09101c2001404792ab1d6e046c1e940498c1e00045be804901fe0bc409b4049827a129c0494021a4d200045be8c51020a0fec18780030f5a018c28c813720aa41e495584cf0042039407a860f094e046c80d8cef05c62fea010d055026e481c08d936b022633ba00fc01f00a2041c077865324d24844121849100021acc5be8021240e01bc83c8b8d009101be58092a3027d0126846800100422df402481230a9a0214063405182f6025c075801f0356014407a80a120f201c403792691fea3fe41a5839f01724472050c0510216007c31a80a10dc249a2050c0f501d6025c0d580e501760124091878124d21cc4369907b01562fec042c45b0039012675b839f0092046c83a8725055e1cd4025816309e901c607580970356042c02880f5042a08ac35b86b50e6a1d2c3c0911d226e048c2a9804a80a309fc00fc0ef010a02845be80af00a2034407880eb017631440829269003e0fec0d5807106a603d406e90790152048c266853d1049037610a81a281533adc157839f079a02a2068c653015f02140778c9b211a02bc038908b01ca090c32f80d100022df4010811d0b7a4b5435b85d3219d02160779305062203ec04280af01ca326c84580dd048602845be8021171a03cc83c4085814248445be9305010a045a055c29718e203d4075812f015603560918eb120f1021618880fb052e31c40838653020602145c680f506a641e412f80d4822f194c87e8bfa81f718e48fc809881ef021c07740e1827a024206bc639158e049c07080070bc21b62067cfeb022901e6023846480c3054c2538d8c801f05c40238e20801300d40238e1a8007000c934813d00e5000e8928003225e01e408b800916fa003c83c80d700c203dc0678c5101f64844081861120423f62030c30b0c72018207bc05b0ca605f203cd12500064362007d1250006035c6a385a9278e332464b800f14f5018640e9268801f4bf4138830b0606253403c936f029609ba004c00901ee498c0079124801309d48928009260201820bec0bf211505ee0bd92688153042c06c8418811f4c14091808f02fa061c0c280ef06a60ff426686430a7a1d8c15887312556314408280c9203e046c05484690fd6129c12c825f051e0b8c0634187a4d212440814185a4d2123c908417d827a49a204cc09924d103de70380f6813302645be40d781ae49a20bdc00116f905e60258b9a817f02fc065908c82ef194c05e415982b201b40b288ec82b3)) (q (ReplayFast.packedGroup 6 0xb659b825b02f100360068020802304dc008402996c249b200dc05b245200ac00d8653144a238452581630269007610b801c800b001404d4027800a027a012c0050061008e0028132803b00142ec4019800a1b7a00ac0050d35003e00291ec801700148484009800a09ea000c1110001001e0498000800b0b34000c05b001e3144005802b003202ec0038ac716c2002400e80010c3e00141f0836d0af601ac3ae83db0162430a000c015003203f4005802b0176001c00080470f75007600c802b0016001c00a84b701fa009a00ac00b005600640038015001200ac5b0800506d90056005802b0032001c004800b0056006405d8023000e2b1c5b080a9002a007408a8065093201ec0ad800b0056006405d80a916c2001c56380150046007408a806509324534027915b067e33cc0124027808e1f3a00ec00b004e00742fb80a90159009e00580a9004b0c941624023801600ac00c800716c202a413482c7001203340ef401980322d84015800b0152001c02c8101021e466408480a7004a18e413480ab058e0b141fc81cd2206077c8c684b70046009c0528155047200b4069802900d600bc1a5885f001a3644936807b08320be438b803714d6208c2d88128805f1a3c56481fd201100a6005800704722d84015801524f20124006803500c50096005810101520c9416285f1015d007600580a901fa036200cc00516c200ac00580a9000e00544d182b907da01a4004400b8056016c5b08c510042003400580ed002a00640718085011e00e405f804b0039006601080b9001631440f181010b3e03f407c805b16c2003400a8029004a018401780d3028202440e1801903d1009601480210172002c62881e3006643fc07e80f90202016c5b0800d0c3e00940ae802f1d9a014404e402980b61f22012c00906e201e2010c05b185d007630783fb09464062008c1410121003e05c8c2e801700440518021003a004405c800f00b6002c01e8b61179a314400a9229005200ec01f805517322bec52e8025174900fe53e8b2f183a00945f44029802a00e412981c3044e00a47b08145165d00ee24c83130fc6035c03d4029802a00e412981c3044e22f47b0400b920a194c005402580964b843d4401d8cbe0072010c0990129007600e8b610215007600880b900b600742a3802b0052314405e80b90a6a028432d8b39009606b4037401d809a0046015805b003a0094006801116c20db2008c05b0022008400440258042010c0ab401d80b6009401d801d1185009600784990786016c008802101ae00542db800d00f6024402e81c30646078c01280190bc2017a00cc20b0031009619180d7001e07a42f08fa11eca322c7488089004900ee062801d801e0174007805b0022078c00e402582b6045200ec02101ae022c019832304a6048409687fd03d205340a3857b09fa073c00e80410049008600a803a8023003c02d801500562d846288109021e466401f800d008a004401c801301b500465b0805b001e00ac6288109021e00fc0069199008a0db400a805324522f3400880a5064e078c06e8033016a05fc0698b5101820082008cb6100b6003c0158c510212043c01f9199001a01141b68053179a019c00881e1006605fc5a88efd02d63d0a029c01300a60c8c03a405381a6187c19380dd14b6031c01a8fb8807f46640ae8015007e02940f180e701aa00cc021805d01160ca48ad86650eae014c3f081811f4a19444db405382c202d45f3404380a601c40218161029e2e9a038c7e1176a073c52f4053802601540c087e0807f019c01f877f146e46640ae805304aa0124189869702cd012600a80d5009200b4038407581a20372038c99302c22652029c25302760242007cb61001d006619180b2801f006401e8019001a01c4936801518a2016c029808703c600cc0b98181001e0424087807f01963acc0c180bd107e2932007c1e318a20064029802b010e00342cf800f019e1ff40f484fd0011003e043800f00ea020c0044075810e005462c800880e30064029808700b600ac01e8c51002a078c019816124522f349b180351b92212a029c019001a197200cc05b002a0064043802b18a2023c46387e10172057c061401980b600640158c5100ea1f2404e8bcd00e220fc0a9805302ca01dc5f84053817a014c0a9409d8f9200549368159245201dc04e40758056006402d801503c600cc017926d00ea032c46e40758fb24d8a017c03318a20054017926d00ea48a4065815f109d01d64e080cb10a500be0e78075005d006605c80a300b6025429a809918a200642a3807101c249b404ec09d14f220fc5f1409d836620fc04e40e180ee49b2038c0152451013600a80b91441006602d80b90a8e016c05c80a3012a026400a8a0d00b6006403881610099006602d8c5101c249b402580cb003221c442a871b0da21ea2070c161179a032c45040dd806a3eba06dc08701b5030e04380c281b723f404388c9059e238a059c033024a02cc0a64085810a042a05fc087120e234c16788ec8093005406a801300aa012405f8b2f0fc2090c7d140c181823e8c1978f4281b30b1c16082690649035604380c500710346074831f14c5000629a80470001033600284b0818f127c253800a811f023c05e40c582c21f82032cc7900ca200205fc0d9179900064e6800081774a740004025804a) (q (ReplayFast.packedGroup 4 0x65b08b370216007c0078013000206b4001800500423ac4003802b0096058c011886f099e04d488e90a710b61cc4035874b00e6360c517400780562d84007801f00ba000c59b800100423ac40d6810b0096058c00c8aad154e4e24003801a800b2d840d6810b0a6a025c04c804b004621c402e80191551000e00f800516c2007459b801f000206b4007810b09320174552800b0d9a1cdc001804b02c63c1c01380b7130d000e0018b42800b00745a18011000719440468b2a8003003c00f801d0002242459b8b6100423ac40858017121620a426780cb00061f9412e8005092223d403988b88003003c00f8b3700ba005400080211d62005c48588f5099e097400180c9004a43e445c400396c2042c0048c510005005600e8908802716dc010400f8056016c007401196c2042c025801d166e242443681630045003e00f8021001e004c5f7400f96c2042c025801d166e2cac57d80971d622cb4007801510d2170c48280110b32058c4d7401596c2042c06580df1209003e5b08b2d0002042c59b8983035e003c00a90a70192009443480d32431007e59e805b245d007600e800d00b648c200ec029000e007400f8a510cbe016c03e401f8a12016c00f4003817a000c363401d80562cdc016801d18a205da00ec04b00da133400b81ad0039) (ReplayFast.packedGroup 0 0x158081001a016c000865300ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29925 : (runProg 6 (evenMask 217) (s29925,get4 s29925 0) p29925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h35 h40 h64 h76 h84 h85 h87 h96 h99 h104 h108 h118 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29925 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4648 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z984,Z5393,Z984,Z984⟩,⟨(R u57 Z2099 57),(R Z5822 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6815,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z289,Z5010,Z289,Z289⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5493 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨Z3375,Z6962,Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5118 u84 84) u96 96),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1496,(R Z5605 u96 96),Z1496,Z1496⟩,⟨(R Z2608 u118 118),Z6310,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3674,Z7255,Z3674,Z3674⟩⟩,⟨⟨(R u15 Z768 15),(R Z5239 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),Z5699,(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨(R Z2718 u84 84),Z6672,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨(R Z4072 u96 96),Z7589,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4732 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5416 u127 127),Z1077,Z1077⟩,⟨(R u108 Z2164 108),(R Z5842 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3059 121),Z6846,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),Z5039,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1363,(R Z5514 u96 96),Z1363,Z1363⟩,⟨Z2404,Z6070,Z2404,Z2404⟩,⟨Z3501,Z7042,Z3501,Z3501⟩⟩,⟨⟨(R Z624 u5 5),(R (R Z5137 u84 84) u127 127),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5624 u96 96) u127 127),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2646,Z6378,Z2646,Z2646⟩,⟨Z3733,Z7322,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5729,Z1879,Z1879⟩,⟨Z2836,Z6733,Z2836,Z2836⟩,⟨Z4236,Z7688,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4939 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R Z5434 u96 96),Z1182,Z1182⟩,⟨(R u108 Z2273 108),Z5864,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3206 126),Z6888,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5072 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5562,Z1388,Z1388⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6174,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3547,Z7086,Z3547,Z3547⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5173 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5645 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6448,Z2672,Z2672⟩,⟨Z3789,Z7444,Z3789,Z3789⟩⟩,⟨⟨(R Z911 u84 84),Z5322,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1923,Z5759,Z1923,Z1923⟩,⟨Z2911,Z6762,Z2911,Z2911⟩,⟨Z4384,Z7767,Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4979 u96 96),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2289 108),Z5974,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3317,Z6919,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5089 u84 84) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1412,(R Z5587 u96 96),Z1412,Z1412⟩,⟨(R u121 Z2550 121),Z6232,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,Z7189,Z3595,Z3595⟩⟩,⟨⟨Z701,(R (R Z5192 u84 84) u127 127),Z701,Z701⟩,⟨Z1751,Z5672,Z1751,Z1751⟩,⟨Z2691,Z6546,Z2691,Z2691⟩,⟨Z3833,Z7512,Z3833,Z3833⟩⟩,⟨⟨(R Z967 u84 84),Z5356,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5795 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z6790,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4672 u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z988,Z5398,Z988,Z988⟩,⟨(R u121 Z2119 121),Z5830,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R Z6819 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,Z5018,Z295,Z295⟩,⟨Z1326,Z5501,Z1326,Z1326⟩,⟨(R u126 Z2380 126),Z6030,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z6973 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5122 u84 84) u96 96),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1533 126),(R Z5609 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2613,Z6320,Z2613,Z2613⟩,⟨Z3689,Z7263,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z797 76),(R Z5243 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u35 Z1822 35),Z5703,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6713,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4128 u84 84),Z7596,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4908 u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5420,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2187,Z5848,Z2187,Z2187⟩,⟨(R u64 Z3089 64),Z6854,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z5046 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1372,(R Z5518 u96 96),Z1372,Z1372⟩,⟨(R u15 Z2414 15),Z6098,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3512,Z7058,Z3512,Z3512⟩⟩,⟨⟨Z644,(R Z5148 u84 84),Z644,Z644⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5632 u96 96),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R Z2660 u99 99),(R Z6402 u85 85),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3739,Z7367,Z3739,Z3739⟩⟩,⟨⟨Z875,Z5301,Z875,Z875⟩,⟨Z1898,Z5734,Z1898,Z1898⟩,⟨Z2854,Z6738,Z2854,Z2854⟩,⟨Z4292,Z7697,Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4952,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R Z5438 u96 96),Z1200,Z1200⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5870 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u64 Z3221 64),Z6892,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z440,(R Z5077 u84 84),Z440,Z440⟩,⟨Z1392,(R Z5571 u127 127),Z1392,Z1392⟩,⟨(R (R Z2504 u104 104) u128 128),Z6184,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3564,Z7118,Z3564,Z3564⟩⟩,⟨⟨Z681,(R (R Z5177 u84 84) u127 127),Z681,Z681⟩,⟨(R Z1706 u99 99),(R (R Z5649 u96 96) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2676,(R Z6460 u85 85),Z2676,Z2676⟩,⟨Z3800,Z7458,Z3800,Z3800⟩⟩,⟨⟨Z915,(R Z5340 u96 96),Z915,Z915⟩,⟨Z1931,Z5768,Z1931,Z1931⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6767 u85 85),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,⟨Z4404,Z7796,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4984 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),Z5474,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5986,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3325,Z6932,Z3325,Z3325⟩⟩,⟨⟨Z486,(R Z5094 u84 84),Z486,Z486⟩,⟨(R u76 Z1436 76),(R Z5592 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2563,Z6244,Z2563,Z2563⟩,⟨Z3635,Z7194,Z3635,Z3635⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5206,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1757,Z5683,Z1757,Z1757⟩,⟨Z2695,Z6564,Z2695,Z2695⟩,⟨Z3854,Z7529,Z3854,Z3854⟩⟩,⟨⟨Z972,(R Z5362 u127 127),Z972,Z972⟩,⟨(R u40 Z2041 40),Z5799,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2956 121),(R Z6794 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R Z5402 u127 127),Z995,Z995⟩,⟨(R u121 Z2126 121),(R Z5834 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),(R Z6827 u85 85),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),Z5027,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1338,Z5506,Z1338,Z1338⟩,⟨(R u126 Z2388 126),Z6042,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1545 126),(R Z5613 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u35 Z2625 35),(R Z6354 u85 85),(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3707,Z7293,Z3707,Z3707⟩⟩,⟨⟨Z811,(R Z5257 u127 127),Z811,Z811⟩,⟨(R u40 Z1831 40),(R Z5707 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2766 u118 118),Z6717,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R Z4168 u84 84),Z7630,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4919 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨(R Z2212 u44 44),(R Z5852 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3117 108),Z6871,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z395 1),Z5052,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1376,Z5530,Z1376,Z1376⟩,⟨(R Z2449 u79 79),Z6118,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3521,Z7069,Z3521,Z3521⟩⟩,⟨⟨Z650,(R Z5157 u84 84),Z650,Z650⟩,⟨(R u64 Z1616 64),(R Z5636 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2664 u99 99),Z6410,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3775,Z7409,Z3775,Z3775⟩⟩,⟨⟨Z885,Z5308,Z885,Z885⟩,⟨Z1905,Z5741,Z1905,Z1905⟩,⟨(R (R Z2875 u87 87) u127 127),Z6751,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,⟨Z4316,Z7738,Z4316,Z4316⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4959,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5442 u96 96) u127 127),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5958,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6899,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5081 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1396,Z5579,Z1396,Z1396⟩,⟨(R u57 Z2518 57),Z6198,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7137,Z3570,Z3570⟩⟩,⟨⟨Z686,(R (R Z5182 u84 84) u127 127),Z686,Z686⟩,⟨Z1726,Z5656,Z1726,Z1726⟩,⟨Z2680,Z6500,Z2680,Z2680⟩,⟨Z3806,Z7486,Z3806,Z3806⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5344 u96 96),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6773,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z4988 u96 96),Z267,Z267⟩,⟨(R u121 Z1280 121),Z5481,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z5994,Z2325,Z2325⟩,⟨Z3341,Z6937,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z522 76),(R Z5100 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1464,(R Z5596 u96 96),Z1464,Z1464⟩,⟨(R Z2584 u58 58),Z6260,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3647,Z7224,Z3647,Z3647⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5215,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1761,Z5691,Z1761,Z1761⟩,⟨Z2703,Z6596,Z2703,Z2703⟩,⟨Z3862,Z7543,Z3862,Z3862⟩⟩,⟨⟨Z976,Z5375,Z976,Z976⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R Z5806 u127 127),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u121 Z2960 121),Z6803,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5411 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5838,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6839,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5035 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1346,(R Z5510 u96 96),Z1346,Z1346⟩,⟨(R u126 Z2394 126),(R Z6054 u85 85),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3488,Z7001,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z602 15),(R Z5133 u84 84),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1554,(R Z5618 u96 96),Z1554,Z1554⟩,⟨Z2635,Z6362,Z2635,Z2635⟩,⟨Z3713,Z7299,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R Z5267 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z5718,Z1860,Z1860⟩,⟨Z2825,Z6721,Z2825,Z2825⟩,⟨(R (R Z4186 u84 84) u127 127),(R Z7644 u85 85),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4931,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1125 u85 85) u118 118),Z5429,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨Z2234,(R Z5859 u127 127),Z2234,Z2234⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6884,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5060 u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5549,Z1384,Z1384⟩,⟨(R (R Z2453 u79 79) u127 127),Z6138,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3531,Z7080,Z3531,Z3531⟩⟩,⟨⟨Z654,(R (R Z5164 u84 84) u127 127),Z654,Z654⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5640 u96 96),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2668,Z6426,Z2668,Z2668⟩,⟨Z3782,Z7421,Z3782,Z3782⟩⟩,⟨⟨Z899,(R Z5312 u127 127),Z899,Z899⟩,⟨Z1919,Z5748,Z1919,Z1919⟩,⟨(R u40 Z2884 40),Z6755,(R u40 Z2884 40),(R u40 Z2884 40)⟩,⟨(R Z4368 u127 127),Z7745,(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R Z4965 u127 127),Z141,Z141⟩,⟨Z1235,(R Z5453 u127 127),Z1235,Z1235⟩,⟨(R u108 Z2285 108),Z5966,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6911,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z476,(R Z5085 u84 84),Z476,Z476⟩,⟨Z1403,(R Z5583 u127 127),Z1403,Z1403⟩,⟨(R u121 Z2542 121),Z6212,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7174,Z3589,Z3589⟩⟩,⟨⟨Z693,(R Z5188 u84 84),Z693,Z693⟩,⟨Z1741,(R Z5662 u127 127),Z1741,Z1741⟩,⟨Z2684,Z6532,Z2684,Z2684⟩,⟨Z3823,Z7499,Z3823,Z3823⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5348 u96 96),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5785 u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6783,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨Z285,Z4996,Z285,Z285⟩,⟨(R (R Z1310 u30 30) u58 58),Z5488,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2336,Z6006,Z2336,Z2336⟩,⟨Z3357,Z6950,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5114 u84 84) u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1476,(R Z5600 u96 96),Z1476,Z1476⟩,⟨Z2590,Z6292,Z2590,Z2590⟩,⟨Z3663,Z7246,Z3663,Z3663⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5233,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u35 Z1773 35),Z5695,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R Z2714 u84 84),Z6622,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3875,Z7578,Z3875,Z3875⟩⟩,⟨⟨Z980,Z5384,Z980,Z980⟩,⟨Z2083,(R Z5816 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6808,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z5395,Z985,Z985⟩,⟨(R u121 Z2112 121),(R Z5827 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6816,Z3018,Z3018⟩⟩,⟨⟨Z291,(R Z5011 u127 127),Z291,Z291⟩,⟨Z1316,Z5494,Z1316,Z1316⟩,⟨Z2346,Z6024,Z2346,Z2346⟩,⟨Z3376,Z6965,Z3376,Z3376⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5119 u84 84) u96 96),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1497 u85 85),(R Z5606 u96 96),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2610,Z6314,Z2610,Z2610⟩,⟨Z3675,Z7256,Z3675,Z3675⟩⟩,⟨⟨Z774,(R Z5240 u96 96),Z774,Z774⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨Z2719,Z6702,Z2719,Z2719⟩,⟨Z4086,Z7591,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4904 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5417 u127 127),Z1079,Z1079⟩,⟨Z2171,Z5844,Z2171,Z2171⟩,⟨(R u121 Z3060 121),Z6847,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5041 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1365,(R Z5515 u96 96),Z1365,Z1365⟩,⟨Z2407,Z6078,Z2407,Z2407⟩,⟨Z3505,Z7051,Z3505,Z3505⟩⟩,⟨⟨Z631,(R Z5141 u84 84),Z631,Z631⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5625 u96 96),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2648,Z6390,Z2648,Z2648⟩,⟨Z3735,Z7353,Z3735,Z3735⟩⟩,⟨⟨(R Z859 u85 85),Z5292,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5730,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z2848 u23 23) u39 39),Z6734,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨Z4248,Z7689,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4946,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R Z5435 u96 96),Z1193,Z1193⟩,⟨(R u108 Z2274 108),Z5866,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3209 126),(R Z6889 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5073 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z5563,Z1389,Z1389⟩,⟨(R u108 Z2481 108),Z6176,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3550,Z7087,Z3550,Z3550⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5174 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5646 u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2673,(R Z6450 u85 85),Z2673,Z2673⟩,⟨Z3792,Z7445,Z3792,Z3792⟩⟩,⟨⟨(R Z912 u84 84),Z5324,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1924,(R Z5760 u127 127),Z1924,Z1924⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6764,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩,⟨Z4388,Z7768,Z4388,Z4388⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z4980 u96 96),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u121 Z1268 121),(R Z5463 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨Z3318,Z6922,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z482 76),(R Z5091 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u76 Z1423 76),(R Z5588 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2551 121),Z6234,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z7190 u85 85),Z3613,Z3613⟩⟩,⟨⟨Z702,(R Z5195 u96 96),Z702,Z702⟩,⟨Z1752,Z5673,Z1752,Z1752⟩,⟨Z2692,Z6548,Z2692,Z2692⟩,⟨Z3835,Z7513,Z3835,Z3835⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5357,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),Z5796,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6791,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4676,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5399,Z989,Z989⟩,⟨(R u121 Z2121 121),(R Z5831 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),(R Z6821 u85 85),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R Z5020 u127 127),Z296,Z296⟩,⟨Z1331,(R Z5502 u127 127),Z1331,Z1331⟩,⟨(R u126 Z2382 126),Z6032,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,(R Z6974 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5123 u84 84) u96 96),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u126 Z1535 126),(R Z5610 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u35 Z2616 35),Z6328,(R u35 Z2616 35),(R u35 Z2616 35)⟩,⟨Z3690,Z7266,Z3690,Z3690⟩⟩,⟨⟨Z799,(R Z5245 u96 96),Z799,Z799⟩,⟨(R u40 (R u35 Z1824 35) 40),(R Z5704 u127 127),(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6714,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4136 u84 84),Z7602,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R Z4909 u84 84),Z35,Z35⟩,⟨(R (R Z1101 u30 30) u54 54),Z5421,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2189,(R Z5849 u127 127),Z2189,Z2189⟩,⟨(R (R Z3095 u44 44) u58 58),Z6855,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z387,Z5048,Z387,Z387⟩,⟨Z1373,(R Z5519 u96 96),Z1373,Z1373⟩,⟨Z2428,Z6108,Z2428,Z2428⟩,⟨Z3515,Z7059,Z3515,Z3515⟩⟩,⟨⟨(R Z646 u79 79),(R Z5150 u84 84),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1611,(R Z5633 u96 96),Z1611,Z1611⟩,⟨Z2661,(R Z6404 u85 85),Z2661,Z2661⟩,⟨Z3741,Z7368,Z3741,Z3741⟩⟩,⟨⟨Z877,(R Z5302 u127 127),Z877,Z877⟩,⟨Z1899,Z5736,Z1899,Z1899⟩,⟨Z2857,Z6748,Z2857,Z2857⟩,⟨Z4294,Z7704,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4953 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z5439 u96 96),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5871 u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3237 u61 61),Z6893,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z459,(R Z5078 u84 84),Z459,Z459⟩,⟨Z1393,(R Z5576 u127 127),Z1393,Z1393⟩,⟨Z2507,(R Z6188 u85 85),Z2507,Z2507⟩,⟨Z3566,Z7129,Z3566,Z3566⟩⟩,⟨⟨Z682,(R Z5178 u84 84),Z682,Z682⟩,⟨Z1712,(R Z5650 u96 96),Z1712,Z1712⟩,⟨Z2677,(R Z6462 u85 85),Z2677,Z2677⟩,⟨Z3801,Z7459,Z3801,Z3801⟩⟩,⟨⟨(R Z916 u84 84),(R Z5341 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u40 Z1937 40),Z5772,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6769,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩,⟨Z4408,Z7806,Z4408,Z4408⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4985 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z5477,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5988,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3326,Z6933,Z3326,Z3326⟩⟩,⟨⟨Z491,(R Z5095 u84 84),Z491,Z491⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5593 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2576,(R Z6248 u85 85),Z2576,Z2576⟩,⟨Z3642,Z7200,Z3642,Z3642⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5207 u127 127),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1758,Z5685,Z1758,Z1758⟩,⟨Z2697,Z6566,Z2697,Z2697⟩,⟨Z3858,Z7530,Z3858,Z3858⟩⟩,⟨⟨Z973,Z5369,Z973,Z973⟩,⟨(R u40 Z2042 40),Z5800,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2957 121),Z6795,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4700,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z5406,Z996,Z996⟩,⟨(R u121 Z2128 121),Z5835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z6829,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5028 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1339,(R Z5507 u127 127),Z1339,Z1339⟩,⟨(R u126 Z2390 126),Z6046,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5128 u84 84),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1546 126),(R Z5615 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u35 Z2629 35),(R Z6356 u85 85),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3708,Z7294,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),Z5261,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1837 40),Z5714,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2767 u85 85) u118 118),Z6718,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩,⟨(R Z4170 u84 84),Z7631,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4920 u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5425,Z1116,Z1116⟩,⟨(R u108 Z2216 108),Z5854,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R Z3119 u128 128),Z6872,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5053 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1378,(R Z5531 u127 127),Z1378,Z1378⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6122 u85 85),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3525,Z7072,Z3525,Z3525⟩⟩,⟨⟨(R Z651 u79 79),(R Z5158 u84 84),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1623,(R (R Z5637 u96 96) u127 127),Z1623,Z1623⟩,⟨(R Z2665 u99 99),Z6412,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3776,Z7413,Z3776,Z3776⟩⟩,⟨⟨Z887,(R Z5309 u127 127),Z887,Z887⟩,⟨Z1908,(R Z5742 u127 127),Z1908,Z1908⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6752 u85 85),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4320 u96 96),Z7739,(R Z4320 u96 96),(R Z4320 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4961,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5447,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2282 108),Z5960,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6900,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5082 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1398,(R Z5580 u127 127),Z1398,Z1398⟩,⟨(R u121 Z2535 121),Z6200,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7146,Z3572,Z3572⟩⟩,⟨⟨Z687,(R Z5184 u84 84),Z687,Z687⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨Z2681,Z6512,Z2681,Z2681⟩,⟨Z3808,Z7490,Z3808,Z3808⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5345 u96 96),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1959,(R Z5778 u127 127),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6779,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4989 u96 96),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1282,Z5484,Z1282,Z1282⟩,⟨Z2330,Z5996,Z2330,Z2330⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5101 u84 84) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5597 u96 96) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6262,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7225,Z3649,Z3649⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5220,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1762,(R Z5692 u127 127),Z1762,Z1762⟩,⟨Z2704,Z6600,Z2704,Z2704⟩,⟨Z3864,Z7544,Z3864,Z3864⟩⟩,⟨⟨Z977,Z5380,Z977,Z977⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z5809,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u121 Z2961 121),Z6804,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4718 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5413,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5839,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z6840,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z5036,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1347,(R Z5511 u96 96),Z1347,Z1347⟩,⟨Z2396,(R Z6056 u85 85),Z2396,Z2396⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩,⟨⟨Z609,(R Z5134 u84 84),Z609,Z609⟩,⟨Z1557,(R Z5619 u96 96),Z1557,Z1557⟩,⟨Z2640,Z6366,Z2640,Z2640⟩,⟨Z3715,Z7307,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z845 65),(R Z5276 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1864 108),Z5722,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2826,Z6722,Z2826,Z2826⟩,⟨(R (R Z4188 u84 84) u127 127),(R Z7650 u85 85),(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4934,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1126 u85 85) u118 118),(R Z5431 u96 96),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R Z2241 u99 99),Z5860,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3198 126),Z6885,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5061 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,(R Z5550 u127 127),Z1385,Z1385⟩,⟨Z2454,Z6158,Z2454,Z2454⟩,⟨Z3534,Z7082,Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z5170 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5641 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6428,Z2669,Z2669⟩,⟨Z3783,(R Z7424 u85 85),Z3783,Z3783⟩⟩,⟨⟨Z908,(R Z5314 u96 96),Z908,Z908⟩,⟨Z1920,(R Z5749 u127 127),Z1920,Z1920⟩,⟨(R u40 Z2888 40),Z6756,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨(R Z4372 u96 96),Z7746,(R Z4372 u96 96),(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z4966 u96 96),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R u57 Z1239 57),Z5455,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5968,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6915,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z478 76),(R Z5086 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1405,Z5584,Z1405,Z1405⟩,⟨(R u121 Z2544 121),Z6222,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7178,Z3591,Z3591⟩⟩,⟨⟨Z695,(R (R Z5189 u84 84) u127 127),Z695,Z695⟩,⟨Z1744,Z5666,Z1744,Z1744⟩,⟨Z2685,Z6534,Z2685,Z2685⟩,⟨Z3824,(R Z7502 u85 85),Z3824,Z3824⟩⟩,⟨⟨Z958,(R Z5349 u96 96),Z958,Z958⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5788 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2949 121),Z6784,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨Z286,Z5000,Z286,Z286⟩,⟨(R (R Z1311 u30 30) u58 58),Z5489,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2339,Z6008,Z2339,Z2339⟩,⟨Z3359,Z6951,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5115 u84 84) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1479,(R Z5601 u96 96),Z1479,Z1479⟩,⟨Z2596,Z6294,Z2596,Z2596⟩,⟨Z3665,Z7248,Z3665,Z3665⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5234 u127 127),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),Z5696,(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨(R Z2715 u84 84),Z6626,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3880,Z7582,Z3880,Z3880⟩⟩,⟨⟨Z981,Z5386,Z981,Z981⟩,⟨(R u57 Z2086 57),Z5818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6809,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,(R Z5396 u127 127),Z986,Z986⟩,⟨(R u121 Z2115 121),Z5828,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z6817,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z293,Z5012,Z293,Z293⟩,⟨Z1322,(R Z5498 u127 127),Z1322,Z1322⟩,⟨Z2347,Z6026,Z2347,Z2347⟩,⟨Z3380,Z6968,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5120 u84 84) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1498 u85 85),(R (R Z5607 u96 96) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2611 u118 118),Z6316,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3677,Z7257,Z3677,Z3677⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5241 u96 96),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u40 (R u35 Z1819 35) 40),(R Z5701 u127 127),(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨Z2735,Z6706,Z2735,Z2735⟩,⟨Z4102,Z7594,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4905 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5418 u96 96),Z1082,Z1082⟩,⟨(R u108 Z2173 108),Z5845,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3069 u127 127),Z6848,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z5044,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,(R Z5516 u96 96),Z1368,Z1368⟩,⟨(R u15 Z2408 15),Z6090,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3506,Z7054,Z3506,Z3506⟩⟩,⟨⟨Z632,(R Z5146 u84 84),Z632,Z632⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z5630 u96 96),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨Z2652,Z6394,Z2652,Z2652⟩,⟨Z3737,Z7359,Z3737,Z3737⟩⟩,⟨⟨Z864,Z5295,Z864,Z864⟩,⟨(R (R Z1894 u5 5) u39 39),Z5732,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R (R Z2850 u23 23) u39 39),Z6735,(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩,⟨(R Z4264 u96 96),Z7694,(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4950,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1195,(R Z5436 u96 96),Z1195,Z1195⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5868 u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6890,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5075 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z5564,Z1390,Z1390⟩,⟨(R u108 Z2487 108),Z6178,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3551,Z7092,Z3551,Z3551⟩⟩,⟨⟨Z679,(R Z5175 u84 84),Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z5647 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R Z6452 u85 85),Z2674,Z2674⟩,⟨Z3793,Z7451,Z3793,Z3793⟩⟩,⟨⟨(R Z913 u84 84),Z5325,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1925 40),Z5766,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6765,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨Z4392,Z7774,Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4981 u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1270 121),Z5471,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z5980,Z2310,Z2310⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨Z483,(R Z5092 u84 84),Z483,Z483⟩,⟨Z1424,(R Z5589 u96 96),Z1424,Z1424⟩,⟨Z2556,Z6236,Z2556,Z2556⟩,⟨Z3620,Z7191,Z3620,Z3620⟩⟩,⟨⟨Z703,Z5199,Z703,Z703⟩,⟨Z1754,(R Z5679 u127 127),Z1754,Z1754⟩,⟨Z2693,Z6558,Z2693,Z2693⟩,⟨Z3837,Z7522,Z3837,Z3837⟩⟩,⟨⟨(R Z969 u87 87),Z5359,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2023 71),Z5797,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6792,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z5400,Z990,Z990⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R Z6823 u85 85),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z297,Z5022,Z297,Z297⟩,⟨Z1336,Z5504,Z1336,Z1336⟩,⟨(R u126 Z2384 126),Z6034,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z6982,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5124 u84 84) u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1536 126),(R Z5611 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u35 Z2619 35),Z6342,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3691,Z7271,Z3691,Z3691⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5246 u96 96) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u40 (R u35 Z1825 35) 40),Z5705,(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6715,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4140 u84 84) u96 96),Z7603,(R (R Z4140 u84 84) u96 96),(R (R Z4140 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4914 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5422,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u35 Z2204 35),Z5850,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u108 Z3105 108),Z6860,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z389 1),Z5049,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,(R (R Z5520 u96 96) u127 127),Z1374,Z1374⟩,⟨Z2429,Z6110,Z2429,Z2429⟩,⟨Z3517,Z7060,Z3517,Z3517⟩⟩,⟨⟨(R Z647 u79 79),(R Z5155 u84 84),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1612,(R Z5634 u96 96),Z1612,Z1612⟩,⟨(R Z2662 u99 99),Z6406,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3756,Z7398,Z3756,Z3756⟩⟩,⟨⟨Z879,Z5305,Z879,Z879⟩,⟨Z1902,(R Z5737 u127 127),Z1902,Z1902⟩,⟨(R (R Z2873 u87 87) u127 127),Z6749,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z4296,Z7732,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4954,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1207 u8 8) u23 23),(R Z5440 u96 96),(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨(R u108 Z2279 108),(R Z5872 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6895,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5079 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1394,Z5577,Z1394,Z1394⟩,⟨(R u57 Z2509 57),Z6194,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7134,Z3568,Z3568⟩⟩,⟨⟨Z683,(R Z5180 u84 84),Z683,Z683⟩,⟨Z1723,(R (R Z5651 u96 96) u127 127),Z1723,Z1723⟩,⟨Z2678,(R Z6472 u85 85),Z2678,Z2678⟩,⟨Z3803,Z7465,Z3803,Z3803⟩⟩,⟨⟨Z917,(R Z5342 u96 96),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5773 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6770,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4412,Z7817,Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4986 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z5479,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2322,Z5990,Z2322,Z2322⟩,⟨Z3327,Z6935,Z3327,Z3327⟩⟩,⟨⟨Z493,(R Z5096 u84 84),Z493,Z493⟩,⟨Z1447,(R Z5594 u96 96),Z1447,Z1447⟩,⟨(R (R Z2581 u54 54) u58 58),Z6254,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3644,Z7205,Z3644,Z3644⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5208,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1759,(R Z5686 u127 127),Z1759,Z1759⟩,⟨Z2698,Z6580,Z2698,Z2698⟩,⟨Z3859,Z7531,Z3859,Z3859⟩⟩,⟨⟨Z974,Z5371,Z974,Z974⟩,⟨(R u40 Z2044 40),(R Z5801 u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2958 121),Z6796,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4704,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R Z5407 u127 127),Z1032,Z1032⟩,⟨Z2131,(R Z5836 u127 127),Z2131,Z2131⟩,⟨(R u57 Z3033 57),Z6831,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z5032,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1340,(R Z5508 u127 127),Z1340,Z1340⟩,⟨(R u126 Z2391 126),Z6048,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z6995,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z593 76),(R Z5131 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1547 u96 96),(R (R Z5616 u96 96) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u35 Z2632 35),Z6358,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3710,Z7297,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z817 1),Z5265,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1858 108),Z5715,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2769 u85 85) u118 118),(R Z6719 u85 85),(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩,⟨(R Z4172 u84 84),(R Z7633 u85 85),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4921,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z5426,Z1119,Z1119⟩,⟨(R u108 Z2221 108),Z5855,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6881,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5054,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5540,Z1379,Z1379⟩,⟨(R (R Z2451 u79 79) u127 127),Z6134,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3527,Z7073,Z3527,Z3527⟩⟩,⟨⟨Z652,(R Z5159 u84 84),Z652,Z652⟩,⟨(R u64 Z1625 64),(R Z5638 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2666,Z6416,Z2666,Z2666⟩,⟨Z3778,Z7414,Z3778,Z3778⟩⟩,⟨⟨Z895,Z5310,Z895,Z895⟩,⟨Z1911,Z5744,Z1911,Z1911⟩,⟨(R (R Z2877 u87 87) u127 127),Z6753,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨Z4352,Z7740,Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5451,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5962,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6906,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5083 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1399,Z5581,Z1399,Z1399⟩,⟨(R u121 Z2538 121),Z6202,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,Z7149,Z3574,Z3574⟩⟩,⟨⟨Z689,(R Z5185 u84 84),Z689,Z689⟩,⟨Z1735,Z5660,Z1735,Z1735⟩,⟨Z2682,Z6522,Z2682,Z2682⟩,⟨Z3818,Z7491,Z3818,Z3818⟩⟩,⟨⟨(R Z941 u3 3),(R Z5346 u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1968,Z5781,Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6780,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4442 u96 96)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z4990 u96 96) u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1288,Z5486,Z1288,Z1288⟩,⟨Z2332,Z5998,Z2332,Z2332⟩,⟨Z3352,Z6945,Z3352,Z3352⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5102 u84 84) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5598 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6272,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3651,(R Z7235 u85 85),Z3651,Z3651⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5221 u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1763,Z5693,Z1763,Z1763⟩,⟨Z2706,Z6606,Z2706,Z2706⟩,⟨Z3866,Z7564,Z3866,Z3866⟩⟩,⟨⟨Z978,(R Z5381 u127 127),Z978,Z978⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R Z5810 u127 127),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R u121 Z2962 121),(R Z6806 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5414 u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5840,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6842,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5037,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1349,(R Z5512 u96 96),Z1349,Z1349⟩,⟨Z2401,Z6062,Z2401,Z2401⟩,⟨Z3498,Z7014,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z612 15),(R Z5135 u84 84),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1560,(R Z5620 u96 96),Z1560,Z1560⟩,⟨Z2643,Z6368,Z2643,Z2643⟩,⟨Z3716,Z7310,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),Z5279,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5724 u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2827,Z6731,Z2827,Z2827⟩,⟨Z4200,(R Z7652 u85 85),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4935,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1127 u85 85) u118 118),(R Z5432 u96 96),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R u108 Z2271 108),(R Z5862 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3199 126),Z6886,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5066 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5557,Z1386,Z1386⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6170,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3545,Z7084,Z3545,Z3545⟩⟩,⟨⟨Z663,(R (R Z5171 u84 84) u127 127),Z663,Z663⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5642 u96 96) u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2670,Z6438,Z2670,Z2670⟩,⟨Z3784,Z7434,Z3784,Z3784⟩⟩,⟨⟨Z909,Z5319,Z909,Z909⟩,⟨Z1921,Z5750,Z1921,Z1921⟩,⟨(R u64 (R u40 Z2895 40) 64),Z6758,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩,⟨Z4376,Z7757,Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4977,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u57 Z1242 57),Z5457,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5970,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6916,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5087 u84 84) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1407,(R Z5585 u127 127),Z1407,Z1407⟩,⟨(R u121 Z2547 121),Z6224,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7179,Z3593,Z3593⟩⟩,⟨⟨Z699,(R Z5190 u84 84),Z699,Z699⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨Z2686,Z6536,Z2686,Z2686⟩,⟨Z3825,(R Z7503 u85 85),Z3825,Z3825⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5350 u96 96),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1975 u118 118),Z5791,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2950 121),Z6785,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z5001 u127 127),Z287,Z287⟩,⟨(R Z1312 u58 58),Z5491,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2342,Z6018,Z2342,Z2342⟩,⟨Z3372,Z6956,Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5116 u84 84) u96 96),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1485,(R Z5602 u96 96),Z1485,Z1485⟩,⟨Z2602,Z6298,Z2602,Z2602⟩,⟨Z3670,Z7249,Z3670,Z3670⟩⟩,⟨⟨Z758,(R Z5236 u96 96),Z758,Z758⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R Z5697 u127 127),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨(R Z2716 u84 84),Z6668,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3881,Z7586,Z3881,Z3881⟩⟩,⟨⟨Z982,Z5388,Z982,Z982⟩,⟨(R u57 Z2089 57),Z5819,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6810,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4670 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z987,Z5397,Z987,Z987⟩,⟨(R u121 Z2117 121),Z5829,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z6818 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,Z5016,Z294,Z294⟩,⟨Z1325,Z5500,Z1325,Z1325⟩,⟨(R u126 Z2377 126),Z6028,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z6972 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5121 u84 84) u96 96),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1499 u85 85),(R Z5608 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2612 u118 118),Z6318,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3679,Z7262,Z3679,Z3679⟩⟩,⟨⟨(R u76 Z795 76),(R Z5242 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u35 Z1821 35),Z5702,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6710,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4124 u84 84),Z7595,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4906 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5419,Z1088,Z1088⟩,⟨(R u108 Z2177 108),(R Z5846 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3071,Z6853,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),Z5045,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R Z5517 u96 96),Z1369,Z1369⟩,⟨Z2413,Z6094,Z2413,Z2413⟩,⟨Z3509,Z7055,Z3509,Z3509⟩⟩,⟨⟨Z635,(R (R Z5147 u84 84) u127 127),Z635,Z635⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R Z5631 u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨Z2657,Z6398,Z2657,Z2657⟩,⟨Z3738,Z7360,Z3738,Z3738⟩⟩,⟨⟨Z868,(R Z5297 u127 127),Z868,Z868⟩,⟨(R (R Z1897 u5 5) u39 39),Z5733,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2852,Z6737,Z2852,Z2852⟩,⟨Z4278,Z7695,Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4951 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,(R Z5437 u96 96),Z1197,Z1197⟩,⟨(R u108 Z2276 108),Z5869,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u64 Z3219 64),Z6891,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z436,(R Z5076 u84 84),Z436,Z436⟩,⟨Z1391,(R Z5565 u127 127),Z1391,Z1391⟩,⟨(R u108 Z2493 108),Z6182,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3563,Z7097,Z3563,Z3563⟩⟩,⟨⟨Z680,(R Z5176 u84 84),Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5648 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,(R Z6454 u85 85),Z2675,Z2675⟩,⟨Z3795,Z7453,Z3795,Z3795⟩⟩,⟨⟨(R Z914 u84 84),(R Z5326 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1928 40),(R Z5767 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6766,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨Z4400,Z7794,Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4982 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1271 121),(R Z5472 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5982 u85 85),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3321,Z6924,Z3321,Z3321⟩⟩,⟨⟨Z485,(R Z5093 u84 84),Z485,Z485⟩,⟨(R u76 Z1430 76),(R Z5591 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2560,Z6238,Z2560,Z2560⟩,⟨Z3632,Z7193,Z3632,Z3632⟩⟩,⟨⟨Z704,Z5201,Z704,Z704⟩,⟨Z1755,Z5680,Z1755,Z1755⟩,⟨Z2694,Z6562,Z2694,Z2694⟩,⟨Z3840,Z7523,Z3840,Z3840⟩⟩,⟨⟨Z971,Z5361,Z971,Z971⟩,⟨(R (R Z2024 u99 99) u104 104),Z5798,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2955 121),Z6793,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4692 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5401,Z992,Z992⟩,⟨(R u121 Z2125 121),Z5833,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),(R Z6826 u85 85),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z298,Z5026,Z298,Z298⟩,⟨Z1337,(R Z5505 u127 127),Z1337,Z1337⟩,⟨(R u126 Z2386 126),Z6038,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,Z6983,Z3454,Z3454⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5125 u84 84) u96 96),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1544 126),(R Z5612 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u35 Z2623 35),Z6350,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3696,Z7290,Z3696,Z3696⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5256,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u35 Z1828 35),(R Z5706 u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2757,Z6716,Z2757,Z2757⟩,⟨(R Z4154 u84 84),Z7604,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4915 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,Z5423,Z1113,Z1113⟩,⟨(R u35 Z2207 35),(R Z5851 u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u108 Z3107 108),Z6861,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5050 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5528,Z1375,Z1375⟩,⟨Z2438,Z6114,Z2438,Z2438⟩,⟨Z3519,Z7068,Z3519,Z3519⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z5156 u84 84) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1614,(R Z5635 u96 96),Z1614,Z1614⟩,⟨(R Z2663 u99 99),Z6408,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3763,Z7401,Z3763,Z3763⟩⟩,⟨⟨Z882,(R Z5306 u127 127),Z882,Z882⟩,⟨Z1903,Z5739,Z1903,Z1903⟩,⟨(R Z2874 u87 87),Z6750,(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨Z4308,Z7733,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4957,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1224,(R Z5441 u96 96),Z1224,Z1224⟩,⟨(R u108 Z2280 108),Z5954,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6898,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5080 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1395,Z5578,Z1395,Z1395⟩,⟨(R u57 Z2512 57),Z6196,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7135,Z3569,Z3569⟩⟩,⟨⟨Z684,(R Z5181 u84 84),Z684,Z684⟩,⟨Z1724,(R (R Z5652 u96 96) u127 127),Z1724,Z1724⟩,⟨Z2679,Z6494,Z2679,Z2679⟩,⟨Z3805,Z7466,Z3805,Z3805⟩⟩,⟨⟨Z926,(R Z5343 u96 96),Z926,Z926⟩,⟨Z1955,Z5776,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6771,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4416,Z7852,Z4416,Z4416⟩⟩⟩,⟨⟨⟨Z247,(R Z4987 u96 96),Z247,Z247⟩,⟨(R u121 Z1279 121),(R Z5480 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,Z5992,Z2323,Z2323⟩,⟨Z3339,Z6936,Z3339,Z3339⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5097 u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1461,(R Z5595 u96 96),Z1461,Z1461⟩,⟨(R (R Z2582 u54 54) u58 58),Z6256,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3645,Z7217,Z3645,Z3645⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5209 u96 96),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1760,Z5688,Z1760,Z1760⟩,⟨Z2700,Z6592,Z2700,Z2700⟩,⟨Z3861,Z7540,Z3861,Z3861⟩⟩,⟨⟨Z975,(R Z5372 u127 127),Z975,Z975⟩,⟨(R u40 Z2047 40),Z5802,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2959 121),Z6797,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4708 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5409,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2136,(R Z5837 u127 127),Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z6837,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z326 71),Z5034,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5509 u96 96),Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z6050,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z6999,Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z5132 u84 84),Z599,Z599⟩,⟨Z1553,(R Z5617 u96 96),Z1553,Z1553⟩,⟨(R u35 Z2633 35),Z6360,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3712,Z7298,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1859 108),(R Z5716 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2770 u85 85) u118 118),Z6720,(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩,⟨(R Z4184 u84 84),(R Z7634 u85 85),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4924 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u85 85) u118 118),Z5427,(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R u108 Z2222 108),(R Z5856 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6883,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5056 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R Z5541 u127 127),Z1381,Z1381⟩,⟨(R (R Z2452 u79 79) u127 127),Z6136,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3530,Z7074,Z3530,Z3530⟩⟩,⟨⟨Z653,(R Z5163 u84 84),Z653,Z653⟩,⟨Z1659,(R Z5639 u96 96),Z1659,Z1659⟩,⟨Z2667,Z6418,Z2667,Z2667⟩,⟨Z3780,Z7420,Z3780,Z3780⟩⟩,⟨⟨Z897,(R Z5311 u127 127),Z897,Z897⟩,⟨Z1914,Z5745,Z1914,Z1914⟩,⟨Z2878,Z6754,Z2878,Z2878⟩,⟨Z4364,Z7742,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5452,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5964,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6909,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z472,(R Z5084 u84 84),Z472,Z472⟩,⟨Z1401,Z5582,Z1401,Z1401⟩,⟨(R u121 Z2541 121),Z6210,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7173,Z3579,Z3579⟩⟩,⟨⟨Z692,(R (R Z5186 u84 84) u127 127),Z692,Z692⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨Z2683,Z6524,Z2683,Z2683⟩,⟨Z3821,Z7498,Z3821,Z3821⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z5347 u96 96),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5782 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),Z6782,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4992,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1302,(R Z5487 u127 127),Z1302,Z1302⟩,⟨Z2334,Z6000,Z2334,Z2334⟩,⟨Z3353,Z6949,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z574 76),(R Z5113 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5599 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2589,Z6284,Z2589,Z2589⟩,⟨Z3661,Z7240,Z3661,Z3661⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5222 u96 96),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1764,Z5694,Z1764,Z1764⟩,⟨Z2709,Z6618,Z2709,Z2709⟩,⟨Z3868,(R Z7568 u85 85),Z3868,Z3868⟩⟩,⟨⟨Z979,Z5383,Z979,Z979⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z5812,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u121 Z2963 121),Z6807,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4730 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5415,Z1076,Z1076⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5841,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z6845,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z362 71),Z5038,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5513 u96 96),Z1358,Z1358⟩,⟨Z2402,Z6068,Z2402,Z2402⟩,⟨Z3500,Z7039,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z615 15),(R Z5136 u84 84),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1566,(R Z5623 u96 96),Z1566,Z1566⟩,⟨Z2644,Z6370,Z2644,Z2644⟩,⟨Z3722,Z7318,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z851 65),(R Z5284 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨Z2830,Z6732,Z2830,Z2830⟩,⟨Z4232,(R Z7665 u85 85),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4936 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u118 118),(R Z5433 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5863,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z3205 126),Z6887,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5071 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R Z5558 u127 127),Z1387,Z1387⟩,⟨(R u40 Z2463 40),Z6172,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3546,Z7085,Z3546,Z3546⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5172 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5643 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6442,Z2671,Z2671⟩,⟨Z3786,Z7436,Z3786,Z3786⟩⟩,⟨⟨Z910,Z5320,Z910,Z910⟩,⟨Z1922,(R Z5752 u127 127),Z1922,Z1922⟩,⟨(R u40 Z2897 40),Z6761,(R u40 Z2897 40),(R u40 Z2897 40)⟩,⟨Z4380,Z7766,Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z4978 u127 127),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u57 Z1248 57),Z5461,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5972,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6918,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5088 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1409,(R Z5586 u127 127),Z1409,Z1409⟩,⟨(R u121 Z2548 121),Z6230,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7185,Z3594,Z3594⟩⟩,⟨⟨Z700,(R (R Z5191 u84 84) u127 127),Z700,Z700⟩,⟨Z1750,(R Z5671 u127 127),Z1750,Z1750⟩,⟨Z2687,Z6538,Z2687,Z2687⟩,⟨Z3830,(R Z7504 u85 85),Z3830,Z3830⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5351 u96 96) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5794,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2951 121),Z6787,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨Z288,Z5006,Z288,Z288⟩,⟨(R (R Z1313 u30 30) u58 58),Z5492,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2344,Z6020,Z2344,Z2344⟩,⟨Z3373,Z6961,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5117 u84 84) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1495 u85 85),(R Z5603 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2607 u118 118),(R Z6302 u85 85),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3671,Z7254,Z3671,Z3671⟩⟩,⟨⟨(R u15 Z761 15),(R Z5237 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),Z5698,(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨(R Z2717 u84 84),Z6670,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z4056,Z7588,Z4056,Z4056⟩⟩,⟨⟨Z983,(R Z5389 u127 127),Z983,Z983⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6812,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29925 ok29925)
