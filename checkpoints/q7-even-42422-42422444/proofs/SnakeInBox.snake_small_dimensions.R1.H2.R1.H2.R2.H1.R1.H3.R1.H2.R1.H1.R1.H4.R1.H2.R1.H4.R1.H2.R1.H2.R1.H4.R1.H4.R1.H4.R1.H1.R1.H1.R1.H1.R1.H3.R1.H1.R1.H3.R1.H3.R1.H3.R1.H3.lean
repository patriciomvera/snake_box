import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 1008892085149630492) (lf 2617548835) (lf 2617548835)) (node (lf 5973352457) (lf 9372063008604333998182) (lf 5973352457) (lf 5973352457)) (node (lf 110621361578709332299202606) (lf 7674737335355692335136) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 79174032212100) (lf 5100699655) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 1117019159478976552) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 7453232278088559411208) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 7674737340853250474026) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1144042956669141003) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 9372062976718496792620) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913288357932668928030) (lf 7305604284502109274124) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277079)) (node (node (lf 14698111123) (lf 136347495727128) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 9371981917422762115126) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805726957799) (lf 7969786154746709934100) (lf 135805726957799) (lf 135805726957799)) (lf 3391821))) (node (node (node (lf 1138823) (lf 774704900767711243) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 94563100622888) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921925) (lf 6051198663690790535176) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452463) (lf 7305703376888051138596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017446539126980612) (lf 136348770959412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1144008871808237612) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577667223) (lf 127555697967112) (lf 16577667223) (lf 16577667223)) (node (lf 1933532) (lf 972885284000301124) (lf 1933532) (lf 1933532))) (node (node (lf 10134659219) (lf 5100601368) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 1080969471201902644) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843297) (lf 882806691430170636) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 990879889489084564) (lf 1116978477548240924) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325167) (lf 1053947873035321408) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 7969714098252183502870) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 9060319272) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 131948911951912) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 6493929528659879837704) (lf 6375989323) (lf 6375989323)) (node (lf 132507192074417) (lf 7969930278730879074340) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 385055) (lf 131950455947340) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 8855301941074556616748) (lf 7449468971) (lf 7449468971)) (node (lf 2040025) (lf 8191246156226359771144) (lf 2040025) (lf 2040025)) (node (lf 3260675) (lf 7305793463174249873470) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1144008871808172056) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1117012562409111604) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709890896033) (lf 7231799298206673846292) (lf 123709890896033) (lf 123709890896033)) (lf 3440941)) (node (node (lf 10805829783) (lf 85768618278940) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 139646433263692) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245347) (lf 7674737329858134196246) (lf 131407546245347) (lf 131407546245347)) (lf 3391851))) (node (node (node (lf 1105927) (lf 981879282806915083) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 136347495530536) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223439) (lf 7674566185375712411656) (lf 6510223439) (lf 6510223439)) (node (lf 1666396739890462770) (lf 1071957877524906022) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 126450683117579) (lf 1695903) (lf 1695903)) (node (lf 62125695688745) (lf 8486511174787770613804) (lf 62125695688745) (lf 62125695688745)) (node (lf 122060556427466) (lf 6272559594774731063308) (lf 122060556427466) (lf 122060556427466)) (node (lf 3260685) (lf 8781587036667273412678) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 105559827677208) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819194011) (lf 1144040757645852724) (lf 12819194011) (lf 12819194011)) (node (lf 15772442819) (lf 6493992585651732906004) (lf 15772442819) (lf 15772442819)) (lf 3350935)) (node (node (lf 87045020344130017658339344) (lf 864776897073512476) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13222035588) (lf 9150666044325327929434) (lf 13222035588) (lf 13222035588)) (node (lf 16175177901) (lf 7305793443383040573466) (lf 16175177901) (lf 16175177901)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 85770966892555) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1053928081826021404) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9372063014101892137072) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 1044949473497317408) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 106507) (lf 119856096297012) (lf 106507) (lf 106507)) (node (lf 3020251173) (lf 1117024657037197352) (lf 3020251173) (lf 3020251173)) (node (lf 14564237461) (lf 7305676339897124077576) (lf 14564237461) (lf 14564237461)) (node (lf 16577781943) (lf 127555698294832) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940553) (lf 85765396856856) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564880016) (lf 1008906378532012084) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 140202833862875) (lf 7305631306099873546252) (lf 140202833862875) (lf 140202833862875)) (lf 3424537)) (node (node (lf 18143888236557) (lf 1144042956669141016) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070564040734) (lf 981890277923455040) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 135805324288167) (lf 7969849205141493235732) (lf 135805324288167) (lf 135805324288167)) (lf 3539277))) (node (node (node (lf 1204363) (lf 864776899422322716) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 1035922479140667432) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104516) (lf 7010429355525432049672) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9372026984762365821102) (lf 8191147092427720228900) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 95118293049477) (lf 1008906381149601846) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 8264961094718503436332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16577519767) (lf 7674701293364533772296) (lf 16577519767) (lf 16577519767)) (node (lf 1720444884563640382) (lf 972886383511928902) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 131948911853592) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 123151745384500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457315920) (lf 127555697999884) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260711)) (node (node (lf 1302559) (lf 7084324429206577840156) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 9150620994035402981440) (lf 4362592305) (lf 4362592305)) (node (lf 136355549880550) (lf 7969741119849947774998) (lf 136355549880550) (lf 136355549880550)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 128652189450280) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080963973643681832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (node (lf 132507057660081) (lf 828759099599880230) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187979) (lf 119856096378970) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1008900880974053420) (lf 11879702699) (lf 11879702699)) (node (lf 52232909905995) (lf 7969930263337716285448) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))) (node (node (lf 10256524826167014998022) (lf 119852807651352) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 1053965465221333044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976714698912) (lf 1044917586854330388) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309873)) (node (node (lf 12819095707) (lf 1116978477548339228) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 1144042956669141068) (lf 6644359235) (lf 6644359235)) (node (lf 130307900137643) (lf 7969930271034297679894) (lf 130307900137643) (lf 130307900137643)) (lf 3162479))) (node (node (node (lf 581639) (lf 94564711235595) (lf 581639) (lf 581639)) (node (lf 1333091880732491784) (lf 1117012562409111592) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 62128917192781) (lf 828752500516749320) (lf 62128917192781) (lf 62128917192781)) (node (lf 16510632114) (lf 7674737338654227218470) (lf 16510632114) (lf 16510632114))) (node (node (lf 1140957193) (lf 136348770959460) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 9371954890327439704108) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305051) (lf 7231790286609372577804) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 8191327260602071187536) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 123151745384472) (lf 48929945329673) (lf 48929945329673)) (node (lf 12752076954) (lf 1117024657037197364) (lf 12752076954) (lf 12752076954)) (node (lf 195719848542244) (lf 7969732111551181389844) (lf 195719848542244) (lf 195719848542244)) (lf 3260743)) (node (node (lf 123705863954589) (lf 9371810766343270563868) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503777987) (lf 1080987063388242016) (lf 15503777987) (lf 15503777987)) (node (lf 69826572574827) (lf 828753601639006240) (lf 69826572574827) (lf 69826572574827)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 9060024344) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 9150620974244193681436) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 6051162634893771505672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735759) (lf 7674593222366639472676) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155211) (lf 126450682724363) (lf 1155211) (lf 1155211)) (node (lf 3288702989) (lf 94563100688428) (lf 3288702989) (lf 3288702989)) (node (lf 14497120404) (lf 7674638242969750470664) (lf 14497120404) (lf 14497120404)) (node (lf 25233924214) (lf 7969885249331675054128) (lf 25233924214) (lf 25233924214))) (node (node (lf 7674638256168252833928) (lf 1035913683047514136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499315) (lf 1116992771199516724) (lf 1499315) (lf 1499315)) (node (lf 140202833862863) (lf 828753600296828940) (lf 140202833862863) (lf 140202833862863)) (lf 3244315)) (node (node (lf 2214830093) (lf 85765396955164) (lf 2214830093) (lf 2214830093)) (node (lf 17114341567) (lf 981890278594658368) (lf 17114341567) (lf 17114341567)) (node (lf 127008828350631) (lf 8191246162823429537812) (lf 127008828350631) (lf 127008828350631)) (lf 3440987))) (node (node (node (lf 1597587) (lf 1035913683047514123) (lf 1597587) (lf 1597587)) (node (lf 11544076450) (lf 1144008871808172072) (lf 11544076450) (lf 11544076450)) (node (lf 1495237412451287052) (lf 7674512142180183867400) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 972878685588357156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774704907479523466) (lf 105559827677191) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062946280693858444) (lf 9150404810258172526636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135254427353238) (lf 7674728314962298044424) (lf 135254427353238) (lf 135254427353238)) (node (lf 140203773386943) (lf 936859785516154954) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29138736029715) (lf 864785690750451736) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 131948912148532) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401054597152) (lf 7969885229540465754124) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424553)) (node (node (lf 6375612447) (lf 8633850931400998748188) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1053962166686400588) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355549880550) (lf 891813891356016662) (lf 136355549880550) (lf 136355549880550)) (lf 3457381))) (node (node (node (lf 11074084997) (lf 139646432772107) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 105559827677224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 5903651732698609958920) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919390896) (lf 855785095410728998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695889) (lf 123154362826848) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1116987273641558060) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 8191327221019652587528) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 1044949475913236548) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 128649974415384) (lf 100615985488019) (lf 100615985488019)) (node (lf 12886417590) (lf 126450683117620) (lf 12886417590) (lf 12886417590)) (node (lf 6913040483) (lf 6051252713483388846100) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 14966841503) (lf 819740900799725596) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1035947767908565082) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 6051252716781923729434) (lf 129207851638955) (lf 129207851638955)) (lf 3342703))) (node (node (node (lf 1630343) (lf 1116987274648551468) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1080987063388209192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 7674584199774221926408) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 7969930279830390702118) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 1080990361923141643) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 1116987273641754668) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101304989) (lf 7969660049559096819724) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 1071984269159415896) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1117012562409111576) (lf 1269787) (lf 1269787)) (node (lf 532525) (lf 8633941017687197483062) (lf 532525) (lf 532525)) (node (lf 56631493189671) (lf 7231871355800711905300) (lf 56631493189671) (lf 56631493189671)) (lf 3424585)) (node (node (lf 123708011454609) (lf 1053928081825824796) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973270597) (lf 9371999954911015813216) (lf 5973270597) (lf 5973270597)) (node (lf 69826572574799) (lf 882806692772347936) (lf 69826572574799) (lf 69826572574799)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 123154631229464) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 9150666010240467468316) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576127045770) (lf 7674476113383164837896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411994799) (lf 828755800930730020) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155085) (lf 128652189450292) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1035922479140732972) (lf 130304007577771) (lf 130304007577771)) (node (lf 16577716441) (lf 891813890416492552) (lf 16577716441) (lf 16577716441)) (node (lf 136905708339416) (lf 936853188446388286) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3422724115) (lf 1144000075715018776) (lf 3422724115) (lf 3422724115)) (node (lf 1466515) (lf 1008911876090232884) (lf 1466515) (lf 1466515)) (node (lf 14967070879) (lf 1044928581433901068) (lf 14967070879) (lf 14967070879)) (lf 3178785)) (node (node (lf 86322065875085) (lf 1008892084880736284) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117023) (lf 9150566950839874437184) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805189808295) (lf 1044949472692011028) (lf 135805189808295) (lf 135805189808295)) (lf 3211615))) (node (node (node (lf 872488965) (lf 94567328481320) (lf 872488965) (lf 872488965)) (node (lf 11544076420) (lf 123151745187880) (lf 11544076420) (lf 11544076420)) (node (lf 5436465223) (lf 8781316786604770230280) (lf 5436465223) (lf 5436465223)) (node (lf 202317723467824) (lf 7674737337554715590692) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 647185) (lf 123154362794060) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8265006130714777223212) (lf 4228259887) (lf 4228259887)) (node (lf 6510288921) (lf 8781532959386884407304) (lf 6510288921) (lf 6510288921)) (node (lf 140203706269886) (lf 127557308973136) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10182728842672787832836) (lf 94564711235608) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 119853479051316) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025179297) (lf 6124994653782087483412) (lf 123710025179297) (lf 123710025179297)) (lf 3195179)) (node (node (lf 4228112407) (lf 864776894657495068) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272032) (lf 1080987063388209228) (lf 106115624272032) (lf 106115624272032)) (node (lf 1630363545429098570) (lf 7969849206241004863510) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1144019866924613672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 6125039683181291503624) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 936849888703545382) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1053965465221333003) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 8855419034664868462636) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350219) (lf 5682263784414951669772) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 1044946177512521798) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 864791188308672536) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 139646433263668) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 7305631310497920057364) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 53328528777241) (lf 9371765730346996776988) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1144034160576069722) (lf 1613893) (lf 1613893)) (node (lf 1062978719843958954) (lf 828753601236353050) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3457393))) (node (node (node (lf 2751668233) (lf 100059182432267) (lf 2751668233) (lf 2751668233)) (node (lf 15772000427) (lf 136347495727144) (lf 15772000427) (lf 15772000427)) (node (lf 131955422773392) (lf 8781388844198808289288) (lf 131955422773392) (lf 131955422773392)) (node (lf 17114800375) (lf 828759099868315690) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436088337) (lf 1144040757645852683) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 9371981911925203976236) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701903) (lf 7305586270103599759372) (lf 69825498701903) (lf 69825498701903)) (lf 3277077)) (node (node (lf 10671595675) (lf 1053965465221333016) (lf 10671595675) (lf 10671595675)) (node (lf 368669) (lf 1053942375477182518) (lf 368669) (lf 368669)) (node (lf 13208400242012121219110) (lf 8191102047635353419796) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195211)) (node (node (lf 8265006124671624773776) (lf 981870487385358364) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973270537) (lf 1144042956669141092) (lf 5973270537) (lf 5973270537)) (node (lf 69826438324271) (lf 7305766425083811184672) (lf 69826438324271) (lf 69826438324271)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 8634085118581622439964) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061658427460) (lf 9150666053121420951658) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 110621361574202983892762670) (lf 7969885240535582031904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9195012228) (lf 9060319284) (lf 9195012228) (lf 9195012228)) (node (lf 26941055131685) (lf 1144040757645852712) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 7674593206973476683784) (lf 6107586579) (lf 6107586579)) (node (lf 2089207) (lf 1044943976610185258) (lf 2089207) (lf 2089207))) (node (node (lf 14026940557) (lf 1117024658312331376) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 864791188308672564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12913288357382577569822) (lf 6051252709085342334988) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293463)) (node (node (lf 8043492070650799079562) (lf 139646433263640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 9371999931821271629878) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407277777095) (lf 891813891221798932) (lf 131407277777095) (lf 131407277777095)) (lf 3440973))) (node (node (node (lf 1204359) (lf 85770967089180) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 981879282806915112) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 6124985639985762959368) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762366017742) (lf 7453277329477995986980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81000834017453136196747268) (lf 139646432870407) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577765) (lf 7084369473998944649260) (lf 130304007577765) (lf 130304007577765)) (node (lf 16577716423) (lf 1071957875511640072) (lf 16577716423) (lf 16577716423)) (node (lf 2089087) (lf 127556503666756) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 123151745089560) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1116998268757737524) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690018385) (lf 891813890684928012) (lf 53332690018385) (lf 53332690018385)) (lf 3162407)) (node (node (lf 990879889489084556) (lf 1144000075715117084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325151) (lf 1080969471202197568) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 1044923084546768918) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 5100601355) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 136347495333928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 828744803935240200) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 1044949473765752868) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647199) (lf 136348770959436) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 9150449846254446313516) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 1044943974328483848) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 7674728344649111994430) (lf 3318163) (lf 3318163))) (node (node (lf 30238247673875) (lf 100059182432280) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 1144034160575987764) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622460577) (lf 7305586274501646270484) (lf 123709622460577) (lf 123709622460577)) (lf 3178801)) (node (node (lf 12819112095) (lf 1035913683047710748) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1117019159478976588) (lf 5033730115) (lf 5033730115)) (node (lf 131407546245323) (lf 7969885235038023893014) (lf 131407546245323) (lf 131407546245323)) (lf 3441003))) (node (node (node (lf 73735) (lf 1008900883591462956) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 139646433067048) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7583965263) (lf 7969714090555602108424) (lf 7583965263) (lf 7583965263)) (node (lf 2023651) (lf 7305793449980110340134) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 128649974808587) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 8634085127377715462188) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060556427418) (lf 6493920523659648335884) (lf 122060556427418) (lf 122060556427418)) (node (lf 3293453) (lf 1044953874094030918) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 1053947873035026456) (lf 48929945346057) (lf 48929945346057)) (node (lf 12013887643) (lf 1080992560946430004) (lf 12013887643) (lf 12013887643)) (node (lf 15772442787) (lf 828752501322055700) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 87046200935750735069642768) (lf 8486367050803601473564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 131957302050988) (lf 7674737332057157451802) (lf 131957302050988) (lf 131957302050988)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 100064618266635) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1080949679992897564) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 1071984265401319456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221195) (lf 123154362794036) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1144046255204073512) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672917) (lf 828759097586614280) (lf 14832672917) (lf 14832672917)) (node (lf 2023607) (lf 7305766433879904206896) (lf 2023607) (lf 2023607))) (node (node (lf 11879587985) (lf 819740897712504856) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 100062269456436) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101321423) (lf 828752500785184780) (lf 15101321423) (lf 15101321423)) (lf 3490073)) (node (node (lf 15944730714125) (lf 1117024657037197336) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575607) (lf 1035933474257207360) (lf 12953575607) (lf 12953575607)) (node (lf 128108608413863) (lf 7305793440084505690132) (lf 128108608413863) (lf 128108608413863)) (lf 3342673))) (node (node (node (lf 1335435) (lf 864776894657298443) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 1053936877918584872) (lf 55528894275589) (lf 55528894275589)) (node (lf 12248998395249496195084) (lf 7231790284410349322248) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9372026984762097385646) (lf 1044931881579446308) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6346382602072256233604) (lf 100062269456395) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 819749696892747820) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135254830153926) (lf 7969849198544423469064) (lf 135254830153926) (lf 135254830153926)) (node (lf 1720444884563509310) (lf 999907981276201030) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 136347495235608) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 6711509044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457315872) (lf 7305793435686459179020) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309863)) (node (node (lf 2214846491) (lf 774704902915325980) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 9150639008433912496192) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355549880550) (lf 7305703369191469744150) (lf 136355549880550) (lf 136355549880550)) (lf 3375461))) (node (node (node (lf 4630814725) (lf 131950724382760) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427555) (lf 105558217064488) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448523) (lf 7674521149379438624776) (lf 14027448523) (lf 14027448523)) (node (lf 132506789224625) (lf 7453277330577507614758) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187975) (lf 1035947767908483083) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 94564711497772) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 8191291192222633558024) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 1044943978355015748) (lf 3514795) (lf 3514795))) (node (node (lf 10256632912558071889926) (lf 123151745187864) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076626847213796245654) (lf 1080987063388209204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1013431976446263456) (lf 6051225691885624573972) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391797)) (node (node (lf 14966579355) (lf 1144000075715215388) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1117024657037197388) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 1044949472826228758) (lf 131407411962059) (lf 131407411962059)) (lf 3260783))) (node (node (node (lf 1122439) (lf 1035922479140667403) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1144034160575987752) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 7231862342004387381256) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 7969885243834116915238) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 139646433263623) (lf 2214731789) (lf 2214731789)) (node (lf 62125695639569) (lf 1035922479141126188) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810651) (lf 7305577262904345001996) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 1044953874765119568) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 131948912148504) (lf 48930482233353) (lf 48930482233353)) (node (lf 11946770586) (lf 1144046255204073524) (lf 11946770586) (lf 11946770586)) (node (lf 1603336999258325028) (lf 8191093040436098662420) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293511)) (node (node (lf 123708011454623) (lf 1008892084881031196) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 1144037459110953056) (lf 15503843527) (lf 15503843527)) (node (lf 62129856929871) (lf 7305658338692754096160) (lf 62129856929871) (lf 62129856929871)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 94567060045848) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8855491083462813499420) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 7231754255613330292744) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735727) (lf 7969741127546529169444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 128649974415367) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 981879282806980652) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14765555860) (lf 7969786148149640167432) (lf 14765555860) (lf 14765555860)) (node (lf 206716307161176) (lf 1044943977012838448) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 1053928081825431576) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1144014369366392884) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862815) (lf 7305658327697637818380) (lf 140202833862815) (lf 140202833862815)) (lf 3277083)) (node (node (lf 10477894764999764770828) (lf 864776894657396764) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691372703) (lf 8486484164185122619456) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805726941383) (lf 1044943975133790228) (lf 135805726941383) (lf 135805726941383)) (lf 3473755))) (node (node (node (lf 1597603) (lf 1053928081825431563) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 105557411659816) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920055308) (lf 7969660047360073564168) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723713616) (lf 127555698196516) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 774704907278172292) (lf 105559827677195) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 9371765739143089799212) (lf 1433647) (lf 1433647)) (node (lf 135254830006422) (lf 7969876220142187741192) (lf 135254830006422) (lf 135254830006422)) (node (lf 140204243271902) (lf 972888582535184458) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 29139004497941) (lf 94563100622872) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 136347495530548) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025212113) (lf 1044943974596919308) (lf 123710025212113) (lf 123710025212113)) (lf 3457321)) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1117012562409111628) (lf 106115288670369) (lf 106115288670369)) (node (lf 16644964585) (lf 936849887629803542) (lf 16644964585) (lf 16644964585)) (lf 3506533))) (node (node (node (lf 13221568645) (lf 94567060111404) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1053947873035026472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 7231817306008113594376) (lf 13893198023) (lf 13893198023)) (node (lf 1085497268139327664) (lf 882806693175001126) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302667) (lf 123152013983755) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1144008871808434220) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 1044953869933281288) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 8781587035567761784900) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 131948911951896) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 128649974808628) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 6125039689778361270292) (lf 7181475939) (lf 7181475939)) (lf 3408183)) (node (node (lf 1318945) (lf 8486322014807327686684) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1053962166686482522) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458690250) (lf 6125039693076896153626) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3375473))) (node (node (node (lf 1122313) (lf 1116987273641295883) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1117015860944044072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353681) (lf 7969732104954111623176) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800679) (lf 1044949473899970598) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 1117019160485757030) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 1144008871808630828) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1810589) (lf 8191020978444014092300) (lf 1810589) (lf 1810589)) (lf 3178773)) (node (node (lf 10404098780955983101962) (lf 1144034160575987736) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532509) (lf 9371810780636921724982) (lf 532509) (lf 532509)) (node (lf 65428391780423) (lf 7305658332095684329492) (lf 65428391780423) (lf 65428391780423)) (lf 3457353)) (node (node (lf 864779649745649808) (lf 1080949679992700956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4765294601) (lf 9150666047623862812768) (lf 4765294601) (lf 4765294601)) (node (lf 69826572574767) (lf 891813892027105312) (lf 69826572574767) (lf 69826572574767)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 126450682494987) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 9372062967922403770396) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 5534689829625983565832) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773485263) (lf 1044928583044513828) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42334217805837) (lf 131948911951883) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1053936877918650412) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967054487) (lf 936849886690279432) (lf 14967054487) (lf 14967054487)) (node (lf 136905708339384) (lf 891820490707484740) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1812127763) (lf 94560953106456) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 105559827677236) (lf 3557072917) (lf 3557072917)) (node (lf 17114587343) (lf 828759097855049740) (lf 17114587343) (lf 17114587343)) (lf 3211553)) (node (node (lf 88521223348365) (lf 85768618180636) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 9371927879724791709760) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394310) (lf 1044953870738587668) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 3489988619) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 6711312424) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 5903633718300100444168) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107241) (lf 7969885242734605287460) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 385035) (lf 6711509003) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 864785693166534700) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 7453376393276635529224) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148553160883421374) (lf 1071971072872398928) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10537312403) (lf 1035922479140667416) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 1035947767908483124) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025113761) (lf 6493929535256949604372) (lf 123710025113761) (lf 123710025113761)) (lf 3244331)) (node (node (lf 6375596055) (lf 85767007666204) (lf 6375596055) (lf 6375596055)) (node (lf 106115624206496) (lf 1117015860944044108) (lf 106115624206496) (lf 106115624206496)) (node (lf 1630363545429098538) (lf 7305793441184017317910) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 94567060308012) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 123151745384488) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 828750301493461000) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 1080987064931844192) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350171) (lf 5903624713299868942348) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 7969930297422576746566) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 1008906378532012056) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644571321) (lf 1053968763756265524) (lf 16644571321) (lf 16644571321)) (node (lf 15772475619) (lf 7969714097152671875092) (lf 15772475619) (lf 15772475619)) (lf 3244351)) (node (node (lf 53330676293661) (lf 864776895462899740) (lf 53330676293661) (lf 53330676293661)) (node (lf 5167947843) (lf 9150621008329054142554) (lf 5167947843) (lf 5167947843)) (node (lf 1071985919098699946) (lf 7453250302382673575962) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 105557411659783) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452195) (lf 139646433263656) (lf 11745452195) (lf 11745452195)) (node (lf 1080987069898670224) (lf 828753600028393480) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130791) (lf 7305703380186586021930) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 1080992560946429963) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 9150638997438796218412) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701855) (lf 6051225687487578062860) (lf 69825498701855) (lf 69825498701855)) (lf 3162391)) (node (node (lf 10537361555) (lf 1080987063388209176) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 1080963973644058678) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 7231916391796985692180) (lf 131407277777123) (lf 131407277777123)) (lf 3244363)) (node (node (lf 1008911880453079184) (lf 8634058096983858167836) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973352517) (lf 1144046255204073572) (lf 5973352517) (lf 5973352517)) (node (lf 69826438291535) (lf 7305793446681575456800) (lf 69826438291535) (lf 69826438291535)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 9059893259) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 9150593952646429409308) (lf 3422855203) (lf 3422855203)) (node (lf 1477229061658427400) (lf 9372026982006338224234) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 132507192090855) (lf 1044943975939096608) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9664798854) (lf 5100699659) (lf 9664798854) (lf 9664798854)) (node (lf 3288703019) (lf 1117021358502264872) (lf 3288703019) (lf 3288703019)) (node (lf 14832836805) (lf 7969741112153366380552) (lf 14832836805) (lf 14832836805)) (node (lf 17114783927) (lf 882806693846089776) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715081) (lf 85764591550488) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880044) (lf 100060658843700) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101321435) (lf 6125039685380314759180) (lf 15101321435) (lf 15101321435)) (lf 3326231)) (node (node (lf 1286173) (lf 1117019159478976536) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923834398) (lf 9150666024534118629430) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 131407277777063) (lf 936849887495585812) (lf 131407277777063) (lf 131407277777063)) (lf 3457357))) (node (node (node (lf 1335431) (lf 85765396856843) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 1008900880973791272) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 6493920521460625080328) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762366017710) (lf 7674638258362913259556) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95117487743109) (lf 139646432870411) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 819749695282135084) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966907031) (lf 7231979435594699227144) (lf 14966907031) (lf 14966907031)) (node (lf 69826438225983) (lf 1071964475802632260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 6711214104) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1144019866924613684) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 909828289194442764) (lf 53332690018337) (lf 53332690018337)) (lf 3211559)) (node (node (lf 990878240020267148) (lf 774704901304713244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9371810785588483047582) (lf 1116998268758032448) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870067985174806694) (lf 828753600967917590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 123154362794024) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 139646432870440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 7010438362724686807048) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856721) (lf 1071984265669754916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 647215) (lf 139647305891916) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 9371810775139363586092) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 8781541966586139164680) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 7674737351848366751806) (lf 3326211) (lf 3326211))) (node (node (lf 30238650343447) (lf 105557411659800) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 123152013983796) (lf 135801968320663) (lf 135801968320663)) (node (lf 1013431976714764496) (lf 7969669061156398088212) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569)) (node (node (lf 14966595743) (lf 1053928081825628188) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1144040757645852748) (lf 5033746499) (lf 5033746499)) (node (lf 131407546245291) (lf 1044943975268007958) (lf 131407546245291) (lf 131407546245291)) (lf 3457387))) (node (node (node (lf 188423) (lf 1008900880973791243) (lf 188423) (lf 188423)) (node (lf 1333088032240467976) (lf 1053962166686400552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6510223437) (lf 1044923083607244808) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 7674728331454972461094) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 131948912345099) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 8855446056262632734764) (lf 62125695672361) (lf 62125695672361)) (node (lf 999920078253801626) (lf 828743704692031500) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 1071984267951456326) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 1080969471201902616) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752142506) (lf 1117021358502264884) (lf 12752142506) (lf 12752142506)) (node (lf 1053968771877191842) (lf 7231862348601457147924) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3211591)) (node (node (lf 87046201075363972919787536) (lf 8633941003393546321948) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6912860231) (lf 9372063002007264231514) (lf 6912860231) (lf 6912860231)) (node (lf 1957999) (lf 828752502127362080) (lf 1957999) (lf 1957999)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 123154362793995) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 1116978477548732444) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 5682227753418909384712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 828753601907441700) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 352267) (lf 123154631229492) (lf 352267) (lf 352267)) (node (lf 3288703013) (lf 819749693805723692) (lf 3288703013) (lf 3288703013)) (node (lf 14765719748) (lf 7305703361494888349704) (lf 14765719748) (lf 14765719748)) (node (lf 2039929) (lf 7674728336952530599984) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 1008892084880637976) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1053942375476805684) (lf 1466419) (lf 1466419)) (node (lf 17114603743) (lf 8191093036038052151308) (lf 17114603743) (lf 17114603743)) (lf 3162395)) (node (node (lf 1946378253) (lf 1144050653250650136) (lf 1946378253) (lf 1946378253)) (node (lf 12953575599) (lf 1116998268757835840) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 7674728321559367811092) (lf 131407143526599) (lf 131407143526599)) (lf 3359067))) (node (node (node (lf 1597579) (lf 1008892087498440732) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 1080958476085461032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 7305577260705321746440) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9372022478413690945710) (lf 891813892295540772) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 702640716170477700) (lf 1053942375476805643) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062946280693907596) (lf 8486322023603420708908) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122060287819926) (lf 7305793433487435923464) (lf 122060287819926) (lf 122060287819926)) (node (lf 1720444884026638398) (lf 127556637884486) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 801725406134829203) (lf 139646432772120) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11437512780695877238806) (lf 126450682921012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457250336) (lf 7674728317161321299980) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3326247)) (node (node (lf 2214846487) (lf 774704904525938716) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 9372062987713613070400) (lf 106115691389105) (lf 106115691389105)) (node (lf 16108036326) (lf 7969786155846221561878) (lf 16108036326) (lf 16108036326)) (lf 3391845))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 981890277923356712) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 7969669054559328321544) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919587536) (lf 7969786164642314584102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302673) (lf 1053962166686400523) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1053936877918847020) (lf 12819243183) (lf 12819243183)) (node (lf 50033349713947) (lf 1044949471886704648) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 7674755369545411149892) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856673923078) (lf 6711312408) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653868811560468630) (lf 1117015860944044084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013430876934635680) (lf 6125012668180596998164) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3473717)) (node (node (lf 12819095703) (lf 819740899189112860) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1008926170010091610) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 8781587010278994346006) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))) (node (node (node (lf 1237127) (lf 1053936877918584843) (lf 1237127) (lf 1237127)) (node (lf 58826892337187) (lf 123152013983784) (lf 58826892337187) (lf 58826892337187)) (node (lf 6510223377) (lf 7305649318299359805448) (lf 6510223377) (lf 6510223377)) (node (lf 8523817079) (lf 1044943976341749798) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 139646433263627) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1053936877919043628) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832853149) (lf 7453151215494289850380) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 8781650092559614853200) (lf 3260687) (lf 3260687))) (node (node (lf 10330573011789929414664) (lf 136347495530520) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104465551409306) (lf 1144050653250650164) (lf 104465551409306) (lf 104465551409306)) (node (lf 195719848296484) (lf 6494001592850987663380) (lf 195719848296484) (lf 195719848296484)) (lf 3342663)) (node (node (lf 106113677893777) (lf 85768618475548) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 9150621011627589025888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929839) (lf 7305676353091263610912) (lf 62129856929839) (lf 62129856929839)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060319256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 9150638988642703196188) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 7305541231908302716936) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485287) (lf 8191102056431446442020) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1400971) (lf 128651921014836) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1008900880973856812) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960776175764) (lf 1044931879700398088) (lf 120960776175764) (lf 120960776175764)) (node (lf 25233924184) (lf 1044949474571059248) (lf 25233924184) (lf 25233924184))) (node (node (lf 1543675923) (lf 1080949679992307736) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 105558217064500) (lf 12282388627) (lf 12282388627)) (node (lf 14967070927) (lf 7453232280287582666764) (lf 14967070927) (lf 14967070927)) (lf 3326235)) (node (node (lf 88521223397525) (lf 85767007567900) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117047) (lf 8634058116775067467840) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805726941351) (lf 7674755343157132083220) (lf 135805726941351) (lf 135805726941351)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 1116978478555529244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 5100699688) (lf 11074289796) (lf 11074289796)) (node (lf 1695823) (lf 8191020976244990836744) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 7305766427282834440228) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 253969) (lf 1053947873035026443) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 864785691555921964) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 8191237149027105013768) (lf 1777753) (lf 1777753)) (node (lf 140204243271870) (lf 972891881070067792) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 29138736029701) (lf 981879282806915096) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015777091735) (lf 139646433067060) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025212065) (lf 1044949472155140108) (lf 123710025212065) (lf 123710025212065)) (lf 3522857)) (node (node (lf 4228112411) (lf 9371720694350722990108) (lf 4228112411) (lf 4228112411)) (node (lf 869299194036617376) (lf 123152013983820) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925227) (lf 972878684648833046) (lf 1925227) (lf 1925227)) (lf 3539301))) (node (node (node (lf 10000375941) (lf 94561490010123) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1080969471201902632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 891813892429758502) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 1035951068658057312) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 981879283478380588) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 1071984263790706696) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 1071984267817238596) (lf 3227913) (lf 3227913))) (node (node (lf 12282224791) (lf 136347495333912) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 131948912345140) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806339) (lf 828750302298767380) (lf 6778806339) (lf 6778806339)) (lf 3424567)) (node (node (lf 53328528793625) (lf 8633895967397272535068) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 1080983764853358682) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690218) (lf 828750302701420570) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3408241))) (node (node (node (lf 1677860873) (lf 1116987274916986924) (lf 1677860873) (lf 1677860873)) (node (lf 11745468587) (lf 1144037459110920232) (lf 11745468587) (lf 11745468587)) (node (lf 131956429430990) (lf 8191093033839028895752) (lf 131956429430990) (lf 131956429430990)) (node (lf 8523800631) (lf 8781587019075087368230) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957257) (lf 1117019159478976523) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8634112148975479734316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1044916486805815308) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 123152013983768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434221) (lf 1144014369366573110) (lf 434221) (lf 434221)) (node (lf 61029808136231) (lf 7674593213570546450452) (lf 61029808136231) (lf 61029808136231)) (lf 3490121)) (node (node (lf 1008894837821505680) (lf 1116978477548535836) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973352519) (lf 1117019159478976612) (lf 5973352519) (lf 5973352519)) (node (lf 69826438324327) (lf 936849888300892192) (lf 69826438324327) (lf 69826438324327)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 136348502523928) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 94561490010152) (lf 55528088969251) (lf 55528088969251)) (node (lf 1053962173196812426) (lf 5682263782215928414216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773485231) (lf 828759099465662500) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 80999653353768227677749252) (lf 136348502523956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 1080958476085526572) (lf 130303739125925) (lf 130303739125925)) (node (lf 16577667271) (lf 972878683709308936) (lf 16577667271) (lf 16577667271)) (node (lf 136905708208312) (lf 909834889216999492) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3422740499) (lf 3489988632) (lf 3422740499) (lf 3422740499)) (node (lf 1387137825643986964) (lf 1035933474257109044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17114587295) (lf 7305703363693911605260) (lf 17114587295) (lf 17114587295)) (lf 3244321)) (node (node (lf 121506840682637) (lf 1053928081825529884) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292319) (lf 1008911876358930496) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266394278) (lf 828750302432985110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 100059182333963) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 126450682724392) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 6051207670890045292552) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 1044943976207532068) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647179) (lf 126450682920971) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 8486367059599694495788) (lf 3154468903) (lf 3154468903)) (node (lf 8120901657) (lf 7674737322161552801800) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 127557845844056) (lf 3195139) (lf 3195139))) (node (node (lf 10537312389) (lf 1053936877918584856) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 1053962166686400564) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709890961617) (lf 828744804740546580) (lf 123709890961617) (lf 123709890961617)) (lf 3309867)) (node (node (lf 6375858207) (lf 981870486713958428) (lf 6375858207) (lf 6375858207)) (node (lf 106115221553312) (lf 128649974808652) (lf 106115221553312) (lf 106115221553312)) (node (lf 1630363545428901930) (lf 7674728322658879438870) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 94563100622859) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 128649974612008) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 7231844327605877866504) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 999900283486847014) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 1117015861950873696) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 121510733373595) (lf 6051198665889813790732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 8191291226307494019142) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 1144014369366392856) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819259563) (lf 1080990361923141684) (lf 12819259563) (lf 12819259563)) (node (lf 15504007363) (lf 1044923084412551188) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 53328528744465) (lf 8043645193033766928412) (lf 53328528744465) (lf 53328528744465)) (node (lf 6778626117) (lf 9150639022727563657306) (lf 6778626117) (lf 6778626117)) (node (lf 16175177963) (lf 7674611231267590848538) (lf 16175177963) (lf 16175177963)) (lf 3506545))) (node (node (node (lf 79174032212100) (lf 105562176487476) (lf 79174032212100) (lf 79174032212100)) (node (lf 15771984035) (lf 1053968763756265512) (lf 15771984035) (lf 15771984035)) (node (lf 1080987069898670224) (lf 7231871349203642138632) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2040055) (lf 1044931881982099498) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 1117021359777448042) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 9371999926323713490988) (lf 132504104607917) (lf 132504104607917)) (node (lf 12913153249393756454942) (lf 6125012663782550487052) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211543)) (node (node (lf 14698127515) (lf 1117015860944044056) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 1144014369366769718) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108608643271) (lf 7305703368091958116372) (lf 128108608643271) (lf 128108608643271)) (lf 3342667)) (node (node (lf 1008911880453062800) (lf 9150566931048665137180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436383241) (lf 9150639029324633423974) (lf 5436383241) (lf 5436383241)) (node (lf 110620845065368920025317422) (lf 7674728328156437577760) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 85771235328007) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 9371954881531346681884) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658411016) (lf 9372063010803357253738) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 140203907735787) (lf 7969930276531855818784) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9664798852) (lf 119852807651339) (lf 9664798852) (lf 9664798852)) (node (lf 26941055131661) (lf 1144042956669141032) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832836757) (lf 1044926382142177288) (lf 14832836757) (lf 14832836757)) (node (lf 2023655) (lf 972878686393663536) (lf 2023655) (lf 2023655))) (node (node (lf 11879456905) (lf 774704900767711256) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 981884780365135924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025195727) (lf 828750301761896460) (lf 123710025195727) (lf 123710025195727)) (lf 3408153)) (node (node (lf 18143888236565) (lf 1117021358502264856) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 9372026953419035902006) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135805324288199) (lf 127555698065428) (lf 135805324288199) (lf 135805324288199)) (lf 3490125))) (node (node (node (lf 1597575) (lf 85771235524636) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 94564711235624) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 828743704423596040) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 7969786163542802956324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293082253) (lf 981884780365135883) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 8043600165833586163756) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577716375) (lf 7305766411889671651336) (lf 16577716375) (lf 16577716375)) (node (lf 1720444884563640414) (lf 936857586492899398) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 128649974317080) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 119852807847988) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332689952801) (lf 936849886958714892) (lf 53332689952801) (lf 53332689952801)) (lf 3227943)) (node (node (lf 990879889489035404) (lf 6715389547731715719196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 1144019866924908608) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 7305658333195195957270) (lf 136905372803303) (lf 136905372803303)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 126453166161960) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 864791188308672552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (node (lf 132507057856689) (lf 828755801064947750) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 81605370723245044590002182) (lf 119853479051275) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 981879282807177260) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 7674755336560062316552) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8781587032269226901566) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 5100699672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 1035951066443415604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1013431976714764448) (lf 8191029990041315360788) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244337)) (node (node (lf 10671579287) (lf 1080949679992504348) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 1080992560946430028) (lf 5570617411) (lf 5570617411)) (node (lf 130307900334251) (lf 7674755344256643710998) (lf 130307900334251) (lf 130307900334251)) (lf 3506539))) (node (node (node (lf 319495) (lf 94564711235591) (lf 319495) (lf 319495)) (node (lf 1333091880732508168) (lf 1080983764853276712) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7583965261) (lf 6493992579054663139336) (lf 7583965261) (lf 7583965261)) (node (lf 1859763) (lf 7969876236634862157862) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 136348502524004) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 9150593961442522431532) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960977551514) (lf 7010429357724455305228) (lf 120960977551514) (lf 120960977551514)) (node (lf 3162383) (lf 1071984268219891786) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 1116998268757737496) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752142490) (lf 1144042956669141044) (lf 12752142490) (lf 12752142490)) (node (lf 195719848542276) (lf 7674584206371291693076) (lf 195719848542276) (lf 195719848542276)) (lf 3227975)) (node (node (lf 106113677910173) (lf 9150449837458353291292) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 1053965465221365856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856929895) (lf 7305649331493499338784) (lf 62129856929895) (lf 62129856929895)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 85770966892568) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1144000075715608604) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 5903588682303826657288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 7453232293481722200100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 614411) (lf 6711312395) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 864785690750517292) (lf 26941055082509) (lf 26941055082509)) (node (lf 14765719700) (lf 7453277314084833198088) (lf 14765719700) (lf 14765719700)) (node (lf 206716307161176) (lf 7674737344151785357360) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027202705) (lf 85768618082328) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1080963973643681844) (lf 3691421747) (lf 3691421747)) (node (lf 15101321375) (lf 1044925282898968588) (lf 15101321375) (lf 15101321375)) (lf 3195163)) (node (node (lf 18143888187405) (lf 774704900767809564) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 8265123235300205346880) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 7674737328758622568468) (lf 131407143526567) (lf 131407143526567)) (lf 3391835))) (node (node (node (lf 1335443) (lf 85768618082315) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 7453151213295266594824) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974385) (lf 936849888569327652) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 1144014369366392843) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 8633895976193365557292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135254830153878) (lf 7453367386077380771848) (lf 135254830153878) (lf 135254830153878)) (node (lf 140204310388927) (lf 1071965575314260038) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1220629) (lf 94561490010136) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 128649974612020) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738332016672) (lf 7674737324360576057356) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408169)) (node (node (lf 4228128799) (lf 8486276978811053899804) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 119853479051340) (lf 106115691389089) (lf 106115691389089)) (node (lf 16644907238) (lf 882806692101259286) (lf 16644907238) (lf 16644907238)) (lf 3424613))) (node (node (node (lf 10000343173) (lf 139646432772103) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 1008911876090232872) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966989007) (lf 1044917586049024008) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367919587504) (lf 1044931881713664038) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1433745) (lf 1117012563684425818) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1080958476085723180) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275530) (lf 8781587002582412951560) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 126450682724376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1144037459110920244) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 828747003763834900) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 14966579351) (lf 8264961085922410414108) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 9371954915616207143002) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 1071984264730230806) (lf 131407411765419) (lf 131407411765419)) (lf 3309935))) (node (node (node (lf 1368199) (lf 1080958476085461003) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 1053965465221333032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553901350691461298487312) (lf 7453223270889304653832) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 1044946175365038118) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1053968763756265483) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1080958476085919788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1843421) (lf 7674512144379207122956) (lf 1843421) (lf 1843421)) (node (lf 3293455) (lf 1071984268622544976) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421438472) (lf 1008926169741606936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 532533) (lf 864791190724673590) (lf 532533) (lf 532533)) (node (lf 1892455) (lf 828753600833699860) (lf 1892455) (lf 1892455)) (lf 3408201)) (node (node (lf 123708011454621) (lf 1035913683047907356) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436399685) (lf 9150639026026098540640) (lf 5436399685) (lf 5436399685)) (node (lf 69826572574823) (lf 7305703374689027883040) (lf 69826572574823) (lf 69826572574823)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 123154362794008) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 9371999917527620468764) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 7453115184498247565320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411994831) (lf 1044926384021225508) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1663115) (lf 128649974415371) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 94564711301164) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967054535) (lf 882806691161735176) (lf 14967054535) (lf 14967054535)) (node (lf 136904835801273) (lf 1071984266475061296) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 1116978477548142616) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 981890277923356724) (lf 1466531) (lf 1466531)) (node (lf 17114587355) (lf 828755799320117260) (lf 17114587355) (lf 17114587355)) (lf 3522845)) (node (node (lf 88521223397517) (lf 981870486713860124) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117039) (lf 8855419045659984740416) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143297191) (lf 7969930269934786052116) (lf 131407143297191) (lf 131407143297191)) (lf 3162463))) (node (node (node (lf 1089541) (lf 1116978477548142603) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 119852807651368) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1044916486537379848) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 7674728330355460833316) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385041) (lf 1116998268757737483) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8043645201829859950636) (lf 3288719399) (lf 3288719399)) (node (lf 8120967257) (lf 1044942874816839688) (lf 8120967257) (lf 8120967257)) (node (lf 140204243140798) (lf 999913478834339920) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 83417800140907063963435012) (lf 1008900880973791256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 1008926169741606964) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025179345) (lf 5903633724897170210836) (lf 123710025179345) (lf 123710025179345)) (lf 3162411)) (node (node (lf 6375596059) (lf 819740897712701468) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 1053965465221333068) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076604459) (lf 127555698081814) (lf 61030076604459) (lf 61030076604459)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 819749693805658123) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1116998268757737512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 7674539163777948139528) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 909828290939273254) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 1035951066443415563) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 8634058105779951190060) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287405265141786) (lf 5534689831825006821388) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 7674755370644922777670) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 139646432870424) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644513974) (lf 136347495727156) (lf 16644513974) (lf 16644513974)) (node (lf 6778806307) (lf 7231844334202947633172) (lf 6778806307) (lf 6778806307)) (lf 3473719)) (node (node (lf 35736342732825) (lf 8855256896282189807644) (lf 35736342732825) (lf 35736342732825)) (node (lf 1017924579749298371) (lf 1117012562409193562) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1071986469458493610) (lf 7305631313796454940698) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3441009))) (node (node (node (lf 2751602697) (lf 1144008871808172043) (lf 2751602697) (lf 2751602697)) (node (lf 11611234467) (lf 131948912345128) (lf 11611234467) (lf 11611234467)) (node (lf 123159329751184) (lf 1044925282630533128) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986798647) (lf 1071984265803972646) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1117019160754192486) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 9150620983040286703660) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701915) (lf 8781316788803793485836) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 10404368998033136959498) (lf 1035951066443415576) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 434205) (lf 9371954895824997842998) (lf 434205) (lf 434205)) (node (lf 65427854647335) (lf 7969741118750436147220) (lf 65427854647335) (lf 65427854647335)) (lf 3162443)) (node (node (lf 1008911880453079196) (lf 1144000075715411996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436399625) (lf 1080992560946430052) (lf 5436399625) (lf 5436399625)) (node (lf 61030076833839) (lf 127555698163744) (lf 61030076833839) (lf 61030076833839)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 139647037456408) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 864785690750451752) (lf 29140078338083) (lf 29140078338083)) (node (lf 8634058124478159274122) (lf 5903624711100845686792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773452495) (lf 7231916400593078714404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000833945388945089052676) (lf 136347495333899) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 1116987273641361452) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564253847) (lf 999900281473581064) (lf 14564253847) (lf 14564253847)) (node (lf 1941725) (lf 936856486981271620) (lf 1941725) (lf 1941725))) (node (node (lf 5570224147) (lf 105557411561496) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 1053947873035026484) (lf 1499191) (lf 1499191)) (node (lf 9371954918371161129118) (lf 1044931879968833548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277089)) (node (node (lf 720662262378037388) (lf 1080949679992406044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325175) (lf 9150593972437638709312) (lf 17114325175) (lf 17114325175)) (node (lf 8781695141208057757862) (lf 7305631311597431685142) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 5100601351) (lf 4630585349) (lf 4630585349)) (node (lf 56628003266595) (lf 128649974415400) (lf 56628003266595) (lf 56628003266595)) (node (lf 5302214727) (lf 6124994647185017716744) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074449) (lf 8191264186018032074788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 385031) (lf 128649974611979) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 8633941012189639344172) (lf 4228243499) (lf 4228243499)) (node (lf 1843417) (lf 7969885227341442498568) (lf 1843417) (lf 1843417)) (node (lf 3227907) (lf 130857454469230) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 1116987273641295896) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 1080983764853276724) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890961569) (lf 7010438369321756573716) (lf 123709890961569) (lf 123709890961569)) (lf 3326251)) (node (node (lf 10805829787) (lf 1008892084880834588) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 131948912345164) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 1044942875756363798) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 981879285827190828) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 131948912148520) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 7305631303900850290696) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 127555698212902) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 1144037459715145824) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 1008900881242652716) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 1044949476047454278) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 1008911876090232856) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819259547) (lf 1117019159478976564) (lf 12819259547) (lf 12819259547)) (node (lf 15504007331) (lf 6125057704176870785044) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 53330676293657) (lf 8265006121918684200988) (lf 53330676293657) (lf 53330676293657)) (node (lf 5167947781) (lf 9371999951612480929882) (lf 5167947781) (lf 5167947781)) (node (lf 15906726061) (lf 936849887898239002) (lf 15906726061) (lf 15906726061)) (lf 3359091))) (node (node (node (lf 79174032212100) (lf 105557411659787) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 1080990361923141672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131956429430928) (lf 7305658325498614562824) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712130743) (lf 882806693443436586) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1144042956669140999) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913288357932669026334) (lf 828747003226963980) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3227927)) (node (node (lf 14698143899) (lf 128649974808600) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 9150620988537844842550) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608643239) (lf 7674638249566820237332) (lf 128108608643239) (lf 128108608643239)) (lf 3375437)) (node (node (lf 1335331) (lf 9371927859933582409756) (lf 1335331) (lf 1335331)) (node (lf 5973254153) (lf 9150666050922397696102) (lf 5973254153) (lf 5973254153)) (node (lf 110621361578709332567638062) (lf 1044942876427452448) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p33148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11642d2407f809a01fa376c0511e1d031e37680c69f2f01340358f96a0df01443cb4085819a0364042506d821e1134072506b821e41a622780e480fb009400e807ca0cf3fac0505045820e1bfe0358084810f014c04346f98f9a1be2375c063018e018c37587e30dfe41140a35065811a3ffa831c18503e51ee63f087b8a08f0f148235061876607ea7e6cfcd018d3eae15e8faaa0bf043c82d505d8eca1de63fa8778a0b7025416480e48837025c20d505985fe03927e7c10b03e929fe0638fcf0291107e04b841e94fb29f453f85e91505415e03782cb01c941560da808b20a908b6116836f05d91cae192872aa0ab046c829c3251ffd41460688308a09f00e4050504d8daa1cea825cfeb01391bc637880c6a093018c0af8148a08f16dc2085045863e09423c5c15f0f151b9e37380c6847308e412250438d2e0d523f0c7f70fc21982820c64b061140fe031825d007a01ea81ec6d50e8d40ee0af80f104be0adc395503987560bca7dbc1a9019a037c3528601070e18bc1d383088e57018c7ef879d0e56090c00780051f6d3f7e03186d90e063f7a7e6cfcd048d40de35283868ebb1f343ae50358c960c1a819c281060540c67e987109f8300540638fc10d7940be3ce873ca05b082c156502b82423eb23b6c7610ed940a61d686410611409e0cd8f549fd73fac0635025841608ba374c6e9018d408e80081e09f6708247d950218d1a0d5a80fc12100da07340ab4f9f80de3e7a137c08d04dd1e2e03180f1035a07840a38fd30e391b963c587610dc9407639e879d0dc5406e08082a106053fd6048810105423fd2363c6c70f15406616582508e671f6c3994f9f85963e7a80bc47f0a5540562618356a02719b4348478f8fee1e3a7a6c52b08fe1a4a3f4c7eb0fd11bbe37780c68e6f1cdc7a682eca02307bc1dd4fa381fe3e8a3fcc7fb0ff23e1a807c0191eb5403622880e4a017117428f4fad80da07347d645fb80ce1bb439480c70bf60922804c7f30e6d401e550836f158940160288f5aa00701ac08480848e4f1f8c39350018e3a1b563f186d49ff3019c12f8ff8810701ac02780829fff01940638fcf029d3ff6086854303f53fee02787969ff300ec03d46dd8fea1b727d3cfa705dd3fde77d87aa9feb015c0554fe3811a019c1038fe304e21c947f9c7f50e713f367e687269fe307bc1de4fef80ce3f8a7f6c1ab0312031c04f8feb8dce1fcc36d4fe98eda1b1e06386c70de13f9e37580c68ecf1f8c3b34fe58e561e743b54fe3840e09127f0c3c507cd3f7e03d8003028d3f760288f268e931d240634fdb813a0bb436e8fd98fea1d127ebc097089603927eacfcf018d3f2e7e580c69fa71f8c37f4fd1925217a44964fcf8dfe3f363f186ea9f971bb47a181468e931bbc17886c38d861d227e4c5f515313e8e048819b1f451bee3f986fa9f8f019401e80f102be3e9603d80c71f4a1b427d9c2d700de0ccc12847138f9a1c4a391cfb30e453f160d981469f871fcc391470f8fea1c3a7e0c7f50dd13efe38c81e29f7b03dc0f080c71f4a1c627ddc0cd06053ee609081568e031c043e687289f6f051c03d8fb58df63ece3f986d08deb1fd437a4fb18d861caa7d7c7fd0f831fdc3e04fad866a055a11cc72b018e1b0c37742318462007411c4fab840e090a7d4c2ed1f4f031c3a18fa58fe61b9a7d1c05501553e8603782d71f3f082412847d9900218d4364c6c90fb13e7633686cf0d513e6e00f8033045d3e660298f0e9f2f03f40404f95895e12c422c8f149dff19b477f4f938c1a1ad23acc4b708d63d9a366c6cd0eb13e46260869c9f1f084c10a86689f1b153c2d246cf8d9e1fe27c5c1d90a553e26337868e9f0f19b43554f858fce1d2e3fb874a8d9f1b3c3f286929f0719fc1a7869c9f0319b43494f7f9e7600d27bec6750d551d463fd87509ef70dbc54b470b8cf21ad2365c6cb0e153de602d82328f1b1fec3c64f778b4e1a627bac1ef0a993dce1b38369062e09fa7b8c30105f203927b7c63b0d413db601780310ac93dae10c82d504fd3da6168827e9ecf1a3c7b2c52908ff1fa43f587a288eb11d4068847e9ec719d41be8328841b0834105836a9ec30d9c1b5809504160b4c13f4f5f87220d9a7aec4a502593d662778f589eb701ac0414f5983ee07d40e183b69e430f447904f57812e114c1e8841e9eab048409f4f538afa19a27a8c13f005e08d27a7c7231e9b1fcc3a14f4b81a203840fa4f4987ea330a7a3c0710d0e0fb27a2c7691e871f343804f4187da3cfe2be85870cd13cf606b80dd00693cee106820f0cd13ce634384ad00e2114c1f6407f80d6043403f4f378c9a194c1678f3588ba0392799c663095d3cc627b852c9e5f07040fa4797820a3c9a0fec7f30f2d07de0fe80cd03ed3cb633c869c9e57113c23e4f2980d6041c0404f2780d60202792c10b07660c22791c2cf0c553c8604b8453082d3c7e2a086a09e3b14cc3504f1b838a07d429a86a09e3312bc25686871e2d3c3604b83cd1e193c5e2268f1580e20f2c1f64f13838a14ec227851e9e2301ac22683ec9e1f01ac084807e9e1b112c20b4f0b8ce212ec3494f09881616f2783c6910ad23c163f387ad8fee1eb2781c40b09a93c062cb8ef49dff1a443548efd8fca3bee3fd87f89df312dc34a4ef78ce21a4a77ac21105a20962779c23d04c52eee233846b1775) (ReplayFast.packedGroup 6 0x1f9c349516189da457e0be84e2a2bb195c349514b83be14c28a0c3d90acd170e8a586a10b861e4c3df9140a2a713c44485135811e02342de505985ee4162418c61301c9170e2e1913511ae143427786a122a61784465886b09c60de40be8830a2b71fa477b45c3a26a235c2779153119614242e184e0a2ab1f1c3c391548b8744d446b850922b61a0c35985c30d41456e85284570c4e0b6c8acc6830d6d455e047808922ab119c2175153a26a235c277808b011e134c27a8683097e12ac2a28f170919454617e83baa29f09e42ea5135a29644d4350514d84f20d928a5c4f3112320c41bb8890a2930bf43285135a26a451e47891458bc244ea89ad1352281450e047808922654506470913d11de44fe2ef913aa27b023c0469128a26b023c04487c70f0e44d289dc86b22730dd444851378fd21f0a89ac8bd226711a4217513183a60eea897c7e90d2544b61c886b4a257113c23980e4a253154c2df512780ce1dac3b38fb11fce002c1225125811e110c3735123812203fc0725121803608ba3dcc7b90af1447e02c80aca1af016c11a5069821a435a7a2c1c5021a41a23f9c0650fe63d140a7511d831e027288dc2b907560e0a88cc55b0ba5445e15c83ab0dde44563af8382a22703b421280451f8d444627881a6a21f13a40c1801b0159443602680aca217145427051098d061ad2883c107010d44160e38156a20706e41928146a20313a428284e0a1ff14f435050918ac642422c9c58d0b2619a287ec5650cd143ee04881a4a1f313cc35050f787a619a287ac44d07d943ce30886b286370c6c09b50e9820243a2391c201207e1c8c1215041821e4102878c43b0dcd43be29d81faa1db1a0c28686b6a1d7016c7aa50e98542015c05750e7839e055a872c62f0bf93efe37d8fbea1c71774870c6070bad437e1678641060d41d60369074a1bb192435050db85823f9a86cc0e308ed435e29d81f8a1ab0e94869c31106d543462f082aea19f0e3c07250cd859a074483550cb83a23cd2864c60901c9431e2ef82aea12f07340369096a18b15bc1f650b188ba42c279ac2db1e69430e37b86dea18317742ec5001a002078a858c6b1216142fe7e98148a11f03dc0c78041050e423a85ecf3b04691b060a48f430d8142ee2268476a173191435050b780660f8282ad0550d4142d60a486fb0de542ce3738fbea1630b6c31550af829240c40ba50ad804a08ba39cc0f3056a023414380390e7142ae15386a0a1530c7c1a850a7875e0d42852c6830d65428e2ef82aaa1431ac416d83a4a13f0f2c1f0509d820602ba847c09d203a09c239bc08d0506080c39b507d879e00d2836c10d03e9419e1e78668a0ab015c15380aea09f01ec7da8fc4a0931a0c28686b2a08f013c793503b8f4e14a281cc2b704b63f327f6c4f303453f360768043051e3f327f1c10d08ed3f8634b85b09fb701540cd908e8dd701bc3754fb788923eda39bc2b50e6d3f360448fda9f8f0224833423980ce08e27acc0671f9917ee16285fa9ea303ac7f64f4180e23d027a4c1ad1f8d3ce679c84ae8ff70ae481c47f7811e411a3fac2c320a91fce2208fe08fd713cc7ac47e380b63d423efc1ad20f9020603880808fb701c483647d1835a41223e7c1ad20751f36044904e8f930af47f147c588023d2203dc06300f505ce04581728487019c12140a181120282051c089014509c6046827082eb022c0ba4177811605da04ec0890139103e047840e87cf01a41f3424980ce0922122c0670489091e0338246829f01940a7414980ca05220a5c06502950536032814c828f01940a3440d811e103204fc089013d1eee234842884e702341394411811e10423d7c7eb0f751dc63f587708eab1fac3aa47318fd61cc2384c7eb0e111ea63f587ae8f031fdc3c046bf8fc61afa37bc7e30ded1b9e3f986e68eef1fcc3e447638fe61dda3a7c7630e9d1cd63b187348e2f1d8c38b47a78f521e9a3cac7a90f291e1e3d487868eeb1ea43ba47bf8fb61f123dec7db0f791e163ed87848ee71f6c3b947b18fb61ec2330c7fb0cc11ede3fd87be8f3f1fec3db47618ec21f423cec7610f3d1e6e3ce87ce8e431f343cd471f8f9a1c7a35ec7f50d791b163fa87208cc31f7c33040158d8a0052360c6c100291afe35f80148d7b1af400a502381e2018c811509b836a0afc1c14fab80ce3eaa7e2c11b00ca3f12849c1ab2125406603790189f2319f47c84f6b812a3daa7b4c0951ed1105e04b84168167024405940af812202ba780c06f1e01094603782508833025c20c441d812e107212cc06f04b10956037825484a701bc129425780de095a13fc09504fd0fb603883ec82af01b40ab40ab812202aa058c0910161060e04981829eef19ec7bb509980a61e5a77ac06f1de9425e16d900c8e6f1cdc1385023a04601ea84ac1c11f7301b47dc50938116045c0c38172a123158401a4ff981e63fe2847c0ff015b0244056506380da07040ab473d857203dc1d582ec8e7309c439c873d0fea1e743a286e305da02741d390629fb33f6439c508d804600c41f6508b8c7e42262a1847ca10f071429c81f4a10b139c28f50838bbe0ab2840c6070d711d7e3ce875e8efb1d843be470d8fe61c3283fc08901da0a3c021809ca0fb04540ac8146a0f7024c0e5906aa0f3048c01a5077844e3c1a83ac1c101c941ce16a862ca0e3)) (q (ReplayFast.packedGroup 6 0x574612529b80e201b42585299898201c4036867d096122a645488d5047a21126aacd3d1aaa309c036806b1b3b05646214d5580da34f40358c5a9a7b35540af81651a7935566aa815b1b394a5e1248701029d4a560ad8db2a077121c35048038d5640ec4014c9584b63252949c07100de18342d1529187220eea947c4ed0d414a36037806d073e4a2e188834ca513326c943c3f31d3d4a16037806b18f639241308e0ca5070374940c0cb08ed49fe12f825d1c3949f6038806b19320974716527b802e009411a521f81ba032c90f527989ba105a88dc1af223549de15b8238a4eb0c441b35273840249c61628244a4df13cc246526d80a63d6a79ecf3d07d949ae22d83eca4d3162c8f0526781c203440fd526581a2033c358862ca4c71a1435a5261857603b47f3525f9f1e094292ec4cb02ed496e0d9811b029d496603281bb0ddd495e1ea8668a4ab007409f5253819603241e6805d0069486615e824899531a8c3588ca907560e12902c1b9029d42be0d9811b030e056485751ef8ec217f22c6d2050bf90cf6286904921da12fc90491ef2432151484a833d0956123478b858d0cd149463df8792a49f01bc129802b01c949363f387ad0acd492e33c870b0c761a62924c60d248f1a0435952458d1619a2921c67f0b5a1a62920c65d063948fe2a98566a47b13c42a4523b8d0a0e5435b523989c2170c259523787ba159a7c2d2370f6215a432a865d0d223e1418e52378e9a1fb418e86590d2148d60e19194861713dc185865b0cae48ce2dc8faf0d4d0c2e27b830b099d48c63ea8638a45f15442b38429245b1e1c3d9522b8d1612aa8bed17d0b71133e27b84ce9d5f179c2ac85b89d4b0b7431a4ca39d4a328c1f98eaea45331ec72983f31ca9489e7238e570b6e3982912c7a90fad3e4e3408f929a2f0a3c68b5223844a15b2910c4670c65487e31f847ca43b00ac128521b898647b290cc50d0d0612ba90bcefb0d51485627a85e50d711fc62ee87f0a42717943544d4f9aaa353c0c48ce4a3fb13a48fe52118bca1ad28f8c0910032025401591f0a41f1ec43a6520d8122025417e90e0a4171a7c15651fb8122024c8fd520989de12fc24752078c0248163cd86eea40735440c48cdca40308948ffc5530ad147f604b80930a1213928fdc4f103de068a8fcc097012613ac27351f7881616fa7f6c09101263fb28fac69f034547ce01c807a8af715ec33451f1846a0aba870c5e105591fc604b809521c10cae338832a8d9b0a8c183432b86561a4c36687f0a3df14342a351ed8cfa1a7231bc2dd0c6d47ae168821104a547a67da8146a3cf0b2c8f04217842e086433451e58cd208641b551e3811a0ad437751e18412094a82ec43f078a0f9c82e8410a3bf043c23d51dd82160ecc18151db88860f142ba83e6a3b3046c53f51d7811e110437351d380aa474a8eac1630299148e2918500a3a7040414b80aea3a316d413f51cf8ce61aa28e6c10b2397070c07251c98216071407251c7859209fc18391c58bba174a8e1c64b089a11e23fcc7f90fc947062a98f06a37f15b48decf050d2146ae03691aa8ad7154c2b551bb8846108467451afa35e0d628dcc46707ba102c76651b78c6a46d636487eca35f19f40e191aea36733c40b18cd6a363105c2ed51af83f6130c8d6c3510d3946ae03884aca353116c35951a7821a03fc67751a5875e42a28d1c28304dd468601c8423013d467e265840ca33b1d8439f501d840e027480e826ea33703d421b8a7ea333012409c51978b6e17fa8cac09505a603928c9c2d704a1464608a811b19b1463e05785e108f529fe0328a7ea31b06cc0b9903102914136826826ea3170a1c8c4c20704dd461e02f8234a30b017c01a51838aba460634486689fb30ad41768fd904dd45ee15a8203050609c26a3c0e301a201f412945c388a6170a6a1cd451a8e125c6a14fd5835a3f540a651578b760dec135836486171e5440187930f7e17a42dc86550d4d0c1618580cf0609454e1c5913b86220d9247ac8f5077923e677d86a691eb43342a648f18aa215a2477c79f0f552386277848c903717a4354442b8856206c26088f491af0b4c1d248cb8f8e1e1c8ab48bd898a45da435c5dd0d41170e1e883ec8857170c47c808b011e022421588d710d613ac45e917b119521ae435848c885744ec4709153011e022435085e10bbe22f447888ef07ba10aa8bec56722731ea43e1442b88ce10aa435d17d117a122c1ec808f011210c43bf87b711c244f4477913910d645fe2ef86a0a2cf01741f0442b8856459c89e517d8b8623e4045808f011245dc465848f09de22f446b917b88ca45943c98785085d45e627b852aa2ef13ac247517589de1a828b9c7810f4145b634584b2a28f1a2c1a4513f8f7e16fa448c4ef091d206e448913f1036235c8a2c4f10d4144fe89f88cb1036235c8a288f122761a7c2e188f90cda022c047808d0bbe23bc2f4916b0f861f1c3e087e90f2a1f548b684d2a27f45cc89f9146a2e7206c46b917189d21a828b7c27906d544fe40d88d709d2170c47c866d011e023489f88ef0bd245ac3e187bf0f821fa440087d50d4e45b627a86330d1e117c25a8544a2d717a42de516983de0ee28b3c7b70efd206e44891670b8623e433684f3103612ec34987ef0f4e14a427a84f722be232a8b3c4651179459627b84d2a2c7) (ReplayFast.packedGroup 6 0x309c46e928318624abc21c83c707920c9c2b785ae864f203419388d487930364065806b01f203ec60f906118490f1e036806b1836036406581b9035a30a465a8c1e864f01ac61383c700de308c0368c1b00c20c8c1938c39061a15ea1e3c06b00de308c06d80cb058a0b0c15b8c39185240a461243279fce1d9c1f3801107920f1c7ff83270b450c8e2ba82c51fce1d9c1f3801107920f1c7ff83270646168e34786610fc9012e0358521102a168c025928318611c263b487671e863f9c0048148809714842d1881500e201ac02592831979012e40a85a3009601ac00b8025250608d4638452f8d2a2072025c5a3102a4a6402588830a5e1e8c3f4870902de3be440e45718cc612c20a1cc95190d012e2d19283009502f63ba87ee8097205494c80dd01b601bc0358c830096332466684b725820fc44798cb109164adc2ba8ccf1ede18aa025c06b102a332c94c84b5091232c41e0804b090e33340a180bd19220f96350811d8c8e16ca05ec06d00d6312c0d6806f1906080412d80f7017a04720a1c06b0112022c4028c1918ae07640cc8808823b0adc03086e90dde49dc35e8fb10aee15c408e811f048619840a187e50d1e207205ec06f00d6320c15b806d189606b406e80d900c202f422383e5087e333c1228cc70e4a1ca435e875d0236315c26f8ca90a3d168e40a806f00da3b0495885a3109a12242438e911dba0fcc7e68e031cca4a146de4e0381ba032c7014f5181163d427e6c48709123f3485c903981b2032c0378dfd1cca4a4c0fa83b303360e9c0c28e8d207234b27e6c0dd01b60364065806f08fa37f47328f25252607d40cd825d1d1a0e9c0c28fcd1a593b7624380dd01b60364065807100de4b0c76e847d1cd2380412e8f25252607d40cd8e8f074e06146978fcd856e3f3276ec48701ba03640658071258a3b747008499252607d435083af032a4af431d86b521094b1624390b8a5874b1485c807100de01b496152c581ba032c038806f00da11f4961ce691b824a1612e815f10213a46958884d0b4620540128e9107e6435c24380dd019601c47018e389d234ac442684870912168c40a8e912562009486b4e9181ba032c7018e36909b205474883f9250a2132943c2c30e55213674883f92562205494c80dd019601bc012928708fa39c486b8e4104ba2132943ce9107f2168c9588815253201bc01290d7109a4a1c12e82611ce2192c72652879c26390412f864b1c4d3b6e23b8e709d234a6444185a3102a4a6406e80cb00e201bc76d8e6b08fa192c9438e90a5831a1c94d45a3902a168c03892831dbd168e40a80dd01960fcc2d184771da1168e1fc92b109120374065881508ee3baa2cfc5a30cc6167a958c81501ba032c03892b108ee363a943c25f250d4ac640a83f925064ac495dd27b1acd4ac60378d7504ba4a64943529381b2032c0fd5287909a4a167b28694a02f336c0d68cd69d83205406e80cb1d8211dc6c24ec1902a3b0440a80dd0196405c038881501ba032c1fc84771d4d430e75e83f91d59405e23b8eb49d83037406580710912121c6298d831c0742e423e4d839d460fcc7564c53a50e3a9a42dd27f25092056038806b18a6216c64c8401254a3aa440a84891b052056629806b00e2216c64c806d1b62056c40a4dd7831e430a680cd011bae062c6844d01831e061c6804d438df6051a42dc85b07fa1004629846108da01c403688151a863b0470184891b76057c6fd4ec181b2032c038806f00da009c00b81f503f606541d783e11b76398c6f0cec10fea37826a1cc5310b6205403684011a86405c6ac4d4382ca057c6a14d5980e201b46cf815b1ab1405e06c80cb004e005c0fa84f307c2124a7f4c553249a1a52662c66d0d4d230619282c31fa9216e94c885b110712dc25c881c90b701c4629806b00de31fc0368c4908c211b406c80cb10b6317c0fa81fb075e329c0dc832505861fd462a8197032a30546168089022a3ffa42dc07118a601ac661806b18a601c40368c49035a01bc63f846108ca11b4460885b185a04540ac92b1058a0adc66286411919216e038806b197e121c44186a10bc20dd442d48c188ca11ac4604cb99fd20f9a629c46b18a611944604cb5875e07ea629cc5300d60fdc1f792b5196d32ce3409292994b405c34a4c5387de0fdc1fa846108ca11b4235929901ba03640358023256a32cc64b8cb52576147c24c8ca518a6060c279928d0d4218ec8968354994b1a8c035806d188e01bc63e8061011606cc3fa8ca50d6232e41628575240d4aee0358cb509d64aec27392bf8d424af606e802725654aee263806b00de31f426f8caf078a10343bd876723b63dbc65c52b9878a10328ecc1b323b14ade341929a98a313ac3504c1d80c20c94161880b1fa9239e438889d0452239a607cc0d183e302c0c48c1c981b3034607818b18a130360c7818718194ad6013801707c1430e04f90c302714ace2ee8418a563201453f52af80d630da956c6790d354aae2a88566a5530bf41de481588ca2052953c06b192d3f060388fc107ee0ff46c54fc180e201ac61683ef18553556036806b1aa9050e0a281431f814a961fb83fd1d354a8e33f834f0d353aae1fb8eaa9c0701c403683f71b86057c7014241a07e1b4412086e6a54301c4037806b07ea100463f529f84b60974649529d84be05a46b04c419882))) (q (q (ReplayFast.packedGroup 6 0x34c46998537093120360c2880b8196005c056429b80e201ac025806d1932312408a8c47197e202c62f8159035a05247e9871d0536203465e853d102a03ac40f48158a7a1484035807100da31240d6815903c6063c40f480d8a4201ac038806d189206b408a815902923f4c38e80cb002e03e40f18185031e02b460a429b80d601c40368c49009632644058c5f035a04540ac81491fa61c749418cbd01f2118c0f18185031e0a6c60a44638a4e205214dc0f900d601c40368c49035a04540ac81490e061b0c7a1806f18fe032c030801701560a046258c8905360a5c2358463191a203415b80c6989701ac038806d189206b408a815902921bf47f9806f18fe0af48c4429b8196005c055828100de01c40358c7f05360a5c6368c8d04b60adc07b82ee91b7063c46d429b8196005c14d80aa91b703ac04f480b80e201ac6238cbf00da312408a80dd0196312c40584771979202e94983a700d601c40368c49075e329c0dc806f18fe0ecc64682b7064a053c381875f070e1a8c40580fb11b63ffc3fa808918aa065c60a48db80d601c406e80d90876118421b8463198232ec46d851f09b24afa625c07100d6311c65f806d1892131408a880b03de0d6a405c06f00e201ac63f806d18920364065908703e607d466083b3075e150c0dd8c8d194e32f415b80fb064a10ec7ff88b91015311e035807100da31240ae812f1896311c60a80cb002e02b425a812f18a713cc2474c4780d601c40368c49022a314c62a81b3216a311a629c04100d601c40368c49022a01bc63f80db01b2008c0c1818502721bcc37b86fb0dbe440c0a48ca7016a06b41b0809d18be3224140828723ba3232625c4b522ed311e020818b027123e637b8710823b01040758dd680973e74941811d256a01c4035804b1932325c1f78c9a80974ad408e804b11f13076038806b18ba31841f78c5e91f301c40358cc3196e0fbc666404b809613d40368e0300e21a5c76e481f982a0374065880591f211e22bbc06d00d6311c1f78c4a89331a7c2bb8548890f46d4319432780da01ac62383ef1896313c29e8498823b380c038806f183a0c9c1fe811d1ae639a4736848709310476701811d100a43fc06e9281100b047419383fd183a380c038903b1b1d1b3619287ce8c93057c800807a8c771a1c259411d864e0ff460e8071004a18ec324811d040e080436685771d02363471c46cd80e2005c0128e831c7a0a7411b464980e2363c2bb8d928c770c9c1fe92b501ba032c0388c530792360a08ec32707fa3074701807100da04746e28edf0e7238140af80db019601c4408825f04ba3a4c71e86490d990476701832707fa307402580710d2e04742bb8e8f100a097c31d85b2900b1a7c27a807100da01846e08e8f1c0215240dd815f100a205c6c884f909661a0c40f40a1851e028239cc543250518ee06d80d9019601c400b80250c8a17742f0863b257a09fc0578ed71dc23a0439c8d2e864f307495a8e03009601c474d8d8b1aae12fc1934d8d853a3de239cc5b70e710c9e0388ec9087603d40368dbb1b1a0c9c293815f102d3636038806f1cc601b46dd80d9019607ec0fa83af032a37826abd283256a3074038806d1b76380c2a18dfb02be117c74d84b51d96100c34b8773103a35063f68694999f13f43ce8704983b3bac1fb83f3256a380c0258c1d088a0374065806f00da01846c68d411ae24a0c23c81bb0a8614f432588f91aae35ec674815f0112364260ec04b09ea3bac1fb83f3088a4ad470184b500e201bc03680251ede3a7c6de8e650d2e06ec7ce848709661a1c34586831fc2307481c86a11c6e17847bc4c1d80c203c40af8805103a3074667881e9f3b12fc7014f6f81ba032c7714eeb87ee0fcc95a8e0301ba032c7688ee3897e11da76ec4b30d160d5a363c6c708dd3b6e3788ec18f3a13f2468c3ad0c82234205ec0bd08053a4633284b29c07012c27a91aa9b2303cc12f82b71afb1b9c53f86d1000601ea667c3231f39332e1d99040995b0fdc75a4ca988023a9a64ac3f907ee3baa648c64b08f1315e1038238985b0af47f7472384ba1c8a60ccefd1ef90f1e3fc90128097012c1e392b511c123e600b909d11e7178435048df84b649da46ec6790d31235630a86b491a3036c0658308915317842d9484d998e109460c48098d0a4a322bbc0dd01960f263228478878f12fc02543279bf60fdc6fe404b878e0c9c244804b064e20241e4806b004a234442290d718d6089c44543c9809622a21e3c3c900960f1c1fb83f9109a0374065806f0aee3b6a1e3c3c9009601bc03583c7190a15dc426d2c111a915de94c88dd0aee15d434792b70fca23e446f43c98792213245cc68b25152136426804b00e201ac65688a991a20f7445c484d8096213419343c780964a641e34883864a3b12426c0dd019611dc244866125361a2c34388a88cc301c40378e6b254239a2299cedf08023b8a1e4c04b10110c9e19380710792363c95a8fc0879301c41938d9101ba032c330884d0a660f22426c04b064e19840358071185a01bc6b980dd019611f4325884d1af919860388d92864f0c9c025920925061982426c25f108919861fb86609013205c03c88448cc34aec0378d7504ba211224cc0dd01960f2685c8478864f4a640358c3500960c9c90483c7902e12f446e432780d630cc24c920900d6) (ReplayFast.packedGroup 6 0x15de090833102ad14be0e683a48933188c0718624879309e415543838bde1aa43ff87550f5e0ca432e8578864f198c7c782cb04a502ae8188176809719bc2a8924d0d2100962ba9270802f1ddc00b804b01564a0c0124061831e1262025c0170156012c03083f30a7a01b406e80cb0d424ad41e48dbe80c3005c05592b5064d012e0558017004b4ad4036857707e60fdc6de401787061ddc01280ab002e0fcc1fb92b50cc23b4434b804b02b612d4097852f0fde124c3d380611015005e02592b5002e0564150812f01ba0364065849309e607d423b8c1c802f4ad40258383025e0364065806b0046005c24984f309d607d44078183015a3032405c4b50a62205a367c6cf0d4d201610088de8fbf1a5c2d9478b89be060a39cc1ad0e710c8e137902f23c508fe044808f1a2901863bb848501560fcc1fb806f1cca06b4078804b0076045406e8061004e0c8c27684171d9a023c21f83c50fa229fc37e87050d7a1db411f83e686471ddc01280ab07e60fdc768869700de39940d680f1096a012c0658061002e02b46968089031e20b441a86950fde1e9c2948445118236441918ec31d1a23447694777809604bc1c180dd01b201c403684ad22ee4adc28f473981ee29fa37cc12f091d0096025806b004a1be439c815b02ba327239cc6f9015601b40358c4307f236d237cc04b025e00946aa806b015601b437c8c4307ee1ce494a46f9809600940ad92b500d6012c09780251aaa02ac95383ef0e72326a012c06b004a198464d80ab07de4ad464b46618cc2012a012c02500ee2042012c0ab07ee01bc01286f91cb240fc93d8e2e8df3012c01d802500f61be43bb927b10b51dde06e80cb19211be606e80cb00e23b8c861402580e2009495a8d82804b4ad401246f7835a1bce08a814881b706ec0a440258da21bec05583f707e60fe4025806d1d423a7c6d78115004a150c3e88df0804b02ac1f9806f1ca60fdc74f86d90d861b443bb8fc301ba036c065807100d6009423e921f0c5e192c6518e85088e15d415d825f05de3fbc2fe828123a239fa330c12f01ba032c324d20908ed02ae95a80aa89330a3c04e44638da21bec0a440ab8156012c09780d901960e0c0fa83e589e6124a1c1c04b054304bc904429b8a8611da08ccecb07fa3b7a055c29b009601c403781191be637ac0558def07060f9415282a11bce09740658017015a01c406e86a1108213c423b884508ca38021f2c0cb002e02ba1edc6a10c8e0c1a1c1c07100da367c08a806f1bd604bc6ac803b1a1203a41c183db0dbe027414088151bce40fc36981398dea04e21edc38300e201b46cf8115025e356401d880c870701c468480e900da367c08a806f1bd604bc6ac803b01b6032c68083e51bf206e4161832522061cac381825d0ebe379c1c183a706060a0414a83db1bd90f9606d80cb00e20eb41b08ded20660f6e03780711bd6081c15e80e901120184013801704de1cec81786bf0dc61f341ed83e11bf502ae025807100da04646cf811500de37ac097829b1ab23fe415b86d120121bec8818df907ca02ac6848d0106c2462c6f640ab80960a6c08c807107ca06140978d5900de37ac7fc86d90d860adc12f80f30196005c055828106e60bb21f2c07100da367c08a812f1ab201bc6f58ff90da61bd4195c03b02710466025829b007601c4037806d02ca126440583e508c603040d681af1b62369c6e08dab08023fe412f8dc31b8a1b4436986971f861bd409c800f0232090c195881c88c70a6c025816500e201bc03684631cd2370474781151829118e14d804b02ca03c401d807100de01b423181e30e3a1b5437b86611ff219246d3466180e201b46d58649822a04e21f2c80b053603c4025803b00e204bc065806f00da207c3c5846307ca39546d88805035a1924278911120aa49f21f2c78b08c60a6c200881f1016012c0b280f100c2311c0d683e5075a078c38e8fd321521f7a231c52108c50f9624c881f05361e2c1f2804b0802311c08a880b02ca03c401d812f01b601c444183a709e604e40d386f30df2406c37d86d7220640fc71a43e580e201bc33083e51cd9311e038806d1b8637141f2c69709e60f92441c16501e200ec0d681e10e3a203637b81388f17202c24c829b009601c4037806d1d4e39a46e08115101a0e9c1d688830f15203603880db01960c2476f806f00e239a43208ee1058a203240fc80b0536012c0b2880e901b01b40388dc100de39a40b280f10076005c012880d207e38e4117828105420a54697901d1d01203608a881e9017126414d804b02ca03c4065807100de01b400b8185031e061c4058e691b8234bc6f181ad01560a044068ff5052e38e4740903f04020af4826480d80da01c46e0806f1cd23a3c4068ff904be1cac3688ec520120d848c48e809017012c0c7818500e2032c0368017101602b467c480b830a012c0c78071019601bc00b880b015a344a405c04b022a061414d83fd0802063c0b280711016348c6958d331a621a5c24283e51a3a30567fc881f8da21bec3e8480d80e20adc16182bd1d160d8473d480589320a6c025816500e23a9c23188168933037406584770536012c24c880d02ca0374065880f09e2201224cc29b0096059409791110932203a40ac0172159126606c8185004601c4025829b101a34040c184e9031e1a8495a8d2b07fe)) (q (ReplayFast.packedGroup 6 0x3dae4ab8f0b1625172604b8035027e17227b4c4b7097a25d27b0c0e107493cd604b848d091e0f3483c47c38f861ea63d4923e9dd7048c09f4ee381c2055a770c36f17212e5e1b78b96974b0dbc5d24ec3861e0c72013c0271d852eb61b78bac9dbb0dbc5cd4ed786de2e6273fcb691cfe2d32769c7b70fa53b2e33a837d0d513b2633886909d8b19543474ec381ba107a35dc39f0d753a8633e84aa8d771a1435d44d5a4a2135274dc9c306e62c726fdcdfb1b1b36343ff4e93838e049c0c14e8f86fa2c32746c10d08f9348e1c88d229d170ddc1b789e69d0b27241b98b229d070e941b34e81871649d250ac3771429334e66987c29cff2d041858b6c9cf7495c20f4deb9bd6363a736c37b02e20d9a71bc377141538d63e08e238faa18ca701c37713fd380623586329bf719cc2f786a69bf30ddc5074def8aa620ea6f6c10f0611344e33d859a9053344c41449dd86ee0dbc4ee4deb86ee0dbc4f44de7806a378e18c86689bc307cc2a44ddd8bea3bfa6edc15322d9375e27b83c69b87370c5f74dc586ee27826e1c4f717b937062a990769b7f007c11a4dbda27e1e4a6ddc1bf077536d622b86509b630bec1584daf81be07ea6d5c5311b4f11fc34a47f98ff21a4a6cfc9c706e62c826c7c9cb06e62c926c6c7e92025362e2f791ce9b0706fc0724d59837e448a6abc0651fa9355689b8f889a6744e42b44d318cda3c1a697d13722d534b658d8373138120a64e28373163d208e41488229a57077c4844d238d721adc3408c0c9a3b0d5c1dc4d158cf21ada414c37706de20a2689c36f06ee2792684c66d0ce22c4a43ecf811dee2c4a411c82306e621f2680c05f07c1203e22b880e80c303dc0304cf981124982651c3dd245d148e21d85228fe706ec3f94389857e0e22647c2b5211d046622f81189083024442043c98bbe0f22050c04301410c2e2f4830a989306dc92e48db821e470a46cc2cd2399233608d918c919713c48874877821e40d2437c0412239219615f826e8ff703dc3fd47f7887e1fda272c4ed09c921861098c48903f017c40f4815886e2052405c1cb10151e2e0e5878a90bb010446d433d8d060cf242bc37d1ef91f360e890a08f1b049c8824789838a41a2217c0e90f990c9e2bf8326852717347b541938526064c21785dd0bbe21ba31bc4190b930f3424944e582fa13922dec0cf01a209fc0198418885f064c21782928a5b117416a80e4886310c4637825f1c4510c612d825d191d10be1ba842f10ba023c0448431194621a2218c85d011e02242f08ca311c910be47d85e110d9064e149885d0d3e022c047808d0b7a064c27a86370b9210bc26988cd08621e143d283750f1221b40be850510ca11a429681d303460a7c05380a91bb6377422a918e8eff11a4294442f8b7a217434f808f01121e4c3c29143085e219422f84bf0a9a07bc3c445c983260a4c2ef863709ea16f434f808b011e0dd43c484310efe3bec3c684d310c205f427385c922a60da442b837b07223df443b4431811e022442e843107b216f48a18865116b12fc47041938526064c31bc6370bbe21661b7837510b118de2de836f1169064e14985bd032621942de885d22861e1446587870fba1e943bf878d08d21a7c045808f0c6e457c46c85df1202459446648d986ea022c047887722ca218231bc69f072218dc35b81d30cca14c47af84b5032a123a465c5bd0f1120ce33283648c6f0e4435c83bb0bca18da410c2dd07751e261bb83751066177c4104193852616f434f84bf0a8a151c0e981ef03261c5e1bb88328327023c044885d08be10bc3c487170d3e022c2ef848f025e064c1ba882090cb23642ef837510c916f62de88cb011e023489e916b11d9232e465885c99a71fa434845bd86de21740478089011a16f48aa85be997f0e448ac489b83de48f22dec08b011e023432d85590aa610ac459868107221ad435b85e50b7a1f1c3c387952286135444d88d2917f0824128485d90ba22ea44dc509118d21be1ba886e90bb0dd442e85df117e44f42a987c30f5220ec421488586220d1a41dc2270ad10a4e65f889b052620ec04780890bbe221241dc85505ca20ea660d22b212932fe04780890bba221644b8885111e328e89e87c70f0e0f7421847418f0e1f72149c83b1946225c2ef829310aa223c4428741044a1ea465ec3dd0ad9328e65187c30f52223c4428cbb8aa648da653c68122590a4e044808d0bbe215444782250525328e89e888e992b1794646c39524c532263ea863498c308944784c5f8596095a62ec22504ca23c43d6872e98ab00bc00d82349897006c01883e098930cbc12a4c4784120952621c639236a1a5260ec3af235d30561d986248163040c058473d85061cf2606c45705aa173c31348df88ba0744358851e91a3081c90c48c18d06145c25548838a2e138a42dc37706f22a7a08cc3f702311f161b582951ec114ce2998ccd0f8a334a299cc950a6521169128634908301ac07e8f34906b08041618242905b03f4886481f852a409240ec66920ce205e2af80348d9f19b436748158786108420648118b0649aa407c5cf08310a761088f688467017c119829d21fe11d2406c1050dfd202e22a84df0a3d1dde3bb880b134a089c4d6480b844608944e04777931e266c11489908cc30c0c2f083088c4b042c0f981fb06060c24311c4f111e5) (q (ReplayFast.packedGroup 6 0x3dac3f38d558f5a48da5c5cb4516722d64585894d09ee3c2c94187e9213a2d425b9c41b01c6107401984570896452413f915307aa00c40708f57012e10240c18f730e760dec55692d1227e2a62556caa106f2272a23fc5bd083a0f34019841b08960384071809716e6047c2de841d079a0f5400f80330836115c22580e101a2038c0138f57081211fc55684f31d1612d40fd8b8b1aaa363c6eecfd52599363e3368b1d168e2cec4a784f703be3d325c5cb25166a2d3c4ab81df07ba11946fe4aad883a0f5401880330836115c07080e31eae10240c18d8f19a63a6c7ea8e83257511fe08f85bd083a0f3400f80330836112c07080d1004e2ab42798e8b096a07ec5c58b3916362d144a684f703be14ac23f908482df01e40b74b8b964a2cd45a7895703be11941ad8df4955b047c6964a59853a0d9239dc26f0cca169495d829d05ae0da2137c36b06ce0b4c13f411f8b7a009c52c841b083a112c22b80330062007c8a4822b231a047a115c4ef1136172208fc41d0066106c071844b08ae452413f9153079a0f541df801f004e3d5c2048b8b09e63a2c24986a1096a04bc0c991491bba154c8a483751bc219b4669869320ee1f9c3f287e90e961f043a891290b7217e4556830f0fc20c74110822b04de1cec3938c2d065a019408f86be955b2ab45538aa9213b4aec33292d29bc345249724ddda4c219b434983750fce1fa456a8adf0f824b4c84e866525762baa5c5c41b0896115c8a4841d0066038c13f83d5006203847ab809703063dcc740836b06f6199495d844b08ae45241ba83771bb929662de841b258229625b9c4ef0a92378424981950d42178413f91d094b316f420e83d5003e00cc20d845701c2038c1bb80271eae10249498553256e13cc74584b506de29643368cd322c6154c01987c1225209ac95e87ad246e2e2a52cca590cd619c4334831116e5296683b8a58a5270ddc94984f306de23cc88252e788ca14a2971c37515794b7e25b92e70ad14b761148a22a56f154c1b792dd13d14a2e1889244a10f0dec1b44de181c213bc6f050858cda4b7c349503398aa3f024d9c66706c916f627591610d4217842de89b310b7216c4e449b38b7a13ac35085e122c226a61bb89b28b7b13ac271817f13521a842de85e122c2421481989a51396270420492b725c540ce84289a909d6138c0bf86a10b7a4a2c1bc84eb0d421784843855320654ba61ec91bca0672a4481992e29f9317847e48a9907b24b7c6aa52b7896a49f2945c5e1256d42164d484eb0d4217848b08377251619b4842855306ea41dc4c7528b89d6138c0bf86a10b7a17848b0928aa5cf3c1434752e5956619c483b8a30a5c713ac2469177079a459a2dec3910b794b86343866894db088c5365055844a28e24d4d2d922c226a496c916120a93786068844b1bc14b7633692dca5bf12d424652dda0ee264a96dc68910394b662f08c50a5af13ac96ac05f00b6124a969c4f70f221ffc8b28e6d9cda3e1a968c5f5213a3ebc8e752cf862219fc33452cd8d0e4aea8a4c5e122914b2e27b928299a719b4669909c9ecb3d947c052c986220db2963c31906c946f68de923e9aab355484e5033896a0f748195283a13a3ebc9415103a2062a6a962c9a920a942d61148227143d415682a90b493530dbc1bb89a8a5870ddc842518d87221ae441984570c26463420f52c18d0643ca4d8c37506ee26c280ed01d15e94afe58e837115314af67ea83a506ca199495dc2510b494ade1bc8aa0a5632d4c5a48b2f203a2d6a957c37515c54a9e56b837516794a865b3929986ea2bf294ac37515f54a4e1b789e0a51b112c20d525d86de4972945c37513693a9e64c92a51d4d4a161ba89caa45748ac58c52838bea19cc35345a3861e168a940c37515a949f62a98f810fce1eb43e08569051244a293dc2251e0d49c61ba8b00a4c30dd4579525d86ea2b0a926c36f247b0dd455b522f86e22a7a915c3711529487e58b921986e22a4a8eed1cd158b0dbc56251d1a1aa3dca562c3751589473655091c386e22c926dacdb5083546be1b78b9ea31f0dbc4af518d806609fa741c6651d05462e00f8f26a31300bc13f4fc183063f041b445bda57a178404b86b91066115c30985bd01c945f61c88832a2db09ac8a9515f8622454c1c5867f069e0a741a35159844e28c28aac379136d450e1b88b14a27f0de44e151378cfe0d3c1a3512d86f227027e4c5e1152e154c7e4917ca23b15443378f06a21f0dd4591510d86de2702882c3751575440e1b88b1ea1ff2db42fa8b5e9f933f2455050c38cf21aca4d4c375135142d64d28371137142b635985e50b7142a63378690a143117c2f2865093670dd44d94ddd936a37744d7509d8ab217d42dc508f821e0c0a843c379152d41561b99054a10b0dd44d6507986f22a6a834c375157d41861b9837720ab0de4547504d80ae02b281cc36f137d40d61bb8b18a067159c7828f80a0630f542b2502993760dcc58a4db5889636d2812c18109c540762328ca2a0370ddc4f8500186ee27b27fcc6651ebd3fd622584189fdf0e7c34286b69a27169c6894fe188ca10a27eac31123053a3e7478b669f9b0f4422984189f83060c86a483390661ada7cec311073a0d927c4c3650392060a38bc717112d330666084ac9edf1a0c3344e8b812e123424783cd027600d2742ce8b1d09) (ReplayFast.packedGroup 6 0x4a061148abea39b089c96e47838f06457e8af867d09e61304689848f00ba0f8409d83cb0a92439c258515980f21dd4911501d8bc643e2803c4c1091d3ebe03c82689a674a0459c4ac595e60dd45ac4abfa2b22a8255ecadd06ea2d0a356d3591f5e1ab23c1cf7b0f062afc6998abd26720dbc1b890072576440c27b840b250613047bb8a98957b1e0c55f8d33158a407455e8e82a03b4cdc27b92bb163e102c94184c11eee4afa699d355267d2afe3c19355157e34cc1b8936106de4732699c78326aa4d1c55fcac5268a2afc699837523992afe55a901d157d4d867418a9aa6bf0ba431a4d3386ea2c7a142c5530c6a0a141468d3326b136b60ad8daca6bb0dbc95d4ac195822c82803c371200d2b165628b24974f2e9c1b78b58a6b706848be80df03863dca9acc5530b754d5e5d3837115e54d560be84ed22c214542738419079a344a8f2d1e504dd4d4e112891ca6a30dbc5d14ac186ea2b029a7d2250c71492e08281a68f53156433b85e70af308f42bc47938e16117468a47838f060e4427984c10d42492c2f147839ef64cf43c1879306de4bec90f47938f521e4a9a6c4f3269705f427347a986ea4bec55b4793a5f62c5a3c1c793267211941ee840b08521ea43c14793957a1e4a651c40b08512af61ba84f3156a1a84232840b0bc6328c55e934989823dda3c9cb1509e611941ee840b0d42328c21485e3163a1e147bb92490f4a1e4a7bdcf7b220b441458d534786e20dbc5495345a47a2c5a9a1c1df12711dd63d98775080d4d0683383e0a67f493490f533d9d06440a99dc67923593dee1b88f7aa6730dbc8a15337956a0dd458a533595aa0dc45c85333895e12c422c851ea663119c214530981c211da3c9c4b526111e463c887930fd21efc34886550b754cbe1748c42a6374c6c294532d8d021ad2995c10d03f64ca6070847aa64312ec990532785ce0b94526532588aa106a991c2e50c694c86234931f85ca310a98ec5e91a454c6e3d387dca6330ba45115301a6024c5e02c81a4a62b17a476548d786d6235c1b3531385ce0b9452751b7872246da988c3a51ee54c3e22a8418a61b13d48b0530b86e22c0a984c4f50a514c1e2f286b2a39b473480e9142a60b082c8b1530389ea421a980c1a1034a03fc05752ff88d24bf62f48632a5f7145c8b04b8ba4ba2e2a1c1c67507053c6684a8f18a5f319bc5b04c1981a63062010c09300424a4a97bd1d106c94bd6049802b04dd2e0633686710cde2e02979c45521094bc65b384f716794bbe25e894aa5db106c975c45508ae430a968c3711519450e8a18a90a59b15642f385baa59713cc68952c188ce121a6f0c40b1bc14af6519837114394aee54e837116414ade8be836703860682958c2c902020c1a73fcb6516822ccc2058e7ea5270d9c1b4809523a14a36049809506d149f606480d303f63fb2930d1d1006a48be0bd826ea3a30c5c18c8034a1f7024c87d519b811e466a8abc683072234740ca8369012a455a8dbc36906ce02543329156a31b038c06883069dc73d5c20d8ee309653fe67fc9086a2fb06840d280ff03f545ce2058ab4a2c70b2413f515787223dcc1b4912f85aa1ad284ec311073e1a1452c834c8d770c4435d839f0d0a0a4e1b282930cd1421e1c886b6a10b0f3420c50798bd23312834c40b06160dd457f501d88160c2a7e4c37515cd3a862ac85f522ae473a6fec42922e614a26eec1ed0775348e8db90129a2713042464d0d8bde18ca60cc0df03a23dca5f7c46b090e404a5c1c26b210d2abe1ba836f157126c6188839f06cd24f6188839f06c908ae691917c823f19b43388b82804f025c6ee80270456047c6ee841b08ae112c4d8811f127a377420e83d50836115c7ab8409155e2d9468992b0955f24f408f8ddd083a2d4c019841b01c609fc00f823701a202bc54d8b49167a2cbc1e680970d1a440c8c6915316ce19b427b8aaf0d3e124c24684b51f020de43f289c51df61aac1bd8dfc955f1a8427989c5147e026c1128d0c936317848a489b0927b377420d8457089624f48a485e1023e26c635084f3105124f66ee841d07aa106c22b8f57023e102449e89b1252a344c1ba8aed203a2b324d8c54917dd24f608f8ddd1d42463495789b1083a00cc20d80e304fe454c34683cd012e13cc2498dfd06f60dd457e8ad7127a2abc27b8c191e153a8608f8e8386de41a26f0d12f25a537762759161023e1a842f08ddd20f227126eec4eb0d4217848b089b0823f047c2e4cfcd0a9116f61148227144915262608ea0823f025c2de8027023e08ae277928d0a92106c20e80e301c200cc018801f079a08ac2e48493032a1a842f0827f04de3dcc86a866521e5047e2de841b258216f420e83d50066106c22b80e3023e3d5c2048de116822d345b684f7250637745af4de18b7a047c20e83d50066106c22b844b01c63d5c2048de122923f245d68ddd06de3a0a7e4d1491dad3a0e5cf92cb175137862de811f1bc210741e684f3092600cc20d80e304fe0f5422b8f57012e102492e91531bfa0dec966837516024b4457b4dfd9ee6065468e4de1823e26a25c5d22f16452dce1148227145d11fe1bb8a10823f16f420d92c10b7a10741ea801f006200cc20d84570896038c08f80271eae102423f9149045609fc8a98b7309e63a2c35084b51716154c6c792cd24fa3f226c7cb35169e))))) (q (q (q (ReplayFast.packedGroup 6 0x487c2418a8f15422a341be84f70ff1120e8e1866d1e9a0dc451941738aa60c44332830d02e62a3c5498a8d125e3bdc33881df0fce1fbc3e087e10f4e13242954173a43e0c44985855306220c340c2867106e221ec43f89451e161f9c3f787c10fc21e9c24185bf0a5638a429481dd03aa13340b985b922521c4c21e82c1018d16fe2a986650991134e2dc925109a50a161428637221e13cc2a9848106221e0c1ba8ab110e22b6c39d8875160213dc33a8ad120d2102c94192330b7e2bda39dc783127e21c42408665072246dc8439109012605e427a851b0bca4d8457f84b908d64c6c700428589021e0c31b8b4106222c4444e88a1221e13cc2a9828516da13dc33a8e7f1666102c9418b5f246616fe2f2873b091e124c25a83d90b7d1cee27986a106220c6418b86670cca04f401a83e90e76166c1af81950c8e0eea142c4810f062a7c4508665072246dc843910902f2146c2f2828526fd18de2798481062e1e0c8b0817d09ce13d428a85a3027a363420484f509e60dd44388e8b096a18dc5684d8d881213cc44e8e8b096a2ccc31bc3dd0b7f11946fe4519a4fa13cc188916102fa4bec28c935b262204f406781fb015e068a2d1c4f30c6d120624085a3255e36342a985bf0b4612049c585bd1f9234c45744fc986ea168a6c6c5a309021e0c7e4493b8d0e19a440bc55d102d168e24085a31691204e33690548b47120454a85a3102619b47828a38902712042df938b169d16fe2408aae8b4712043c18b4c890316fc2d184bb096a12041ba8812903b363483c4813a4564bd440984f3091e123409e83d9009624ec404c6871039168e24088090b7e168c856837509ee19b43498de10cb641dc51550ad8b461204741938b2531168e24088090b7e154c2d1866d20ee0dd433686930fd24b4c2058a209cdb1a4c6c7c4f71c7d2afe1b78375143d168e24085bf0b464e2c1ba8abe8b47477424088090b7e1a0c35d91e502e20dd452c83750aa619c42d1836f0d261f9c3c787c11b1e45cc2694d8f8d06154c264c4f5099242b252cc36f154512062df84b7101216fc6c78a5912a213dc3368893112e3e043f287ef0fd2378477d87a725a612047c386a70a5614a421b82c703ba0754378877d0ec24e0a6f0c7e70fca1e3c77d8e6d09a1296652c8d8f27162d9a6c7cd8f101216fc930866d1bc22a42930ca5927162a826c7c8090b7e363c3368f4d1bc228d2881c4f7213b19b471f86929b1f154c2df8d8f0d7629141128dbc9b1f154c52c85bf2716363a7a6c22526cd3c162a9927a9c7f1f943f78efb0f4e3e1c295837b03a6347252cc5bf14b212ec49785bf14b212ec70ac3711289296688188090b7e154c52c8a8f125e077c70a86bb154219b427b8f4c9c2b2a3477b87e70f5a48dc5484a59901216fc3c18e1509ee0dc471f868b1e0a3e1c1bd835b14b13c163ff8e7b8fd23e0271fc94516063c2c3f4936925a5385640485bf1c2a1aec8ee4e15a3861a0c8f281711c2a13d41b88e29928a2c0c78587e70f1e4da42694e1586e21a0c2a9894516063c2c33892df0fce0a243e093070b751fe633687f8901316fc95d88091c2a12ec49ac3751269385695d92a710124aec2df8553239a36f69b98568958f48dc5634809a57616fc5498b3d129212ec4044c75857203ec7d44809946e089478246bb90124914279868b25ea24f484e93850d76086424d813d091a419c93046ad82fa4e1c8b045bf8f064e34263910f271616fc8a98e810d1608c414e8179042e09fc06780e30592147c73d86ad09ee36f41ba8a2f044e3854714825f0dfe31d26decb65153e290c112937d1c7d1ab63c192708b7f4e2c93884f70b7e1ab40b8837509ee2bec55885530cea36f4135836506f61aac3fe878f26f245926decad1081636f48b246ad86ce0dac8f2837b04d619ac34386ab0ffa0dd43e08afb15ee17d49ac45bfa71649c427b8b65162219d435681710b7e09ac1b2837b0d561ff43c7938e8b7f2d942df87c70f2a4e3e59990ff88164592356cb6506ce0dac8f2837b04d61a1c87f86ac8b7f2d942a9937d0b7d49c69388b6ca71b1e0c95d937aa7170e44341829322114dee9bd8ada9daf3b5c5a05389873e1a1452c53878a32235a9c2c4f3213a123c24d86baa707103c2348421009617f255fcabf1e094e06522837514614de62058ad0a57705f4137817d006613b48b085150832139a887c783221e4de27ecc37516152b661b78b0a954f1e0c445caf106ea2d5a42fc5e5050a4aec9b08375111508862f283a715ae217c553855326c219c456c90770d261f9c3f693670f821b2411093590c6618d407d8fd8a21f0dc4887537f913a4d845b4537d88162cca887c783221d4dee1ba8b40a6f3497454f53778c1a492432790cd0c994dd63b186daa6e71ec46a053718a361aca9b7c28326b10a1614287d50f5a1f048ff936d85124d623e1c7c326b13c16782869486470ad41915055a0aa4d9a9b5cae706ea2d322d1c6710b454da62058b14a6cf1a3c782cf0523fd4d961ee804aa6c719ec2d3869aa6c3184c7b893559bba039299fc3e30b354cde56f921786ea2d128afd2170fa52b8e571837516911e0e8af8782a5770dd45a550558452415252cc31114b22212422c2e9108a47fa917c375169d48ae017922e955f2abc91547838f062abc95d52dd86a24ab295dc7832455) (ReplayFast.packedGroup 6 0xb3c8e450ad87320e5c072509d83e20eea7bec4f71ef941a68a9838b052a0eea6d8c0a71b614156049809709cd407633293328043024c04a80d301aa43540104fe181fa02ba7ecc797034d0d26333866306913f2638786d29f7716543344f8783de44426c4d1d109e6362401a4daf819e36ba6cec03502f64a4a69ec50509c5309e69e8c5b1b3a309a73cc6050ba93866049809506d5345e73c8d171c31351604b8d449ed7147c4058f6383a20d9a7a6c0c901aa0c0a745c0e31d153c2e16482cf0ba93b8e1b792d09d7703349844eb386f63bfa74cc0df1f753a2e06883029d0f00bc8904d5b87160d5a6a2c3cd006931366268d5b1866057c6a24da185fa0ac2626ce83189a05946d04e8382b2056c6314e7f86ae4aa2736c45b096538fe2db82709c633274743825f1cb538a616b82529c470b6c3164dfd88b20fb26c4c13b02f64ada6aacd550ca52c4e5898d889b731a2418986689b2304540d68a7e9b1f0f2c79e4b01960231a493f8e0c9917322c75b43138626363a60cc0e107d912862508668960330645804d8f862a00d26c6c44f08ed355623b84510c9d34760338d909957077c6524afb95f645f2652c4650a61322e75d86a51d313066130825b18f52eb623284069737097c72f4b838d160c543344b139b72056c6554b019c9249fc6454afd824a19a257dc1c503412b8e1ad834695b708f47b14ad7825212c2563c6971d3d2b0605381a2954f1a4480992f894b30b3c1844a1f86de2952473cbad16d922761b78b2690fb2e6c1b78b4290e30e34867486382f20da22d1c5df2289167605382fb055914661be8efe89031a1c2ce41e9823e13c40f486a10bc6047c27891fb03de12fc2a68547091a11c423990dd09024ad42d141e983d2047c2788871091e04f4188848d063219941f083cb06ab12c487384aa83d321c443e886310e2047c80e85190d1a13c490481e906aa153485c8ebc90c7218c08f487d823e13c4904868b027a4d042464871897e047a431c4f10679204e2d98ebc8a33047c278881310c6199418b8311091e04f48d6823706aa38c447385191d163acc9a5887115f608a45b2487188164dea431c11f241204f42788813091a2e2c33e934083d307a40ca88d690bf033c06683a48a33146456848538aa616e2409c11f098a2e2a2dfc5bf0d411d661b78b0c8e770e7c87646e5873e3e4a35dc671237918de9ae8ac08b7f0e441dd863d0d69168e072838d077515ae1c890ec8a33089453044d18a0a4582237c6e508dd120e3d68e22890305e460c428986ea28b2142c3a302f20d9a110c3dd244508661d086130d6905ce1d0912f06c9047e08f933702e612dc240822104320c440b9811f0f0634cc1448ac509ee0a12144c11f02e6086418882210cca1e0c1c8908709ea34740e9852b0512456c3d1448189e6088410c8311062e19940b9811f0f0605f48b092fb09ce13d428a85a3027a16fc142d09d1589086611092bb02e6047c142838b22a61aec922821904fe0b2425b8d33158a19b427b86930fde1e9c898852a850b05cc08f8285023e05cc11092bb1a664e2c562878322050a267ec8aaa850b12ec49c83751299088608f8f7a82e72a9c08fc11f15c6047c0b98221050a0dd425e8936850b08840b9811f25dd088611081730aa6047c240831106ea2aa433886930fce1eb491b8ac8844308840b9811f152a204c5a74221844205cc279811f09020c443328783050a0e448db90872212024c0bc851b1a3a13440f6849306ea0f64431804b01ca18845704285823e2aba110c481023e2a544468665155e0e448db9087221205e428d885e82e71e0c9b5811f8f0605cc08f84b70972261a08fc48102e60884142828906221e0c241811f1d060dd456b8e6d15f9120e240817304420a1418886650f063a0c1c8908709ea34740e98ca485130c440be916109ea1e0c144811f0d26146471f92a0851346dc7414285844205cc3c19294844305cc24083110f062d9454d822116ce0a149788371213a2c7a142c17304422d9c3c18b6509e605f427384091f021f9c3c08b2f07ba3f82110c17309022a6c3c18b6506222c343388895113219941b88b1f072246dc84386b502f213d428d93610eb22d8a0b9c481062219943c1828502e6120c14484b7044113461889156844308841ba84d10aa619b434987e70f5a363c56344d18aa64b92110c391236e421c35a809302e205e427a851b06ea088468e81d30a561e843d1878f0fd245742684289850a12dc2408311050a05cc24182890f0615ac5498aa109ee1cea2b5c289090605cc142848106221e0c2b5909d0c6d1cee71f887c8ad7154c31b84f7160e252478587e71aaa2c9a144c173050a120418886650f060e448db90872212024c0bc84f50a3612dc1448853151a4d84338875915390a262f28d1d09e6154c0e981950a56124c3d083d90f5a1f042b582890b7518de58986711e0a2912264d3251dc5120e142848106220c5c332817d09da458427385150b4604f426484830b7f12d494d8e8a890705f427684e70812458427a92fb0aa60dd4241894115663c2c3f38d5515a513268b0817d09da139c20484f525f6154c18884b709063dac3f387ad246e2cd2241c66d0d261f9c3f287c11df644a45c18f8682e70a1424083110a3205cc1ba8a590aa619c483b836f143d05ce18884b702e6)) (q (ReplayFast.packedGroup 6 0x46e60be8e80a31f44c49aa50b782063fa622584789fab0dbc4b34f0983de151a768c27922a53abe15b82449ab3004c12249798dba21724bac52108f525be0dc86f292b7082c96f49378a3643ca46ec68906991356269840b1e12196c26a44d38816134a422c5b3090120662ef87838ab617522bcc6770af11b960e281bf1ff10d8e1b182928d77179c9788eae8d3b029c158426392ea248c37288dd0d3a098c30a89790c42187c2f286bb12f625d4491801723fe1eac3d687b70faa4d6413588450c6a257c16e839107760ab46ac83688d3b098c30a895b126e1e0c40c42638d021ad434e826307220d424adc69d06ae098a34ec97512461b944a5895b12ea098c2a991ff0f561edc1cf893d04d616ec2f2870b191a0d6a131c8dd0d42098c4be86810d3a25bc4bc855b0c2a4d3c3858497067525be2da826312fa1a0434e86bb12f625d424284eb12d211d44b792ed2371098e4a5826312f218542ad88dd0baa0dd413c893692b725e430a8c8d231d098e4ba85530d023b44338895b073e2214491823b04c61eb441d894a84c725d4397894b06de089c4af91c304c53b464a589750aa641dc4914ecd842e09fa19dc6690b4a3e3c19d4ec98b6a102c20e8ecc958f09dc1b548dd9da225f446e83d912d21a7c340894b158e12d4247805d07c200c41e58fd506a92b1e35d897b08ce25d45638229126e177c7f48978958f25d435d897b0ada1ec43d687ed0faa0dbc7648ac70c653b4646e89690d3e1aec4bd847508ce3b4402e805f091e252c4ba90b727453b4646e890d12d21aec4bd846708ea1a7c4ba83e107963b4425a848f21ae248c041894b044e38e663883f91c713b4635d897b08ce1a7c768848f0d7625ec2338975129642dc11a93a39c861a5c71750b7844e248a768c9750912435c49186e51c81243600e90b691bb1a7c24686bb12ea243446e4ac78bca32344af490d92d225ec23a83dd08ce2b1c76848dd92ea1aec4bd896908ea0f7423385b31da10cee16b833b04a120661bc890c8167015405946e5844e252a35dc6bb12ea0f744b446bb91ba25f440c855b12f225d437286bb12b523763068f9324921a042d388dd255a4e6e9cd93a1892e167a9cdc2d70666497a40cd39b002e20642f0910f12ea169c7c993a112f209e494c53a192d225f41ee91bd0ce20e7c4ad539f8c2a3232764cec912b54e762338638a73724dc1ba894aa19f1174867534f8c2a430a7b1d34f0ad9393e341851d0d6d385e0e58f628287385c0a18c769c2f385c12f825d1c55385e70b82611c9d40f69bc826120794e6686190cd0e15331627b8cc4a72f13a427881829fc301347f04f55891e123402e8f54a72b482427784bf1cf301742464dd58bd216ea67fc5df04f20da41b2866702561e2c2ec47478ab639e2362d3951baa33fa116c7250e4e1b143a3822ca207025416a9102a72b063c67f4cfd831e061c67e4ee79fee263276cc1af01f21bc2737c4990c4e117435b4d538a8a04342a34d4d9cde3b642ba8ee69a0f337c6a681891aa533fe683818719fd37560c58dd4a72729e45218229145d4e46111822516ad4e3e8da8638a43b48740725379807a4de2710c3f91c414e3612f80048673095c12983391f1d4e2e08d8148a70f2bf409f53859e76435a849c71b0e1e424a6c9cd9907ee364a6cdc3f91b354e0e108858504a54dfe02e813ea07b40f4176537d8d1a16ca9bcc26100f54dae0878478a6d303340708478a10b112c8425361a0b6454c1ab535d83a6309a39bcce319ba1cdc670415982b233929adc21105a209428bed17d03820682027c04f1ea94d2e00680130471362e2f78d8b0fb30ba43ec5341889210f429446038892180a99bc5e1055517c62f884f90d4d4cce16c8256a64b138c2738455079a21c4949488389d6220a988c4c10d3116862ae83e90b414c2e33785f50d4d0f5627184e707aa4c3a984c455082d4c1e33284aea5f313f40ba870f0f314bd623383dd0c6648942b352ef9dfe4bbc69148538bd246f442992f1884218ca977c37b238531d621d81bd18e902f605e868ea5cb17948a451e586d20eec0df91029fef362c7fb88f08f7f154c3d887bf23ca15a2759c5e91d660eec16e8d229c6b38d42dc52df80be3512036c06d2526049c01a52d38aea3ab2968cf45089a12aa41cc09501220aa441c52bb8b163c5295bc1bb0de54ad604a82d101c94abe08b81ab02e902c622580b1015a007c02b83c908314a9e0dd814ea543042494ec5371b194a6e303864ea533181c2ea528389d6138a93fc55b229d49ee20485d2a4e31d741c2526187e63b42928c635236b46d4348523382b60564632434b8cce198c1a5522b862245328f2d359043609ac15551c98bc20bf432751c385ba0eda8b9d14f04f226ca8a7c5df229d01860208060871306d41c446f782b21bda897c67d225d39e62ee8e789083074442040a181da0282437c0eb10dd34f62748d3ca2bb13ac246433d89de0cf2120c067048142fe0ae90be9f6f0b1c7db4fcb80ca3f2a88bc1af222d1c260328708a2b7097494e4fe58aea476c7f28246800b1ca436b807b000a09128abc08b23b144c617d82f501c944be2618698a2431eb42b64b718d02188435a47598eb22dc2887d3771f25440e086900ca1bb1ad416a817306d204ac0c148318c2220c286ad0ad0d6a1adc1dc83b7219f) (ReplayFast.packedGroup 6 0x337401e80f100f61b643618d598e7a35627dbccdd04c2356667a90c719c5332e0428c0a80eb01d43faccf1236605ac0e08cda80eb1fd403a8cda8feb33d406f815f19ae33943fa8cdf066e507a3fad42502be335c24f8ceb01e206a403181cd19ce0b1c0e38cd901163f9c39387670fea0f9c03c8d588feb15d47db4075a84a33d406f81c1037e070c66b8cd919ce01d46728cdf0fea03cc07a8ce3199633baa12c449284633cc0e791b2a847111c2248ceb2843125c6794fb7893e33aa1c4cfb719c501d60af8cdb19ca05048d9806500ea070c67382c7038a33cc3528449037e336404581a901be031c378875d0ec25084300856f04ae47ac18f838919c1508607080cd01be18bc7928ce30c6242246774f49863e4d6c67082c1011a037c128820919ba007412b80cd1e4e302c7a48cf5088e162c675470999ea037c384831f283f094412b821504261624334470999ea302c0788ce701be506c66e826119c6431c67b82c70e1233ac2c5825323d633849e3808d19e611246ab50c781c2033406f86410b0a437c31391eb218d1c260d482c7088e1c246ab808d283b003467083e70ade47aaa0dccf51816037c104926919d60fcc8c38ce8a8331d7c88d5417a6f23372375d35b011a338208dc11b011606a406f86eaa82b0c7c12853ff858233dc15a8ce30ed64ffa9f2d3e519c1504e15c82c719c633dc087845120ad4f7e9ad8ce0a0eb042c83a53d5886e0f0c2075297a00633ba390d0f707d9163667b8631087a03ec2b782b301c61c8466b80650372496c66f82d119c2478c3cd85fd0c0216dc3528ced19e61634790525b837201941928f4f1fce3ffc393800f04913d3e004800b252d0bbe31880fb05660b5c1698cdf19c24f7c9f08cdd185a3d3c177472187d21c82402c08d040e201493b8cdd04be4f522c6c3e904d63f3467b856f011a0acc06784a50a0a137c66b8cd900ca06cc92d8ce31b1a4c3c67785b50c6203ec2c6525b85660b2c1668cdf19ce081c19282490e02496a7e6ccf701c6033c21e84470892110c6778ceb19e633b41f48fcd0ab61d1c8d8850508f950467938c0aa81f1004605540da3460792a05c6ef0ebe0c7c88d5409835a06bca01ccd70682339a9ffc0e7020e302c0878cef0216336c9ff8cdf019e5024675940304a5502608394079816043ca02c3f719dd500e01980d107d9500621c843b19d64f1c67953ff811a057c0d682bd04ba1c8c7a49287063e10ec21e8ce519ce33cc67b83ad0f99468e0af8f1182ae335a3e5c2b523451dae2c28cf48e5312946794581858a04243b58ceb089a16049ff856f0f963c422c0c06b0e4a1ca47f98f43029a0524192919119ce024c7ee81c9232a33740728ce1059a160467153ffa4e63f7466e476b82120b142ba876b23b633b422586488ed71da43b58f431f6205249fec00f04894fae0848f2700a2337412d93ea9a8f162c6a383eca7f701ac08380e4a7f30fdc1fc8cef0a6e33c29fbc08d057e3f9a82fc2b7057a338c82f8ce0a7eb0974672833719bd46168339184a7e701bc9bc807b19ba00dc104803f006a419c67453f199ca0cdc66b53ef893633c28ddd26d23754e0e15982b5056e0aec6708cdf270633da90ec3ef24da33a2885c28319c13fd68cb91a68497092c109821104120aa415783651fea042c1d886609feb084410482af0bbe1a7c109836b0552092c1268033005e01bc0d3818327de33bc0878ff5221648729f7c3ef121a33a29f6c3ad19c94fae8228ce2a7d30ecc67253e780361e5a8cbc3f707de302c84c8ce8981b0b5422b85cf181a106420d803309ba23cc13f42ef8506096c177473f866e33921bfc5b7056a02348bd82830e7e3fcc3b087450dd2465c1bf82f0a33b22fc66e4271858209c48ce85fca7cb4d6c9f1c33319c9315e0468c56a7c3096c12f8cdd18164f7c3768ceea7bf0fdc8028c0aa7bb33d49edc63f08f14f66046808b19c24f5e1b08cd884df0adc03382390dde3e9c0ff82070f360a0467085fd06c216d41ae826ea7ab3f7460541b5837a06d467984df19b11cae66b91b30e554f4e9e58ce4a7a3098466e53cf839a055c24d801b19e20fd41fc8cef279b3c3c60553cba796336c8318129024e33640db81b519e6339c7ae849b183a33ac67883f5234d4f2e0d5878d19b11f2e00f8f0e8e430b1c21e83ed094a127c2b78cf319e21a940de86010a461c843e543c18aea0f0422383e68b03080c8d1457b8b0215ea6a7c0a7034d1b163628d4ea793127433453c789463e3a69bc16302d205ac69b53c582aa1a2c25753c382be05329e0c01f07d94efe00b907aa77b112437351978582465a9ddce331cbe097465053b986d607241b253b3820636329d8d3b327614ede33385cd06d53c4e78988df07754ed610d83c8a7674ecc0ef81d913254ece52781d713314ec6491891f03b62412988c109208d480e51990b514a147c633e9310996f0fdc1f78cb6a1a317848f84dd188d214c26a8c091012a43426a5d2031a95340e6818dd103163542682c18b1a09434e04a809321a54ebe25f84b0a75b06240f153ab937220ec4c953a9852e0b341b581c901c94e9e9d2827725ed4e9601a818125254e8e13c83c926ab0abc08080aca5e3145c8524e6d9cda1aca536ca39168a089454a45bd8b7a29b456f52ed844e26823a0c7410865470e219922d0ad9))) (q (q (ReplayFast.packedGroup 6 0xb0c673836119b20adc67180290176008c46c8cdb201e33bc06280c10226149c2658c491d821c5205dccdf058a33dc22b8ced08b633ac1e2845d19e6008c8078cef057a338415b8ce30586339c06280bf0176044c018801b005247441b08cd90996312438887150efa104440a85b519d21f1466e82010d7e00f48838c0aa01f0b1467b801108a2417a806c6b30cc6174a7e2c49f1ab13ede86183588b97172c20c4fab837a4f2c19a8ce6842b084c10a93c919e200cc00e83ed01a21004a084f49887a111c2218cef19d633b404b87da870f1a8c66d81ad063e039c0648ce305b20044039815f022233941998ce728260eac1c38cf50eb6161436a91e1282d38fe0dc86d500ca03649fb8ce10da2002437382c30572337c6719045181647ac2cb8d5987ee33aa665c3f7080233ac67a8cf1064e4f224bac1b900ca03640008003007a051c66e8fd323ce0fdc675859719ee21de21e82c71fcd219667381b919ae4f2c19883648b130b242c44835898e13f2035c2db00d6004408383ad201e0c241d2861101c91fd608786fe8ed70b3c806473d99c207fc384c2c11c7d01d603a801f1e1e0f2c6748cef092e0fec67840759bfa01d4300ccdf0b03162c67a407588b2129466b8dfd0ade01d4677858101b233d42c18f4119ee0b148ab925b19b20d7c673458180ea33bc21e858080eb129403a85818e1233da0a8cfb111a101d64068cdb19ae06b49f585808023332c0a88cef01b21804675801119be038420083fd19e233a467a8f15092e15bc2c1849f19e633dc66b824d00ea0b1492d915719ce072466c4709902233d236cc49719e1036607a80f901b118060a88cef07ee332a126c4450db233aa0a8cccb02a2339c0e181cd0392336c66b9191049a17ee7a187d0849b33d40a88ce703a233cc12681c90386336c07885fb19d61b6466c808b0022337c03381a90dae40fc66e8601018d1b66224844119ee1cf467646018022337c06f82bd056e18022fdc15119ce072466c808b0386336c07881d119e6073466b9191049a33d40088cdf0352037c22280db1a3a47647a18ce3057a1b5c670903f0b1233720a8ccf50022337c0d480e1019a037c16185fb19ae071c0e781c119b233cc66d808b01e21b640a88ce30c961c243b5871912ea07923b5c01119be019c0d491d70dce33b4224844519ee33ac39ec3d110211c261d3904082a31b642fd8cd70382336c07881c719b2022c0e78cf319ea004466f81a901c2033412f83ab02a20794290847d0022337c1618067035218bc31f87fb19ee4ef43a141518db217ec66b81c119b603c40e38cd90116073c679801119be0b0c03381a90e321c7c3738005088a15bc0a88cea8db333d403a8cf70c7e4da22fdccf501c203342fd80750fea057c67b908b19b517ee0088cdf064a06a40a6801119be0c941618cf50352038406f87031e861d7c7d886d904ba097c66e8ce319ca21dc32590411e4a0a541d38cdb19c20e1c078808d040e234435185fb0ade3c8c67b46d98022337c1928cf50352037c94388351f5603cc66e860199c2338c2c4c29510ed118e24f8cd6849b070c0e68cdb02be335a0a8c4410293170c676411b81ee03cc06cccdb101a302a042c0f326f101f66748f1719d50046042801118161cfc03e4011810a037c008807519ee339419b82570b2a497a008c0d9010a070466d80f100c6073c67981cd19ce00440d480cd01be01ec36886d90daa4024361811b04a24d6c0ff820919c2337439e93f710ca338c224843b05020c1c67b864319dd046e39f808481b3021406f80d901a600f401f8cdd19d2082412982510d120cfc0a89184810b004466b824d19ee0214605814900ea3d2408d4389a7c6339a1a9c58b04a505261268cf719ae00440d480df181601d408d80f1029233c48ea8f430dae01ec1fc803d19ea33ac9348cdc849b1dac066801d1e4e09346058cd702be118a08dccdb0386339c0e28cf3037e336406f824d04a609443b5856f063e33dc7e28449058e1c0c08d875f0f3603cc1c4424d99b6070c0df821304220db20a4cc0b002203c40af824d19ee1dac104821119ba338401e807b0da21b6437d86c3029235646734149835207248c88148849b302ca11824d007a506c66e424d82be00447a480f10352093403d800923d1093603a8063002206a40788f49209e3e9466c82c70392339a03ec0df04a2033403e4011810a302c03c801080ef111c67b40118352037c6058cf50022478412991eb04ae33747db8ce1063e09849fa8cf7011a0b046718cd719ca01dc19990410e1233bc66d940101ea06fc8c88fca802333d460580630352033406f856f0b0a162c2c48cf719d6111c0088cd7039a071c0e781c119ce33646798cdb058e1a9404580f107e61ba43778ce91fe61e6c300862f049a09449ad81ff19c2219414082e5060e338a126c0d901a609349fa833f02a2461466e401199ea161467b858b19d6111c605801119ea302c06680df04a2082466e826119c6339403b83090b4e0d4a03bcc0b19ca098467183b3075a1c2466d401199d633dc2b781a9063e0534382876d07ce01dc00680111f960b1c16093e519cd1dae06f876b04a5118e60581a90412337401e8fb7218e339c0e181cd0392336c66b919101e2118c03d50c78422084c1bd90c719b606fc1b650c78422338460582091f6e) (ReplayFast.packedGroup 6 0xd0e2e78ce3029633ac0358cf70aea07cc27a8011063e33941d68fb7074907ce0098cd702260b241668ce119ce0c941a192a680d7173c671801319ae06ec38a8cd90176044c00882cf0efa05647ff806b064a336c67383b1021605ec0f941598e2a3364018841e80d7173c67182cf0efa004c66b81bb0176044c53f8fff02be056418f8325181601ac67345cf8036173c30047458aea4f8439445cf8236004c66b81bb029633ac38a8cd9017600c412f87290aea33dc67a8745083f02340478ce119da115c2e78181083d1d160098cd7017606ec672811314fe3ffc0af91b3063e0c9466d8ce7075e410a394d12726960f9a38ac0290046004c0b88031003647440964711829633ac0098cd70226008c014801101ce03640728cef089e112c67987f319d91c069f182508b0f1134677414b99ea052c2c3857d1bc518067ad8c0a8713339c8ca8ce08537004c66b80230052004414d414b8062052c1f6429ba19a043c6739057064a337a137c36119c1052e0a5831f0026335c05d8113003600bc07180d1086a1164229844d04b233cc6768cef19be06ec04780d9064a339c6728a7f1e4e3074605815f19b5052e0098cd70176044c0a5843508b2114c2268cf319da33bc0dd808f01b23ffa0a5c01b071233bc9e6826f19c60e24677803107da004c66b81130296125c67981bb029e3d0c300815f19b6469c14d4601823615bc0098cd701764e3466f85990b2e04ac67b8cd90892455a0a5c26f19c6046c01883ed0ade3d1c00980bb095e46cc0a58f43271a1802137c38919de00c41f6802300520044137810f0fb61dac82d8fcc8713004c66b838919e6125c678940f00eb203403a816119b51abe67985d1892e129e2008cf08713036401883ed0ade004c66b80bb022606ec21d8fff01163d3c66c8cdf025616621b6d2bb19e9052e0098cd70226125c8d9814a84df004c66b8113006209bc16582cd0592337c6738ce107da15bc90283438e022342137c01319ae02ec0898031004600a400880e527f6039c0858c0b19b6057c0d68fcb0116336409584a6810311642298cf3099633b2012c0bb022600bc7ff831f04a9004e137801319ee0b5409382db0049004e137801319c6049c16682c9004b04a41b640138026337c6728129005e0cdc2e68254802709bc067801b0026097c9f08c0b010233aa009c11b071233cc224834300ce049c66c808b01763f9c3b386ef1f6217446758575002600922e8c26f01c604a401884a79e8233d21c4c4a7088e0e22253c06702360d0c137812719b2022c05d801b0dde1b0c7d884a719ce1744605880d19b61fec3188f0f19dd17462528ceb0b970fe49f744a785a63384103802507131294675434384de033c0938cd9036e06ac6798cdb101a302c2528ceb07ee4fe46c68cee84df049c66c85cb19d609bc0db872884df00a401180110f8a03942538cdb234e0d0c67b907519c618c421e8de701ce1c54673838919be049c66c808b0ba209ba253c34319ee1c4425345d18b9633ac3e280312189129e0938cd903561f142e58ceb006243141c48cdf00ce049c66c808b017600a401180110f8a039407380c70e26172c67584a719da379c09481130062315c6708177098e107c2e884a90cd1172e1a18cf71bce00a401180110f8a0394073838919be049c66c808b017615d42238ff519b606ac89382390027004c1f344a7868633dc2218029004600443e280e501ce0e2466f8067024e336404581290176044c2538ceb1eba236467944a7868633dc1c48cdf0aea1aba1a1c127025220541a193b70cd10d0e2e587c5207e18ac3178011024e04a438a8ce7102a3eec6768de70052008c07280e719b202ec0898343074a0e9c7b88ce305e61d143878c49094e33ca81fc127025220547dd8ced0ade164c3578cea9f77173c1b548158b961f1438a8ce7025200c4711856f0b2633ac357841919d91abe6f38029004600443e280e501ce1c54673838919be049c66c80bb022610fc3578cf3102a06ac760cff519b520560458f59063e4f3a357c067011623622e5c029004600443e280e501ce1c54673838919be019c0938cd9011604a405d811300621abc358866919e606dc2e58ced088220526f3c7c5025200c467a8de71e8233aa6f3c029004600443e280e50712337c9f08ce327f6501a3fad40518151f163fa87c491b306dc40ac0c70e2631223fac71519ce004406c8cef089a33ac3fa8c0b01e603c46718cdb07623ff41fc8cf08feb0364677880d19b603dc3fa8ce28f8b1c5467387c519ca0cd49e547c580362054229844b19d633bc06887c4902b049c66c808b017610d41c48cdf00ce031c38980d10226006c6768c4919e611642278ceb19de1f161fb94108efb008c014801101ce0364072845119dd1c56093837b02520d9a388c129024e11242238cf31eba33aa1c4c73f071116662c885990cd1173634386690af715fc67a4389805e094205dc0bb056600bc12880bb0af633dc16383888b1f0fdc90e8c0a8af700a41598023017600c400d802f23a2094c05fc58f1f7502ee15980310036008c014802f0022337c16282b7057a33dc6718ce10176474405f827f20b2189c2bd8cf4817f337c15e8ce10586339c1b080310052008c00d91d1058a33dc01785cd017e33cc6f384a7025902fe66f82bd19c20b1467b85cf19da)) (q (ReplayFast.packedGroup 6 0x1d943b48ff31e861d7419c831f057e02ec66b93c301710ce680c935b0e7902ee15f80bb06820b1c67342ef850249cc10087251fe61c24350829919c1085610a8cdf19ea0bbc1978cf70aea33ac19c8cf505de0cbc67b821519be15d4675856f0b8633b4221808f00e20b1403a8c0b00c6003400880d906860b2482d86610606116414a8cf319ba1a8412e8201007a100467883451fce3e9439382430c4a0c7c1a9d1a319b50d160d88cdb0a7e499a1a1c0d919ea0bbc1978cf7042a337c2ba8ceb0ade170c6768443011e0b1403a8c0b19c2081c1fe8ce907963c546fe8e8b19e60a043848401205e33c492c8462865f190452c42ef842a337c2b78cf5065e190432582f919ee33bc162857519d603640088f49074e01d4605806305de170c22c8ced19e6023c9f68ce70d4a06f493880c68673236c677432f8ade16b467a42ef80e2039401683ec842b15bc67a821519de192c2d642158ade0044165924f042a09562c78cea842b0b2c126858680eb33d403a8cf7042a33ac408801f1eb50856801921d19dd01d603a900305de33ba03ad00319de10f48228ce3270603641978cd719ca085466f8075011a023c0458ce119da33642e1856f24b60d846734075865e335c12a8cf300ea1b6212ad00319de036421e832f19ae01948228ce32706203466d81ad0de21e7431885270d8e095467688351e41095680191bb19dd08568018cef0b16351c430821507a6491412a432fa52e0034008921d19d6339437f81571eb60344198801f1e810bbe90e8cea857f06ec0de9402849b33d410a835283e733941268ce3057e023414d80f1063e0cdc0f98cd719de355c08782cb002210d47a49057004a33da126c2bf04d60234a0480f100de018c00682dd05de098467a8cdd2816082421a824d19d2017c6a292bb19da10fc675424d87e60ffc1268ceb284233c2177cce327c6339c177809325910bbe14d9409063e046c006831122361d6c3af86d51fbe4fcc1a28cd68537057c9f8426f99ca07ce1978cca82b3335c0dc872a80fb0fe41ff807c829f33d431f8ce5029e1f7c678414f99ea0564084814e82b311449ee4151821a18fc2289088829f302c22883ff07f233a467585831e29052e00b910282570f2c40840bb863e192c1a08ded19ce0e9c81b40b9a7d2336a05ac2cb0e0102ae2ef82b080d706c48eb4023802e00940088023059e41aa012c00d00560064016809719da33d421f8ceb0b063cf2011ccdb1816338c0098435002203940118cdf004a01ac1c380ab0a6e44ac31585970b0a366c67540ab863e336c6058013018610d4008851f016a131c8c88cd901564f0a035cce70756302c009815f0172031445f8cf519ba161481e8ef52215009666d8c0b0046337c00986b100d6009405ac80b19da10fc6758597278e094a012d191004a3362035c141002214dc89590b10b2e165425840238026057c05c80c3018a003400887cf0d9a0c7c67387cd074e008c8c88cd9004a1484895940d21621c7c2b7938c804b030c46f84c701561f42011c6b1086a0044072800d06be008c676843f19d6009446f84a309b6164c33486a10b824992012d12b0b2642c2011c80b1f0e1e2a009c2d905b6337c3668ce6801b00c40a58ceb0e2a33640068435088a10fc0958cf2801b1c5466c801319ae02ec0898023005200440068cf3016a009467b815908ba03940358cef234e41ec0848cdb19c6302c0af8738825707cc676406b829633ac00d83f70c0100960068cf3016a1c5466c814b19d6006c011802519c641ec67783f71e52302a012c14b19d6009466f8575001a33cc05a806b0026335c05d802300524f8439481ad19b620347a287f4816b009466f814b19d6004c66b80bb025602d41378cf70aea496c67382cd05a6338c67093e105de30b4677872d0eda476c1e08ced1e1a33a205ac0e3004a337c0068cf3029633ac0098cd7022602d406c811b19de338c14d82cf0592053c67b8ce10e0615d40a8426f804a337c0098cd70176044c16d82d519ce33840dc832520c904ae0128cdf001a33cc38a8cd90026335c05d811309be33b4047812b04de33dc16d8ce70372414a137c12b0e2a33640068cf309be33b4263802519be052c675801319ae02ec2ba925b20ba339c2db82d319c104ae071800d19e6004c66b8113016a036408d8cef19c60a6c16782c9029e33dc67086fd0ef209ba012c0250e2a336409585cc84df1c5466c814b19d6131c26f87f719d9009613782cb19c6046c0098cd705ae339c0dc82d119c20234012426f8062006c0118029005e0944129857b1b71096622a81f389be105a035c0230052004407380d901ca113c677400d805e01ac66f800d05ae50540358cdf001a0b5c0098cd703761c5466c80bb022607cc7ff808d04dd07ce0178258801b01ac66f802f03e6003408d8ce305960966388856f04a500366738339029633ac089801319ae07cc95387050eda3f4c0358cdf03761c5466c812b00ca02ec0178fff27ee003467083e705a215bc8a382588673052c67581130026335c0f992a70e0a1db47e9806b19be06ec03280bb06723ffc9fb941c8673046c67182cb067215bc38841f380d6337c18f8013029613d4017863b04a901ae0098cd700d60c941a18ce680d7173c671814b19d601ac67b857503e6004c66b81bb0176044c3888f4f1ffd) (q (ReplayFast.packedGroup 6 0x3c7c66d40d9894a14ec80b4025804a33b404780bb19d611340098071017201bc66f82b700ea302c12f811b0022037462b80d90711037605c806f19be0adc08d802519da023c03a8c0b00c6004c67b91250e8602ec675825f002215bc78b807d19d233c401f849f1f4a335c0af821519b5036600980b900de337c15b80751816097c08d800d00223d6418f8342804b02ec67585c30ade33d40128ce7017633ac00980b9023601bc66f82b724b6335c1e8844d1e820034008815706623392012c0bb19d61134009807100ea302c05c806f19be046c008919519c2170c2b780d9100a33a41ff8cf1093e125c66b81bb19e5004e05d8ceb002633bc012824719ee110c0a44013836a33cc05c806f19be0adc08d80751816097c06e801302b2339c05d8ceb00e210f421b8cf719da025c8654247802202ec6758071004a33dc2218ced1fae10d405c806f19be0adc08d80751816097c06e801302b2339c8ca8fcc804b06d467980b900de337c15b811b00ea302c12f80dd0026056467380bb19d601c401290ca836b02e40378cdf056e046c03a8c0b04be0374009815919ce02ec6758071002210ec224844119de33dc67682db1fad004e06e8cd7086a02ec6758071017201d46058011284633dc0da8cf3087611046778ced1fae170c009860f2112336a0dac0bb092e33aa06ec0bb19d61294679843b089208e467740bb836a00340088247063e3c4406e82470176339c03a8c0b002206ec0d68cf319b633949fc8cb484ab0c7c0068011028a3c42123c58f19de01d460580b900de337c15b825f049a053c67b83f319d2091c39687611fca33b4225908508f216d4872424d8aea08e20dac445036a33ca11cc14f19ed06d62c78cef089e01d460593f908ed037605c806f19be0adc08d80dd19ee111c3a240dd8b1e053c67740bb8372335c18f93d280df01d460580bb19de356405d8cef00de038c03a8c0b19ea4aec0f940bb99ea01bc1688ce105b233dc05c80dd19d6162c87a85c307a633b42ed85b70176311c922886119c902ee67082dd00ea302c66e82a904c202ea06ec06f05a2338404682d719ce0b6467b82b30172046c03a8c0b00c6111c11c80dd19da42141e68f0d0b6a0f840da805f0dde3374817917a81bb01bc1688ce105b233dc2db8239088e0b5c67380e30172046c16e80751816018c12a824d19ba1cdc1bf83ab0c5e037466d425580ea302c1308cdd049b08248c3423980ea302c1f98ce881b311e43a3908481770a0c515406f80de02e408d80751816018c00880bb19de3f5c676808f047233ac06c843f078a09840a78cdd19ca33dc8f08fb3117e0cdc15d856f19ce335c0dc8cb8847302ec677806f00221134072802d19ea162c87a40d9817633bc037801108120364679844f256a0394670814f19ee16dc11c844f00ea302c9fc847c8473053c67a86450bae212206cc0bb19de02e403a8c0b001a00441fc814f19e233dc06c82bb078a10fc047811b00ea302c0318fe70ece0f9c15d811b00ea302c03191250e861b4400680110ade478466e9379042a336c14d91a2842b0aec2a18ffd074e0bcc317847481b30afc0dd8f10817733d410a82548173338c67a80b9017633bc06c8cdf059608562c5824c81b302ec6778ce3017201c400882ef01b210f421b8cf719da0b3c04b80e481b30bbc6728ce3017201c467a801101b233dc167832f01ca0eb494640d999c6085411c8ce1057a02ec67780d900ea302c0318271011a3f9c39388d1063e0bbc05c8071001a004419c8ced012e03941668ce706870c9478843398472338415e80bb19de036403a8c0b00c609c404686ef205e081c139c5b704e509c6177823919c2081c6728ce3017201c410a8cf50022030c43282cd075a039419783090606025c67b862f050233b42db827085df08e46708207057a01d46058ce5017633bc06c8ce30172085403180e3086a1164229845b19e633b467b82ef1f5606ec66b42ef8b6e023437886ef0ec240bc2fe87090c5e0a04183423980ea302c11c825d19ba02ec677824b19c508e605d8cef01b2338c05c8071042a0044672833920b60bbc21a845908a6116c66e8cf319da33dc100808f24e60b147d8834504710ce667280bb19de036467180b900e2085467a80751816018c0088ce1011a0af461687271f620d0c19c80e5086a11643778cf3068b3eac92c8cd68673338404b8847067233b21a1cce1011a036403a8c0b00c60b3c1668cf719ce219443b43398afa160c2ed8cf70b6e2122177c0bb19de338c03a8c0b0497207c0f9c3fd19d102ee6718cf511b602e667a80b9192202ea06ec07518160fe423e854319e102ee0f98cea817333ac67a80751816038c05c80bb2082501205dc0bb19be03740f9c58f19dd037603a8c0b27d2336c078843501c6037406b80630022053c835844b201e33dc6798ced0362023c7f3876723b502ee05d82fd0d3e163c67781f326b63e7c15741f3801a004423a93971d0102ee0718cf5060e01d4605864b280902e667580e319ea02e41ed80e319ea01d460580110d42191c33082990546338466e825d19be339479283ad19b6339c0f98c5f0496406205ccceb00ea302ca028215086a038c06e80d719ea00440a7864b20d6112c67b830719e633b414080b919be0bbc66e858919c216dc3e440b9878a410403a8c0b07ce) (ReplayFast.packedGroup 6 0x43c66d8ce302be4de436886fb029901c60118ceb00df01d4605843b0d5d008e0028cd7002601d421c8447088a33bc8d3800d99ee008c67940098412004c067825319ea49a42c2807719d50006000800919be0034035d3e30026033c03a8c0b04ae3e8466e826119c633d4087858b1ab233ba006c00919be00040028cd700ea302c006815f19ca336c19990a6801b01c4006403f84061f2a006c0010012337c9ec800519ae004c07380751816018c7d28003007a3f2c66e831f00d5002603a8c0b001a3374100801301ce0004004806f0da23f0c121807d201200fc67187cb19c209140028cd727b20d8412081b319b101f60068cdd0402002403786d11f86090c000801301ce01d4605806304aa4f64373406f801a33741008075181600f40048001000a335c00980e701a201ec0af8ce519b6469c08583fd07ee338c6748ceb00fa3c542b79277234a3d3a006c00519ae004c065807518160034037815f19b6469c1fe8ce901023ec405c808d011e33844ad8cec817301d46058013000a335c0af8cdb234e46cc073925919e6125c6ac40818012004c0028cd700ea302c037815f19b6469c1fe8ce900be02040008ce5075e46cc121831f208633d2040c07518160ff467480130196032400681ff006a0fdc1e58cea80df00049ec807100dd01f6009800519ae06b466d91a7037633cc03a85d1181501c6009800519ae06b466d91a7037633cc03a8c0b232e100436c8cea80df00fc671800519ae01d468e8c0a807f002400093d9000a335c009810b19b606b407380751816018c6be40098002004c03a8c0b04be09746718cf519ba339408783ad19de004c06880cb019201d4605800d07fa33a420083f700be33c467586971e2a0f2c1ac8313101100060028cd70026039c06880751816018c67381b90002338c087810b19de336c0af800919be0c94391806f19b900260008ce30012003e03a8c0b0026043c67790190426332a000c00900ea302c000826104be020466e820919bd000600980e700ea302c031800519ae339c0dc80011fce1c9c7e9803f19be0c9405c800f240900fe0048075181600fc01e8cdd00d7082400980cf04a100fe004800519ae339c0dc80751816018c00980e700021b9c368800b19d200340088fa5234601f466d400b80ea302c01f807080030024673800519ae004c06780cb001a0234047800100163384676806b19ba082c96f8ce9010201c43688fc3017222fc66f40b9864a090a040c013019e01d4605825f04a2337a038c01301ce01d4605800d00220ff403d91a706a501ae004800519ae339c03a8c0b04c201ac66f8325107901ae3758009800a335c67381b90026039c06580751816003418f806b19be0204046808f001233846768211017233a496f8cdd00e233bc8d3810f19b6338c0af80ba80fb004c068807c8177051c7da93788173004c03a8c0b0172338c08783fd19dd02e60408009063e001466b81b9002601d460580b9234e336c0af814728321c0a05cc07507fa302a040c31f00ea302c040807103e5020600980e700ea302c0318cef234e043c66d911719c501c603a801301a2117c038811100fb3fd41b68cea80e301d41378c0a80df01bc7f38fcb0e4e003c1fe824919d20fdc2b78f1519d501be009810f19de01d4605808d04963382035c005047622e2012c5270a0100160098005021e33bc03a8c0b08023f14678400580ea302c671802519be097c0378ceb093e12a467880050da201ac2008cee80d7004c07380cb019201d4605800d021a336c0b5937900f601f466e803707d23dfa002c06f19d6127c6788ce3004a337c15b80751816097c00980e7080233bc8d3806b19b601f438f816b0ade0012035c1fd00de33ac2528cf3093e33c4671802519be0adc03a8c0b0026039c031810d19b605ac0d8852500d607946768ce5074e0eac673833510be1a8c28084ff0892131c67b85c30c2a3d5a037c0751816338c0128cdf00de172c679406f856e01d4605825f0026111403781b11d8101be00980e700ea302c394824d2809009600680110e7e055a009c013004a33bc05d8ceb00ea302c0378cd703761aba037c02519de02ec67580751816127c2534013804a33bc03a8c0b03e603646708095004a33bc00980bb19d601c405c806f19be0adc03a8c0b0236018c00883cb01023f9c0478ced08a646540728ce705aa163405d8ceb011e33b42298f14810303646708095004a33bc05d8ceb00e202e4008808107da46540728ce705aa1632040c72700ea302c03180b90236004c0378cdf056e02ec675845319da023c374870f04be116467991d70e860094677845b19ee18c417983a701c60364670801101ba339c0a486a3074a0c7c1b0824319b2003c0408176829302e40378cdf056e046c03a8c0b00c6004c05d8ceb08a633b404786f10ec21e7412f802519de116c67b86311f4e0a0422c8cf301c6036467085230bfe33c42da849d1d99037605c806f19be0adc08d80751816018c00980bb19d6114c676808f0de21e7412f845919e6475c3a1802519de116c67b863105e60e9c35287fb0a02336c290926681b300946778013017633ac05c806f19be0adc03a8c0b04be046c031820718ae478c2b7902f07fa33a41e585c324d633b41398cf6804b053c05d8ceb089a009467a84792176191406c8cf30362)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3c1c38311112a2264278836706ca05ec193414986fe2d8c11d84f520261fb436483c706f6118427881ef104218e422f814888c308ec27a83c706f6225444c89c506f22a6c24185350a72071424083b708c244c2241c37f16c6404c11d84f50fda1b241e3837b104218e422f837f09de05262a68b2f096a0522240c9c506f22a6c346823b112a226429a8539038a07c41ab915304ea0394230c507112a123c246807502ee017494942878bde3bfa0a4c14916c508ee51f8b5308c20a1c5b3823b096a12045b28f810fda1dcc4a88b2f096a0f7403c84068903130c11dc23b163e0f6c231c4ef091a224422dc05d00ea0f821edc4f11e1108ee1bf8b63050e2d9c11d8b650cda1a443f686c908c218e41bf83db16c508ee22d83a712a211841bf8b630cf628fc5a982e900f218e43ea87d710521eb439884f104ce15146a98b2f08f208ec91b8451089a3e3222dc461050e2d9c1bf8b6316b619cc2f7845b16ca0cd49218e8e88b70dfc5b186730d221fb43648d0c887315442bc4287850e10e422d846186fe2d8c2338b2e88b7116c7f78b0c88b70dfc5b18287096a41242f284871ded0a1e22d854508be0dfc1438899112a116c6a985470a8a4124005c45100150a1e5b18d150d6e1ae45b2866b0bca0a1a22dc4f1138a0dcc2b58b1e8873130c5b242f385e6238220fc0bb0d2e4aa21edc2e9147d0f062f0917486ff13bc1bf86a0875713bc15f43898f5a48dc597438786e627121bfc37f0bc22a6c1c38b6506f227145a98951097a07a21c3c69f225e130c322854c86ff178499e85e1153607bc1bc89c486db14345b3435395360de408f89c4868b0d145ff85f518050d162f485ef17f908b66008c090bce301a021c25b04020a3c076804304590d0e78e93b305610ce62f48483247d0b562ec85d305aa18aa19ad15f0c650cc62a18fe2865f47e490484bf0a0a34f48809395024646ac1e690851e72152c84a8cc106224b6c2e143278d1612fc9459395091a085c83e42f38a8a3c642a341fb821607ea177c4b102420d5216cc8c125e204ac8ae42d184ae0b5c1b242cb872218543854037869e0c441c58036858b37a46d2815f18f50b0e10d911c857f123c246805d07c200c41e783cb095612c40e781570aee491215ec36f125d0a761c882418482421a14dc517210d0a1e8da863284e7153c32a92130ba909c625d8f8084df08c411a85e12059095684890c084a7057c0d69022849b18f4350424b82ce4662124c0750aca3db492a4247896e118427c8f64848b42b4727883084871a04288861f0d6509061dc83b7219e1ad211cccb1084632ba117c099050e345a10ac5e926b1084e3038c8c84231a0435b4209a056393c0ab42078882149427e41f38882467a0dac123030505de0918159837e060a0a7c3771685053630391088293119c62141478b4e443a093c5df04f20aba08dc4690c6503e63d6874b248215a206ece771c8a097466a40d9967228dc5498c611675032e1c88792818b181c35a40c39d02454c1c5812723d60d32060c60524fd02ee2f082fd0ca502e630590c8816b15741f4859a810301e4650407d872a43b203bc29d11b901d6018801f027d01c657f8ae708d22b42004c0091a3e343c1418d1880df36cc6c2815b193501ae17e83b6807f1a241a3857f248900f62ad85a8806f19fc9519137076e0c9c33440238bc211e2009c10f1e5500469ad8480801f177c40c82ab0bca3a92006c5df04f21762005c2db239500260048e7d051638aa004c28f050e386a002c0f921e1000e24c862b08ae1762000c009063e002c66f800519ae000400980031f3e33749ff93de800701d40018001001a004a004c075000600040098009001b338c08882bb047100260058cdf0002001466b8013001a339c0048ce127fe337410480b480130034673800b19be00240028cd700ea302c0018cdb02be004c073821106c233648278037007a337414a822e801b004c0878cef0016337c004800519ae01d4605800319b6057c00080c50182039c163897519ee01ec3688e3f1a85002e672800519ae01d4605800319b6057c00980e70016337401e80010586339c15b8ce3075a0af4670800906a20c7c82793d6801700041618ce7056e338c1d682bd19c20b1467b8295060a190467a4009800201d4605800919be0adc16282c3057a09746718cf719ce338467a8cdd19ca0eb43208295060900260008013019201d4605801100d6339c15c941319c633bc137800e8007004c0858ce300063fd4675400380020ae467382b519c20aec67b82b719be4f8c780400180260004004800300e2469a004c07719c601d4605825f0012337a001c00100ea01dc0098111001633b466d802319d6001466b8c0b007e337c00186d10df63f0c2e1856f27fa1f42005c00519ae01d422184410019000e66d803f19be001466b80751816057c03b80130222338c0378001004633ac073807b0016000c6748f170ade17ec9c6403f80de004c067919d000a335c03a8c0b02be01dc671801301ce4de4368900900fa00fc670407d80de00040118ceb0b023bd2004c07719c6000403a8c0b00124f4203bc0010026043c0388cee80df00040118ceb063e01dc66f806f000a335c0098075181633bc8d3810f19b61f3c6714077863e030c0028cd70026039c03a8c0b001233740388cef234e) (ReplayFast.packedGroup 6 0xf240938f0b1e46040449e80e5136e0e8c9dc90a906d23a140bf86ae8a5f4b14006882305ba18f41e480570436447474286ad0a5e10548e845c193724b1493f86151bd617943758311136e3b2c40086c91372170431a46eba58a49fc30a8deb0bca156c13c83650d5a0dec36cceff1d0914be96286ad0cca0c341b9836f259e26dc8a785e5001a09e4357836906f61f3416d852f269e152c4e18d9f0cee264411e82e9065218d436487568d9b453c2e7800c8a5f14bc363cf2109651abe1b9836f137a0c64332840902e20d7c3c58e931a2a37ac76587fd0f1e12bc8b284c3137d1ab6967914f04f20d949dc82db074a19e43344595a0520dbc2ca46a59f82038420b467f8aba3f2403d46738a6e11d231ec279210514b604a852c8c77033499445b9884216e2312c39106c9183e77b8efd1d95009e013853e8b4316847994601844a089c55045ff8b523af22fdcebf25a6397a2f9c6b5219e1ada03dc03b01e2059403d434582ae07046fa422d868a08b22edc551246d0eae33e83aa82df12e40b745d188d218e2189c313006a158c922443781de10da2e7c457082d173628793c48b9730a40b18d3e8b93058460d45c185d22642096c153025916866fe85708b3703a48f94437884610dc7e345979aba48cc6d1459586ee276a2c9c60725e1163e28d91a88b1b0dbc01f4589a51a3dca202c1ab0809002e086800a81870c540614209824208222c3c1c521dd02c608180b08a0b14147c94585887e4ae22c0c42127a90dfe277837e8af70a5c95840b58d0e02d22bbc2fd266d15d634385a08abb061c957454b8bba4a62010c02d004115262f08da08a7f13ac2704177832a05da29ac683126d08ce081911e8417082c119452b87424372294c115217d148e22a8f6a8a234bec356450599664dda280c15d1d05008600c802089ff0f2c24944fd889a0cc2254cccf0de5129e11882350416482a243c05b1efd101607593ac87c704fc02e915c87bf06cc9c5438980b20d4e1e683e0869306f4352920685af04f409d881684af0b5c12b43438976369c7c54149896e4b9c3d087a30f5a1fa47629236807f0d245b28149169212dc01f86950fde1e9c6528b2e807f00fc58f814906862d221a4c03f10520d2433c83de86930f8c5ad835316c605245a4846b06922d9c2f783890c650d4e01f88290292091c1a943e38cf600fc41483df89e60eae26082bf1f210e260a48b49007e2c7c3ee87a70a620d0e0ef8950848f178487c403f869200fa088c1ed077900fe01f89c507122d8c0a48b49165e11a41d58b65048e044486185e502361f5c3b883df0686100a1efc3d9259504461238b2f07562d940a48b4907122d8c234803f138a225444c84f50a3614a43d286c9023618e42f282dd0e1642b40f68a3f05ca2a6c053814908ea044493692ca848f2cbc0a48b4907122d8c23483df09ea091c29486550f421eb491b8b5287bf2d9c59783ab16ca05245a4838916c611a41ef8b3d09ee11d42608ee887bf2cbc1d58b65007e27142e484e4875705245a4838916c611a401f89c51126225c34a87e70fda1fbc3c086c90f4e14a429884f503620eac5b3835309ee13e41408b3d023618e427285f301ee102437487bb22661b741ef809c87570e245b1814916921a0c35985e5023500fe01f8b670d0605245a4838916c6225444c83530722421c8848e4f09ea146c2f291310776074c29587a50d92046c597403f87122d8c1d585ef16b600fc1f18b65094e121a1f1c38916c605245a48951090e28fc3d1846b00f21dc4202834387c6152201fc6a309ea0d0c1238b650cea2c34951834f06220e2c01f43ab82922d241c48b63090e0eac3d244a79cf61e8a243c149169225440ec838916c611ac29844818c1a32321c4c14906a6178487c834902922d24597835325b22cf4232838922a2074c65287a30fd2178434a8b6509023cbc33e84c11e3612ba240c34902922d24597835322a2074c65287a30ee2119417e85e125b236d444a80cf019a03440869123020a254451f8079109a101a1c4c14916920dec1c58391161a2d9c33a84f7100509be2f082fd04de36821c3d23707ba1dd21a4c149169212e44a84267847a099a1a1c4f516ce19b4123c951048e0e1c0a483430692178417e91c901763144789434982920d4a1a1c247163e2d9c0a48b4923e22d941ad84bb090e0f1c75e837b1d1e126c1a48480848f0e1c0a48b4916ce091c5ad848316ca19f45a98a3f07120dec4a8807909720d0c2538b1f03be0c441b88a9b11e60d9c1b28e1709b647ac28f834d01a2499c24d86ff18c5129e0a4834f00d60d4a1a1c149169212e403c837b0aa22c34747823d163e317454d85e122a20bf40e9852b0f461cc43d782650af2086c2f2834322910e265b38387048e2d6c5a985510d560e243fe44878d1a2d9c58f83c706f63a3c345831106ca47ac1ad888489071a342d742478c5e05245a48893112e15bc2d38b65096e3e043f787a70ff21b3c1638f65048e14ac8f78ed8870f0e1c5a944818d0e2d945b38b1f078e3a3c230c3110cd10eae3648e00870f2d8c51f8149169211ac4a884b900f214a43d18771080e0f74597414982922d94261921b0756052433e8b6486ff1314247436d89e223d48b4423b9d260d9a0a4c23b02920db2193c4f11ee9052611d84f5078e0dec3518149163e)) (q (ReplayFast.packedGroup 6 0x19b4354499394660ddc4c94c1d83de047a60bca2706ea28ea609ca3b06ee266a606c8092139302e28b84eb2471302628b84e0980f2cc401f840b167d287e50f8a409807037c0668306970729045b3c377133d173625f85cc949f293c1b78a3896cb2be41ba8b60855b4134156400ba39202ec005806a96c7102c59c4b5b86de4afa5a9cf6d17052d265078af301362f0259ed1cd146d2cbe06680d10a3d01de188838b023e01da58fc1031aa92c36188838b00ef3a048a98e9300ed2b9e2ee86050c992b6e16e86ac873b0e6c1ce80e48f9f2b043e742d789e60b5c24746ad85561ab415645918b2212ca470d39511c12b0673c848e953719b427b8f6694db4e5425f88e187c2238252cc4090a7d28fe0e880e493b748ec22e8c8c849b054c12649c587160ee211dc23b069926ce27b916117a9188622e88268c3f188430f80e492eb0dbc528495b86e60ddc58d495186ee00fa431c0a907c118661ec812f07c9185e93f86170c321f7c43180e49277156c97049378bbe43e2179c4ef241212fc17948f586ae0db2271c4ed09c50db60f791fb06da0f6a46ec6170c32039246dc3110bc2091c1b2836718a247ac749834c91b319048614715848e13cc38a48d58c0e1932468ce6f0d6923063d587b726b122fe16e83c891731a7c1584899a5220e4494688930346225e0bc8808912b146c072489387220a9414f9291032e0da2442c3b10be521c6438884d909a108c2108d20909b3a742138d24847308e44268421084e305a438cd271d62109474f4865873e1c2a184c1010611217e3c6917c90933e5c888453587224a346ee82458a6a0912394c5090e5114b608f92c4802f005c29644d9802e136214ec01705390c4e00b8312890f005c24345f3802e17ca16bc01705ad002e00b800a86db005c1b64241802e090212ac01704a9205e00b8816908f005c49d4147802e051a122c017048920f600b8fd6906b005c96f4831802e4ea2413c017231d208e00b93a69043005c6dc481f802e4d8240ac0172731202e00b92f69013005c8984805802e42b2401c01726491ffe00b92d08ff7005c41847f9802e433a3fbc01723c91fd600b8d9c8fe7005c6c447e9802e35123efc01710e11f7600b91d08fa3005c94947cf802e3cd23e5c01724691f2600b91948f8b005c82c47bb802e448a3d2c01721951e8e00b90cc8f27005c7b8472d802e3cda072c01701c900d600b80348d67181c13c872d0d651436278862310d607a205cc0170cf2143426180b88f1705f44d8477d8ac23dba3bac50922c11dc6912811a8e5b438c396854a8ed7005c2ee86070c9a1cac3f8900d0ba6433433180c48223005c120839921aa44c4088475d82523eb205cc0b920911d6e34088d48eaf199c18887cd0ba91d5613c89b300191d1600b817d269a1054949473f8cd21cf600b90908e6f185493f43a18742187435a472d8ac24c22395c5dd25351ca61c882110d7220cc7fc84e9181a1382393c68309c61e3491c47258c2a491a391d2c10d1d08e611c8c12870708f41c1471590d6047a388cd6d184a09746b0470989d6124a380cdad1b011bee61f825b18791bae0b481631a751b662d581428d5f098464246a583da2b02305c27d06d5170602e93168b7b4b0c8968a96853b0e44946829c8233046466692611dbd046608c8cb7198516e670e86971c4d125627984948a8b16e43194245848a42b4884442f884610ba297c5bd14d90b0e1618d4a89b3024c6c142c39a06063c0c38cfa85070a0c685424d8d1612c205cc6b70a8e002c2a240b188ea3902052c827258a208c13c80a50162199c331855b22de4ee426c8d9f21c6181c16186b325d61e2c82c8c55079102c605292c504f2453c2a586150a5d029696289b904f237ac05c89b706fa19d4058914f0bca1aa43ff8755014a4ee4186824d0182270c56d8990849b4b1413c80b1229e182c2ef8d9f0b82000a052c9b9258a02c48a7860b1bd602e44db867506fa179435487ff0eaa18240068279104e208c1d280e506ca0da41868319062e060c20a93a509ba2644052863d15b6093474d85c11b3d182e30c860b0a5f13646cf40b181724b1413c85df0cce156c1b293b909b20e946cf82db05ee175c31e80b10ca102e696282790bbe209c41183111f3a0d941cd852f0792049c08080e50c1215842ad84d91b3e02e435285d68c13003422b914e8a5f4b1413c831106ca0dec6f5852f229e4b3c2f286d88a5f4b1413c8f9d0bbe209c41185630ab613646cf852f0bae182482c863d0d5b015c11a452fa58a09e41888365073645bc7ce85df0d42137481942c393863a1426c8d9f258a09e42ef88271046175c8a789c10cce198c2b08365277214bc4db893d07360b0c352c2790bbe0f2482c84132746006c352452f863e447410d83c920b20bdc22a90f3074913664e192c504f2177c41388230c5e14bc333916f06ca4ee44e084d91d0a1ab42f285ef0bae37ac1d0911d04360f24093810101ca104c9d1801b03051ab674292c50cde494488e82dd276913664dc92c504f218bc4e1852f0cce0d941bd85610a9e264417484d90c6a1f5c3e987af1df615e48e789b7127a37aa26cd2c504f2177c2f285ef0bae37ac97590c30d42136420b452f93724b14006914f08ae17944e182790bbe367c4138823138214bc31a87d50fae1eb43f488f10436) (ReplayFast.packedGroup 6 0x33667568ea319b232c266dc46719b534fe44a8e6c8a97198c2a546b7a1ce1ada69dc90d20ce1592696c5d50bae158420b46b79f5a1ada61bccc300aa049a4bec54f22811b3e1e7856489f34d0427c86ce92cf25f44b381df1409279e6c98c3692cf259c4be89e6874b0d949dc83a4989f154c97a498b930e262c2f4898c83b7076c48b45978b2e313c61b462d8c5a1942695c78d09364a0a68ccebd1bee05846db4c5b98b634646f84d2582fa13b420a84e69a43038c7b04d1f9fc23f62315c0cf01a218aa68ed355055526064c589851dce26024bec1d903ae2e7a0edc97d03b6259a68cc3f31be52a8e5518c5a9a0f1e3480f83669a0b1a0c30d93709a0743dc25848e1897e22d483388e08fb71f6c6544cfd897e33a645a83cb11c1320e2d48cb498bf08b475f4c0f98be12ba2d2c687102e16925e5cc8319d1143e227847889931324018841c8a17143c285879285870b0c6074a8597962a1267dc57d279132b63438f5305dd327670483f71c09165e2cb816502be3522488c23d12213266610825b1845317e0708fb894b7296c232846b14bd296e538846714b5248e62f892b096e248a62fc4bd097229ca627d233189d1d1e75d87da80231814008874685870b0c12e8c5e92f7326464e4969995a25ec23389688017002c9544cf599ea31ea67bc2cd060d32b6232846b12d531fe72d81631b4931f663f83f118f9320e6568c8307fe3992656c40107f631f264ecea9195a327267ace5507ee3962001c0030ba933ce23a811899e340648c983ba8d5f1abc94f8c7304be389a357ce4d0d5e384a677cc731c820fdc71d470199de097c3804cef9aee056c6d44ced9e3e41b2005d20d001533a66748c8499d738b41fb8e2e99d3399c1fe8e7095472a8c6fa4ce799ce320c1fa8c7e99cf0fe42008e6899cb321473383f31cd5338e06780df03e9337614a9304960711ac5814547889e151a65cd16b1da61a3a654ceb919420ff47514b159d4e2c549444c999952326c1fa8c9899530fe46544cb599423ae41fb8eac979729842058a68973b11945e54b15a54a0fbc64b4b03a63618e2551c3fd1be1294e7558eb6859f0b3c313432f865e22d2528d183102e2082523c66d12ad0b5e16b928a93cb11a408d8dd10efe18e49a082bb03623ef24acc09501220aba4a8cf9718f515e62ac85f50af11a766a887c50d3a0392347c5e9244117362e6868f12a1173634785cd12b1277e1ec812f0929264e1b8892e92c70dcc81c4759a06a277a2e6c5cd0eb21a3c338896306de257c4a6496386de258625b894a8eb31a3c33885cd0eb225844afc99323791d6625b895e8d1f12f42e6c5cd0d1e1d624a8c58d12c51a3e523868f0b9a25444f24a478b9a1632347c5cd007e0dbc2e68ba10b9a00fc2e68a530ce21a3c3f3874b044e448430c8ec292b325641b7894290273b8c5518b028b9b291c40986950fce0dbc2e64a4790262dbc5238b030aa6089c6de42bd86e20af2498c93106ea2512525c3732219264e1ec88b492cb32ec598481392ca292c3468359097e204a4b2c68d06b2292c4b28a510ce21a3c3f387ad13262e74527c36f19c9264e525896513261a341ac81f706de32d45274a5183ee4ec4527499383ee1a34338868f0fce1eb41ac8cd71326154c9d58b1503b2293e2d98df692cb292c346835914a225942d984f3149e01e46508c758dfe3e5c041924a949f293c4b2cc7506de25944a5932f08d2251a63ac36f1239293e338868f0fde1e9c1b78a4f1482077c6e88a3494a3292c338868f0fce1eb4346835918ea29445ce84f30b6601e465086ff010604146a74b9d92c237bc4a24b15973a37bc58c4a518ce21a3c3f387ad162a2942525ca4b19ba32e41b78d2c99bb338c338868f19ba1f9a65cc247197133961b9890899c7091c0f44a4b99c619c434787e70f5a292c66b4ce38ce21a3c3f387ad048e31d25d6c07917592c563388a4b8aa6292c83b8cbb1629292e65d8a4a98eb44148ff8a8fa16a480c1128a8e8c6731d43194ce19eda3dba66fc46b159133763d68cbb0b2930a634384bf1851336e2358bb4912b147444a4cd9a6220fcc6504cd79b8a2c6a3ffc1dd1f5117363d68b0b19762c122c8c0e30ffd163e3318590804b10ec01242f38b9a0bca2c3c6830b1d0d8e0868586856f0d841b14043856e010a667c0631f49332e2638ec89007415440147f7a51a1fda418c09110611ffe06b87fe8a57037c29541b7836e4be2117c2dd045d081e0d88206800b06c4002402583620092661c5df27453306079903c80db4a340364823a51a208a405d28d101532e60f48f7a95470dd45514cb7837e1eea65ac3731a5626fa659d1c1007d32c67518ead07de3ae255fc03107d20d52131c4b7097a098a402cabf2579146e884851b100932be1c888d096b72d6c97192be99231f7c808496592ca0dbc4a94c498bca4cfa56bcb9d06de2d1247dc8fb227a2392334cad70cd108461c88210934f0ddc62489a6922b0ddc48a49e183b214c24adc95b221a278262fcd0719fa34146e94c5d8746393a4c7c37706ea263a62bcc57131e0dd44c84c5786ee0de450e4c5180620d520e6c1d1039a12b21a4c449069131261ba9154855b0ab41554c478fbe0eea61ec3570539296683c916b09ea2962616c35722d10bce28782f29853482447083e905dd309625f836c9467))) (q (q (ReplayFast.packedGroup 6 0x46e438a891b14460a2425d842889f312a480987e70f5a089c272c0f90c3215b2254cc57044e19b478384038a9e4a2a05ec37520261f9c3d684ef080602f4510822723fe03e41c591530d422b3409790110bba15ec7c340bd89de0dd480987e70f5a19b4254891b0d1a176c1ee9237197612f4514854f14561a2443580bd145912a680987e7044e0a8407c440386ea35444c790130fce0e063d6832d844e32f20b6c0b320261fb439987e70f5a19b40a0816d065a0e042798403146a08949119201007e21ac59882e504d20ff49c744038702404c3f787a709f228e48dc8715146e290427b891d09761dfa1c0d0130fce1eb462b83792402318401f89c3062224ea196c141016605b480987ed0e661f9c3d684ef065a28d44a38225240200fc4358b3105ca3eba196c4ef20261f9c3d6866d065a247434685db07ba48dc65d84bd147a153c01f868910d6290405ec5b308ce1c8c62480bc865b13e40b6d0130fde1e9c3f687730fce1e043d68a9102da2a54133c5db080505b65488a1d20261fb43b987e70f5a13bc49784bd07ba32ec03c803f080e21ac2338a9c82832b14059814104ce0dd413385bd147605140b642678b7a2b2c80987ef0f4e05142548ade828b1a2418888e0828302cc0a081450b7905b680987ed0d922cac5a283810e890516279837520261f9477d87ed0d921f9c3d68b511656099c5aa886b007e4c2c66984f50812102c27280d88283289c56590130fde1e9c36587ed0ee6051456f84b725ce119465284f509ee2b5434584eb127248e403c81d90282101c4d6861902d9051680987ed0d922bac565826715de13bc2de886b028a2bb2133c5ef2441051680987e51df64c2c66984f50812102c2728ad481670cb4059856f028a099c9c090130fce1fb43f787ad0f021dcc3d3886706ea28d42018a3890cf404c3f787a70fda1dcc3f387810f5a15bc5128403144110a62348a9a84cf0cb40a284290c02219c917826706ea1fb46848b3506f21b2478289cb070200fc279886b16d5219e5598ad30f7b19c434887498fce0f748904429865a0514336842906ea3c1401f874916520de44dd84f31aa6364c4358b308e93051427cd0130fce1eb41104429865a051480987e709f22a4411380f922420ddc09783d907ca26aa201c4b725ce11941ee8cbb09ee10a482e840289f30cb40a284f90d1a1d2438a83570b6611d42328eb88e9313e480987ef0f4e1f9c3c087ad120e12ec2328ca507ba15b46d6843289f3404c3f387ad0a5e32f20a2cc17158a13e40a28aca89f3404c3f686c909f216f490b838106ea1d1638a8b5489f3404c3f787a715be16f4254c7e909ea13dc8b08ad487030b942e8432d985202ca133c69106ea34220a2c375165502ce05981452702404c60b8c570fda13cc364826706ea28f451a8a39223a047c14685d110d62902133c715118105165a480b31702404c3f687bd0d1a0d5c0a2826709520cb47828225007e0e0471944a9a0261f9c3d6868d044e44748ff8e3315820e0643585aa865b2a645468579087200fc2f7886b1539099e80987e70f5a13cc2758907150626bc80987e70f5a269406c84a91529051680987ed0f7a0e9c57985bd152e0dd480987ef0f4e1f943a887ed0ee61ccc49c8adf15562bac4348acb10ce12ec187823d09f20cb4194811f028a0dec1c08bad027a1d1456a84f722f237ec0ee815f0e92099a5d6c3e507b22eb254bcb45129a2d4454b8b0b16564c842bc8b5510d600fa5a4cac50c0244745b24af389e616f2541c37518c244fa4d7c22706ee44744d747e9896e4b9a059c7e9016629ec5418a4525024472059c7e90d1a0d5c6e980b30c02353a059cb5915e6260c5078b490266088c6b180b31a151fa63f4868d06ae309462b4d4f8b5e38ca3f4c68d06ae374c6f190130fce1fa41ee8d4e9bc71a341ab85bd1ba745a47f885af208a095c9dd48c1945a28a42f788c09b8b0d5c1db4db9805e060a6d6c1910eed311e3c98c468fd31eb4955856d0eee0de41bb8a988a9b1fa427045478a8e15325e3d2212662179493d4af5976e2f1c6cd8bb095830dd457a450f864e143c1ed489189de3a044488ac11dd5207e4ed86851d0205e440f829c9b5301f408f4da7875a44ea6d0c4f303de3682287c10f0a1d368e2778da1897e1532671c03507d212ca316cce31e963f8c3164d9f8a2e48ea120c3950d0a09026cec27d0fe5366e2358a9a9b2711ac98f4d59905a35626c4c37b22a1360e34685e906ae4bba6b0c4671ac135f64cc8a389adb041c15849ef86ee27ba6b0c68d271e0b746aec2b105563e5c9ad85b3028535661ab8b0093330ddc4cc4d57896e2c226a8cd49135505361c8814c937f35444df49079aae0ddc1ba89069aaf24bc1bc89089aa712dc5944d5186f20ddc54a4d4f9a92352e4dd8375135535261bc837715210a6e341829a8a27144c0724d479986016409349718396039241cd163075a0d92254c4f7068503560dd84a881a7034c04a80c901aa035c9278f27107115c62be8570907302440048143107125b64b8840b12d92eae2e1926b0bad2e6674984ae94c3114422786b893430a64808409b9342298404d8a2e91832884516811b14491ace46091fe8a9709e42a586b2971b2e345d5840b1731351679d90fc9a87187430d80e48d3b178434e4b71881638d21cbc39716e1) (ReplayFast.packedGroup 6 0x50405e8381044e0a847c2438186ee268a196c141017a02cc6fc832389e223cc19141eb81660e4c20180b282830e040a081eb20261f9c3d680bd01660a041d38393078e0cb4218822723fe15b407c8bb707b204bc25b870915e90cb680987e70f5a32ec80987ef0f4e1fb43b987e70f021eb4133832c8a1f4d348b084f525e61dfc25a915c865b404c3f387ad065a29ba1e3d0130fca3bec1e38bb5177e2ef42f49079198a13d48b08bae878f404c3f787a70fda1b24287868f20261fbc3d38be9078e1fa2287cbf717ce25fc23484bb15361dfc9868bd2878f13d44d98be88727177c1e481271b62024405484290fbe1824333873d02f645ba1c0c14103d602cc191d1fb0d1a43e427d85b306460d5c17a82a50a1e41148b48f8709120e3c3ed8cd8864740446ad8ff0828307ac05981410e2907ae1c081eb20261f9c3d680bd01660a041d3832306ee100c1e3839313e237bc218439386ee404c3f686c90726404c3f387ad044e37bc2b680f91226280c1ec812f097611a43848a9b13f5100e13c8cc31a8e30dc00d801f0e121b343338f8922dd0c8e1c081eb20261fb436480bd01661a341bb899b13da282c1918402872735f497f899c870307ac059868d0aee15241c9835704ea0e021c9d2a900d63d2c07f87ca87030e2c74091511e9632da0f5c1eb20261f9c3d680bd01660a041d3816d07260e04218822723fe406a218d0130fca3bec3f686c90cda297c52e8843107e206c98e881d0bd218ca1c0d0130fda1b243f387c10cda0ddc1e3838110a626721e3c66d133e37045094393a00205b480987ed0d920ddc505868f14110c8e1e482791da2330c0938357003a013480c800f0b564eea0f5c0b30aee1524346827503d60d5c1c58e8122a206fc0f888cb11e507ae954806b03d61eec1bd847125ca3bfa10ac36123e902f605e80b30d1a2d6452288a5166a228c10a8323169e255c25d86950fce1fb43f787ad0d921e9c1238b6b0ba237443bf811b05ba0b8417581d526821bbc3cd84310b6a177c30182ab056215bc7cb83c68647085405e8b59166a13c41c9803f064619ac25f82bf06d913ee87c838b1342454a1c9c215126e02ca10ac0bd16b22cd405989cb07262d3c4ab84bb03b21a543f687ef0f4e3744298821516d6117c01f85e105fa45242f287be872702f459a80b302da00fc5ac8393097e22421c9cd0906470f748de4215817a2914059868d1da20f2413c8cc3024e34241ab82dd05fa00740268b6b203249449dd85e5103216aa05ec0bd20261fb436483230726085401f84f916522cc42f48e0089f3404c3f387ad1975085605980bd126e0852214c2790eaa0da48b98457112d0f1e8f586d8872702cc05e90130fce1eb41c9816d08610e4e05980bd042a07bc1918b311d660d0e2d1803e864702cc05e824704290a6666290a1153508761ab83bc828315dc17e814120220dec1698393078e1a7427a84711135085680987e51df61f9c3e087ad0cda0a0414c8343007e47fc21484e3146a22045948b31043a207410a931d0be20c8a271c7ad086332ec01f4429a0261f9c3d687ed0bc20bf496c87bf0bca194422f8cbb16522c9c6a98a9a86870a641a184291da210c2214d0130fda1b243368b31079209e416e84288863404c3f28efb0fda1b241e48d47186e0b7438484310ba22c3c59f8f7d198a0dec2f2917288630f2416e827920261fb4364866d169649440078430864713ec1758322886317bc5a34299a0261f9c3e083c102da00fc14c8430895317a42a2429982da00fc277838b22a61a841358299042a44a41dd8409180e224429c853e8863404c3f387ad1b062592214c00f24a217bc596434385fa0f2205ec0b320261f9c3f687810d9202f4595834309e610c45a284a9007e4bfc21444a98bbe21ac5aa85d108d2046c16e8d0d0bca0ac45a8911901321024899443183de05b401f8eb30853091c5aa43439656404c3f686c90fce1e3c2148b45068600fc97f8b5525b23a0459c817121fd0d0e5958429168a404c3f686c906862d5445f85d086872cac4e08429168a4b6459c84f706862532214d0130fca3bec3f387c109de05b401f915311e609ac5aa916b14b22d8a05ec0bd1655100e5008a0b25fe282205ec0bd20261fb436480b30d1a28ec5a2840308522d5497f85d1007e0b742ef8d5c8807404c3f686c9080628ec4e090130fca3bec14083a70bc20bf42bb854925b20f249ad882d167236d401f84f7198a102c21885f90686392c6408cc11c1d10a658590130fca3bec34682fd0aee37141bd8361078e3df427a84e31671100e5aa92ff0ba222fc01f40bd817a2caa0b6c5df22e902f6059866d017a05045aa8d83007e177c5aa8d61147505060f7868d1cfd02f680987ed0d9219b434680bd16aa360c01f83c904f20b7400792510bde2d4205eca3b05fa15dc2a4935b1ab102ce05e8429080602f40a08429250202cc0b68375223a2be41bb8311095226d20b6c0bd028210a4059816d06ea4a045188941197a1ed439a838b20220b747d7416d817a05b4214c0b3028202f45228aa10c0210a488e8b6106f20c444e584a99276047a214c0bd166a2a8452281410852255c1ee84bd22b2117c6d04429817a2ab2201c37515a505b61ba8377136902f60a080b30cda05b41ba80bd1442100c83b40bd895202f41ba84f9144a)) (q (ReplayFast.packedGroup 6 0x3fe07f904c83af01a4047843f1fcd03de07b828f20fe075c17640438402010c12d8eae892b2a3c9018b1b04462aea008c5a7002110a612384290e461ccc3468231002a0d6c296933d0a1a4e2425a91dd092a19b497444298e461ccc09e813b21a610a2399c2950b991c8e279886a854f0e4415382b68df345bc333800c8db30f7491092250ad9128e2518f3a8d9b24348c341c38386071468a45c982d2456c0b18d388a03313469b85c90a02059c61d45c99a6e172460f46cb81c64142321c64310291a76488890a85ff17847cb86ff05fe0ac22e5cb130b9605a40ae8c4483f7069c0fd81a48cd73e5c6b686fe8cb3033c86c463384ae4ccc385462194a6327a30cc61908ca119c572461999be2b3a303cabb26862b7a302c7eb0779115622e907087af0f5c25984550a3d0c568f58e2906c907ee0df81fa825b0c54096460389ee12e4581460180be00d217cc5af05f1089659e91cd044a2a4a114c2291236089c49745f988ea3b3a20ed25708391706279813d0b820f922f8c3e1092117b62338f628bd715842d04595a35e2d322bdcba906de2d7a2b5cbbb173a2fca2abc2171a3914fe188839f229908a6114935289cb12f44b04307821e0394238830688530c4452842858d0634fa0b9c391050a05cc84386210d6910561a18486854f10a431e42958d1a00542a282a70722371494682fb05ea0a5444a8832854f005410d80a5054e12d4272853f082a195434887e701f2277c89044159e0e19b4338841516ed14fe34688f489cb0a9c25a80150436029468486910fce1eb42b683d924dd0a9e00a821b014a1a543f387ad09ca0a9a1a1c0331b7d0a9e00a8557054e1a341ab834316622ca423a85b308d63ae21a1c21b0a7d0a9e1a18015014a086c2a286950fce03e40978f87054e43e21a1c015014a086c2a28d0926ce0d0a2b4cd4322e509ce10d837b04e615a2287c50f0fe9155e05284f311e615122aac2790b39151611880148a1f09f4405450788d6278227cc391056d133e1ab806a882b3c1c6de867109762572209c79b0c0502962838413014a04c410d8415223a27bc1bb8d4b13e627ac27c837724fe1cdc2f28bef13ed105620980a50262086c20a8671223a27bc28784ce882b104c05284148a0f104c05284f9082602941bb816d1a9513e620a8671099f04c410d8f0706ee154c4f8441586ee2732209c0a508262ca45828671137604c410d86910fce1f943d6878f06f23bec8ff8a91007e177c27c855b1e0e196c0608279001a1cdc93f8b3108122cd42f284cf04e6348c593837b05ba105431e8057104513e6052813104362c1433886910fce1eb44788b2c8827029458286710262086c7838553007e26ec0b68d48814b104c1b78413074e17341d383730149104e28383770826173427c85070262086c592911d20c21cdc58e44138a0e0ddc098821b082614fe1ee856d0f621fb434886950ce2355a209c131043614fc7838553082600fa29fc56b1a1114c646e88448a1f181493f82308a0f13e4098821b0a0e17344f4911d13c61cdc96245078262086c28384f90a1e1ef4098821b13b2273c88e89d3134e1a041c887371f261ad44ea89d70bca1dc48ff450f8262086c3de833d13b1141e27c89cb137226dc3388131043632cc098821b223a0d244e144f98262086c3a49012882705b411841318262292c2094431803e1b32209c01519ae04c600a8595002a104c1b78373014a20a40988cbb12c61ec425b8d4088270054962843102621d64201882909f237ac1cf893d04d6104a27cc4f91051104e1ee8149242a1f0a098c015258a10c4098873b105237ac336895e839322d44be924482630c440938cc322de45341e48131003607240c193970a0e104c27044638ab62082218c0150b9a100c96243c7929a0ddc487439994020ddc5a24381897e118a1a4c3910eb50cb60648c0c86471a7c44c42cf858e0d220f5c683181505061ae8756826304044184015802a04c4191814103d60b3c17d868d103d0b3e64686151b5107ae00a813113b60c8c0f58c8d059e050464691530b8a43e2191c01502620e540a0923b191a0eec6ee81e7002e24f2069c01901a504461ab811085f33c9c9dd42eb8ed61cac30385dd05f20c04326883d07321ad48408665277e3d7a0a0c015028207ac09882d7991a1a141ca8ed122a60c4413a8e6f017e367c11d42b784f233fc41941eb802a05040bfc5770a920e4413a91510dca1eec3088a612291050600a8131026b32343429153056e3a02098c0150d1a02f63418c3c81671f7c0bf8368802b02f40598281028207ac191832d05d6005453188c51792089c2a9911d20ee36f45e28671096a0b5c5ba4015830a0e9c38a801510a2213c53a8a87151604c425d892c826311a434a8c430fda1fbc36487a713ca046c3bf8dd10bda17ac0d887fe802b13cc11380150aa647fc6de8f070f6a12d432c874f0df20c7200ac715044e44745f88c0511fe24042348f85096e262434a8dbd188604c409a87ed0caa15542ab82e10d923d9c00a811b0ec2180a175ca7b17822fac5fc88ed11d60614140871517f611a44c184bb0d2a310c3f387ed0fde0b8417587810d921e9c08d850f0efe17ac5ec840b194644cc6e881b1008a412a196c32303d6050405e83811bf2089c1bb8a07142e154c6de84bb12310c8e0598323065a) (q (ReplayFast.packedGroup 6 0x1a8c8398e4681cf0a440428e5901ce034473083251cba0d4c7298f15079615bc67d849f1b4a01940dd80f7059e3924080810b1a2237a4162852706ba35bc02e80c886bb063c7df86f6819303243ee42cf81920b3c68880590fb90b3e0428e591cc218c415d8e5d00ca10f407380d101124964167879b1ca217f42da835d0832489a07bc0851cb210f4073810701fa392468882bb01123fac07b4353864a39740428e59087a039c1fe8c7b020e03f40828e491a2237a431884270142149c2374325892e0a46042820b9cb233d40d6ce5507de06269368e5281ef014c050842306a6395a050c0a1200a3832042c0e7021e040c08681091c9234446f48c7b0112018c07b8e6108360624042859b1c1a06b41858b9b1c6218fc1488e5524520c9410586dd0b66391c3b882b51cae10fc374429181ee39840878e49021231ec0818d11083606242cd8b9b0c7e0c2c7188583098216c20c4c0f71cc2042463d810d1bd2040c688810f1c92034406786d10ec60c2c72d82911ade111c72e81890912394c72f863f0b0620442e18627077e395c2da84250882103a223cc7b0616396c29b8e5f0c7e11d2185c3ff07f2394c72f812b1ca906b60d881ad061639746d28e5b07f2129472a42918da61b74148886e8837042463d810d1bd205ae0b58e5b058a05946b7849f0313122491440f782120624914841b1cb603dc089c4971cb903de20d8e5b0312043c72482bb021231ec03181031a2200e4044810d1bd2039c22481b10dd21b9c36e87192452111c66780f71ade063c43782e303c103de0868de90362040c6888089021231ec22480e7021e392415d841b1cb6062472980632452111c07b80c900b6127c6d2849d0e723cec089803507a2395c88982811f35111e084810d093e0b1220dc1891ca6042420ac3ff18f509661b08e468313042463d81891caa0964205c3f91cb50c9602f83e11f360a0443782ac81ef022463d80630dce1d0c37486dd007239245808e0d01ee333a12cc10d1bd20964185c1b1035a397424d8da484b3062472a8447021e39242f2810918f6018c0818d11021a37a467c86d504b201ec156c4891add09660848c7b021e39240648b9b1602017c1f080310b4a13042d74189821e392415d810918f6040c6888039011204346f480e701a203241e58f470312125c24f8e5d1b4a0b1422481b1199e1ce458081131e7618020c4c0d107963d1c0878e490576042463d81031a2200e4044810d1bd2396c0b58189094a369415684431cae3c3412c84c71bb242bc8b38d6e855b06b41e580e70192333c39c8b010226128c3004189821231ec0868de91cb605ac0878e490576018c0818d110112039c72e8525089206c48598edb030a06242638b991bb109de63d8e5919ea0ff478a8e528457237c29185d6800715ec5af847f04560e443e180030bc223dc2d780bb239211443ef85551c4508ae3e1800304ee133a001cb5f000611fa0e7c5df04f245cc3aa8cff0456115c3158f230559000e20a8bff0f8609dc00180cf01c609d417a8369202205f45e1847b17da2f6c23481cf032a065c4c2878d21060aa45fe841b0816371c8378d9502b6331a0e7c4150f86000c17a83ba800710545ff87c3000603840bc83670f7a0da43328bed0c7609e423586270d6a1f0c20a817906d209e413b8ef50f7a2fb45bf8c01045a39d476383251b9a073c8b08eed09ee2f6a001c4150f8615a41858bfd0bbe453413c866700050c2e2b486cf0e9a30045ff87c311ee2fb41858bdb09da05f435291610a2a03923a6c41504ee30b22b4c4150f8623dc41380d10ad21a0c46846cf882a1f0c2048755269a2ff45ed840b178510565fa8391071a1f0c47b86cf0bbe09e400186670cc6158c1b587bf0bca175c3a6839302f620d420a83e48f7f153c1c88c0104ee2dfc33a837b16be1aa43fe87ad10762a02367cbff0722300413b8b7f0cea0dec5af8bfd10361ff43d686ce8f2b09ac359474d88fe2d7a367cdef1501197e3dd854884ef1a2c5af8a810fd61d3406191530f8609dc1c589850d9e3a043df8bff04d605c45fe831d06ee197432f8a110fb646e43e38bdb0f2a3c0c5e1474d9502030c5fe874d0f6237bc5fa46cf825e04cc50884f325161b3c24947bf8c5e2d7c3df838b17fe1a2c46d47eb844e2fd23edcdd50b76484460047c38f7e2d7a3decb5f0f7a1efe1ba8af68f7b40440f784f103460a948a247719e1a3fa423a890d1896494c45e476181e242ca3adc37714191d5e370837510dd07ce01c80e903e64dd404f46ad889e28fa344c08d21b5171e5c2829516f5118e061811e85ab07b407240c381861c8c16a4417882e4e4a061d1530622030c92285c70d4111863448460882f1ab49c88b73153d0b5676882d481873b4406191b905ab00dc09ac231026215da061c0c30d3e43e2061c38b1d023b443ab869f0622386409a8183003600c423180c30cc61d6c8c6841705a91d6e1c58e811da21d5c0c183111c32006c018846322a609f418a8e87006e0eec3cb85ab0eb3050c62b4757980636ea356ca7927222bc22bbc9a910b5095600a8a84848313cc1d5420f869e0902106c21b0029015e2ee827905fa15dc31e86ad18aa0d0c02b820f041a095430492788e9f09ac89d40118ab600423a4ccef1c7210041fa8c6c8e8b102c65c42ed9d2649d2100cc9d18c9) (ReplayFast.packedGroup 6 0xb1c0d780d51cb639740268e57011e001c63d806307f23f9c72a85290109001e00381888123001c72980d51cb6254402c8352800f035472d804d1cae05a46b7803907fe31ec0488007023b07f4212811c8123013472b808f01aa396c0248e51035e0b1c1ff8c7b02d235bc7cb8d1101d610944bc86e88093035472d81b71ca610540b48d6f036e394c72e804d1cae00e400280491cc221043d28d110126109408e81171bb101260b48d6f036e394c0248e5d03a200140cd844f0f92391c0e9804d1cae0b0411f87a3012602446ec819f0d8a344440384251ea108fe0268e571c8e16dc0b48d6f000a39243768e0d0406323c6888477035611e20dbc19b06c639740e880050336113c3e48e4701aa396c0268e57011e05a46b7803901e20fe41858e551cc212941608d911b49066e06a8e5b1cb2062c2008c7a8317021c0fe40d59cba125c06a8113810e07f467a40d59cba001494e408782d235bc0c78086815f03ac07889511a2101360cd804d0316044a026c0d51a2202bc6f481691ade063c043804d0335062e0578de90362035468881691ade063c043844b01d6066c01c8005093e36940db835c81ab062c72c80d5047e394a0d5c82d0c463f820c5c0af1bd2066c002844b009a0f4479090b7035642ea057c19b015e396406a8e5307fa31ec0fe816b0112066c0b48d6f0072001463d80e90662062c6ec837f08a60f4424b849f09b239746d282b3022a06ec53f84491cc2204472f437f81aa48a2198c0d52452021c27e819a864b411472440d581aa066e72d816b0335078e31f8e60835b396c0028f2700a60efa0d5d2b322e1066e63d819b080239620cdcc7b02d2106409cce5b07fe394a077c44d0649039e00280ef08e2191407386a081df05a41bf819a81cf13bc23b40879cb2021c72d80e707f6394a073c0871cb63964002840101cd021e72c8087035a05a46b780410072125c24f8e5d1b4a05d408a81390df9021e72c8c7b07fa394c0778cf5010e125c72b8e5d23421b7c7e9817582d235bc01c849f256e369206ac087004a3964225804d066237a2043c005010e05d40734087800a397406a8087035503562298169000a3c8426384dd01aa192472c40d582d235bc01c8005087610146d280d508da149c23281e31bd234440cb911e880b05a424f848e83c702240b48d6f0072001408a81bb14fe1bcc15986fd09b21b7442e8de8835731ec0ba92831e4105d600284971cb6100472c8f0d09be34f46c640af88960cc2056c1691ade04540c7804100721bdc37e8f430dea1d5c09b404d9caa112c00280ad02ea31ec950847908ee39742028d11009a02bc311882c82eb05a46b7807301e205d436b871f035606140c78d11046648a20d5c44b000a11dc01c85210a6e078c0d88e5c82eb05a46b780730896001403d922908f20f3472f8d010c962c02056ce5503a605a46b78dd9022e061c0d580ad087a1c6c3878175083648a221ec1d31caa02b463d80f102d235bc6ec81ab030e112c01c800503c606de2908476815b37642258169000a4a8423b8e5d0a7a06dc688804d034202b220dc4c71e19101629084051bd2150c72d816907e2394c20cd1771e191016044844500d205a46b78039000a06c4075818f2166078c159871d107a3f4c0e386f31b4906de0b48d6f0a4200e40c581b71cb6150c6f49093080906de0b48d6f022e11140db84c71e1a0efe1f88e5282d30efc45a8168877f106c72c84191caa0efc72d8f9907f231ea20dc4191caa0efc1fac3f51cb5106602e909e877f12fc0b443639f3231ea1a9d09f064b0fe472a42f19f32394a162ce6105763922148cf2109550a3e15980e484ef117407241a9a1d24eea0cdc5b31cbd05a60b48e590336396c00283fb0802394c63d805d1e4d066e0b48e590912394c00283fd208e31ea064cf97019105a6002816921764c44914416989160b3a073c08718f500e60738de9052239640b58c7b0072396c63f81691ade4254345819b0b223f8a0cdc0e71bd20a4472c803902d631ec63f8e5b02d235bc84a868b0a7633a4255403981ce37a400282911cb2150c01c8ebb03e900e60738de9052239642a18475030a066c688816b18f600e4074806301120a4472c80e71bd218bc72f81510c96398472482bb04ee027436d86e30d860bc41d38ffd06c606a49de8e5c84ef0a0414782768337066c0738de9058a06741488e59059f11d485c8e5e8337039c6f482c5033635bc1488e590a86396c0b48950858b0a4472c80e71bd200147cb8c7b059e07d42a18e5b18fe05a41628d6e859f3e5c63d80e71bd207046d2815b1fb635ba162c055204d0a4611f8e53000a021c63d8291055b100472d4291800a08fc729808708be0a446d2849f19e90a46002823f1ca6021c63d815b055909de1188e0c847f00141fe86ff18f5028600280871ca6127c05040e781ce05ac63d41fd9f2e34420b5c0050dfd03de24f922881cf01cc0e9816a81930ff463d40a187de3952012ce5524da0092042c4a51b4900961fb8c7a800b021472c80d1000a396c1fd83f51ca6395472f83cb1e82021472c80051cb60fec729840118f6014c1fa8e5507960322002ce5f0522021472c80d101ce04ac2c18e53093e125c13b85c31b4a397408380fd020a395c426823f00ca39246888de901421b6c3b181fd000a160401282b50b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x387c78b8e24809b013411885b306b638ca026c637092a01341748804809b0c142d9835b1d11012649c894d04462492020ce9719aa0984722403b877a33dc1dc40258a364292003c36f146d00160b58c7b004a001c6f4804d1cae023c0b48d6f0072001401d8e530082397422083ff07fa397c72d8e59093e11342a18da508fa04540dd80910c9629fc0798e48808300ec729816b18f6009424b80ac807705a46b7816b18f6018c01280071bd2013472b808f0072001472f812b1cc2110c01d8e5901ea010424b849f1cba36940ba811503761bf47e9919b10ee1a2436e82b3057639447238e4907620c0c1408297085e3442020c03b1cb205ac1568c7a8077397c012800501ce42ea012c20b2006001c6f48025041631ec72a83f91cb6397c2a180ee804b00ec72c80251caa010405081ac808333d401dc0071bd200ec0b485430a82123a01dc0071bd200940e0800503e9009601d802502d235bc6d28115009a395c72a83c5087e01a40038de9011e012437e87790dba161420784c70b6a019472e84cb1bb201ec0c281971a22010404f80ed01461af4724828103fe09b48b18e4680f7001c6f481bf27ce060a032ce55009a395c1e2843f1b4a009403283e700921bf43bc840f0ab216d42c284c70e061d7c36e856f000e37a400281c500f6005c723808500fe021c728809d1bb202be9638182813b0e9c2f2804d1cae133484d867706421ee2043c45d0d62388a042c185010e02146ec4087830a001c6f481691ade024c0cb87f91a22392402080ed013d021601c88cc80f739540268e57078a10fc6d2802500ca0f9c02486fd0ef2103c2ac85b50b0a1c0c3af86f5007605a46b7811500d2023c01c80051cc2489c2fb85730bce17d47ee8e0d008e1af40ff820500f637640d984cd010a01fc0c2831a810b1f843a980071bd20014042837b0f960b4c1c58329089e09fc1c89149170d02161d383851ca101fe0038de9038a0014042407b80d2013472b808f02d235bc08a83c5008e1af40038de9038a00141b08e51037201ec03f808583f21e2429c83f51cb101fe0b48d6f008e1bd436e80071bd200e40c28197026e344410f80a280f70e9c1c24049809a395c72a8da5004a0f1421f803b02d235bc08a8069011e00e400280db07be25bc72e8dd91ca23f7470680470092103c3bd86bf04060962024c00501261e94026804880cb05a46b78115009a395c1e2843f007200143b287690ef23d0c20780db07be25bc72e8dd91ca2024c3d2804986c2489a01dc1691ade31ec01d80251b4a04540268e571caa0f1421f8069000e37a4047803919ea0fe472d8e5f02a239840248e5d0376036c36086fd0e0a07fc3bc876d081e0f9c2da92270bee29fc07980e91c92344414b91628093001c6f4800500f500960268e57004a39640248e53084a3444914800700fe37a2024cda5004a396472a80650092344203dc53b1b1901260038de90092102c07481691ade04540268e57087e001c6f4808f007200142a184751b1a39740dd8a7f0122397a032c0251cb239540038de9046606747cc8c7b07f2396c2a182ce804b013472b8421004a394a024d09918f5001e0328007010e34440248e5300b2427a032c0070225012600380871a22032472c4007810a01247298007009a395c0b48d6f00ca3444212885d0dbe1b747e980af02ea3952032c04900ca3e5c9144065810a01ec0268e57000e11040d8808f093e05d46d28f4300ca027406340af80f6013472b8007088206c40478069015e1ba204ec0f112a102160268e570092394c00381691ade001472d83ff18f602746ec8093010a071c1f88e55089a039432c8e5b0092394c0268e5702d235bc003809d1bb20ffc63d8085016e131c74981d3109102de72d804d1cae001c0248e5308820ffc63d83c3000a081c3cc83f10ef2103472a8425089a42ec23c81ab1a21027608b81870996092c47c855c80f7012403d8da5013a03dc09c8c7a815b0ffc72d409d80f63694192800505720ad415d8e511c8e398404a909680f705a46b786f700f631ec05681fc80f73d0c36b8fd30e3a02dc15981691ade012400381b100720014039807b2452397c226809108fa14840f283a705be410472440918c9618fc162404982d235bc01c80490122369408a86f70dfa1bd47cc832b18f50246024804d1cae001c22081b1011e00e47cc8c7b00c602446ec8093038e397c0758e5b01aa131c749809d0ec21484077c47509e642e2075c063009a395c00384410362023c01c80050a4a03bc147876081ab127c72a8f990122376406a804d1cae0f147cc8c7b1cbe03c40318049000e11040d8808f00721d840eb86e90de214843b387790f3a0f9c20885030bea078c23a40d5838e02760498005056603942288e61058e0b0412c8e50812331ec07881691ade00ec0318049009a395c00384410362023c01c84cb0cfe1574389870d0dc2031c38c82b303c20e9c16f8e492082423c0d48281013a3442024c1691ade06140c782331a21001e0268e5701aa001c21f84431caa0124730408582d235bc0268e570072369408a811c8093396c002830b18f6397c8c58810800f035472d80071cc20c2c63d818b000e398406a8e5b061631ec17880071cc2035472d830b18f639741f88e551f2e344425280ad1b49001e0b48d6f0122344407580491ca2) (ReplayFast.packedGroup 6 0x4e40b58b4b16522c641748467022d04e60b88b4702d62d2c5948b19169a04e451c87ed05d21b249ce41759632258c49b801082e305a45a5816b96320044123896282d300445a28b290aa2119c1ee85db25ea1ecc3d685e50bce1e1c3ea803f0c72177c13c82dd0bae18f42048099085905466758c68802305a45a68b4500222d1c54a8a3918c21ed439a852f155e003c03c8265047a00dc5844011955e05a45a68151152a28e40b8834f00222d2c172816b001d05c60b48b4d14722a549b1852f04622d2c172800f00f238748228c6882d728e403c8a39152a2d1429782690e5e1eb41108b2882d326fc5a28aaf08c60a520a8c11f137d04e61318694826f2d3409c8b4f20261f9c3d68136827322341ca8c8d247604e400a821b046244745a38151054643e20a8cddd0776071430f4139991a1794098821b223a2d1c9cf91530f2a00fa09bcb29169a0f74106856c82572ca462785e50bd22d3c4328b29169a154c2729373246d04761cf83110525045e58c8963155e2ca408e8fef136214fc1cf878b127a498c27a8171007e2cdc1358116823b2abc51c86790c5e2c2431c87d50fae1eb439887af023a2d1c77987a9043600fc09383c907420c2208ecb29155e1cdc01f8cbb15ad045e2f284d480ef0e4434086b50422185428b8076822b0e2c07440f79d7e17ec53e40f18d964daa075c2270ada483c18e40c19b0a1a5c6cb40bd8bde348a05cc509017a1c9439480eb0eea02e43948e84817347f427480b8817b14247f7850909d21c9a04fce051bfe0fcc632409d88ce176c1ee922d0865025e1138a6881231f9c3d6820d23fd01261c8870a801f2534024800e810f0afc90d400f801e252c277894d010e0eac4aa400f92ae25344a3846507ba021c4aa800f129e176c3d987870f4e10cc12083ab121213ac0c88f311291003e00789468093021c4aa80f10092021c4aa86791296045c8d6808709822552043c68d010e1ccc04880f7012e0272048c0870d1a1ccc048894f007e154c04f89530902047204fc0870e6602f404e8087007e154c3369013237a1f9c3f687c10d9212a44a3409d822a255a043c0c1013a255c04f89530a7e021a04fc09f013a164c4ab409f813e254c04e854b12ad027634680ad0139027e04f8957010e14fc060409f815a1a3404f40878d1a0a542e68087128d02f6346803f01ee154c05e811d92ae083469840bd8d1a01f407b4087810e255c04fc09d013d021e4aa8945017a253c095866f129611a4043938e817b25544a280bd129213ac52782bd02fa26c48bf85cc817b04744a5846912aa251409b80bd24fe0af209bc5e50c2a00fc2a98b70823b251407b84ef22fe0af2024c12b129e251c26283dd128a4cec7bb8953123a119c1748f6300921cdc08e412b928e25142ed87ad0faa04ac70a8953125e188c527412b88ce021c31c40f181e2251a08ec03f0aa6251c43285e525e9045e2908117007e251429f8992822f16d408ac03f0aa60e7c08a80370e1634544a285e509ea293c1cf8311007e1e2c1b3894902e2134c4a3411592aa02444a780bd0bca0e7c7c98953129600fc49e826b26b21f043ea811b128d03de4aa8733012e1cec4ab40bd8e660e7c996409792aa2514048894f007e154c39990130fce1f943e08efb012e17a44a98429149d02464aa80f721521fb436487e70f8200fc2a9866f1e0e086c05e8091022a1aec4a3411592a6091c09840f792aa00fc2a9873321521f9c3e0811512ae32342f280f6822b255485487e70f8200fc2a987330bea03de8b685ba813f2554336892f013e2554060c2bd015a251204ec945128e0274060894e813b09e440c85e5013903069b28954801f003c0608952801f2474007894c81eb3c2c18440c181ea03dc4a683dd0cda02f40608429022708c409840f792aa03dc4a283730e2a242207ac94d01ea00dc2d38f7700220454089821b009223cc2f082fd0a9214f458f411581762b9c0248112801f0f742338339007e045410d8049024e09e404c8741001d045623383dd0db23d8c2f282e524fe24ba089c94d01e2255c07a80371286247401f91ff0f561eb43cf87d50af2253c9a4868f12a503de2d3912e81eb255414a80150cda030c10d8cb281e325340788955052a005449e8c8d0186086c13585e50d6600fa078c91d129a00dc4a183dd07221c2c2f280f1129e1834165895301e7313c01f40f1887223bc95540ef92da261a075cfef0b9903a6188823a81cf423c32640db871e0eea024c2290091035624d84e08193105c71940c7a4fe00fa05bcb55018e0a5405b8b4b1662254c25d86950fce1fb43f787ad0f021dcc3d387e904ce13d491d8b6a818f2cc405b8b4b1642254c25d86950fde1e9c65540bda37a00fa05bc0b7097a254a05bc0b7167e2d5405e8b0f052a02945908ef70fca3bec3ba8b6b261a215a05ecb550d2a1f9c3d68b31246e153c2a8846116b902de263833d16d62d547c080b70fce1eb418881c8816f2dac5878733052a2c8431b860f0bbe09e42f28d2d1a4245ca056c0c30529028e0ab812919c1028602a8123033204fa04fc03f1e0a247204ec9551dfe14641bd922b1285025e51985bb06f61d3a048c2bd1289021e174891c810b35ac6bc825d186901fe01580950032025c11b85df0bb101ee802866a80d302f42e6406589da45fa031c3ff0802)) (q (ReplayFast.packedGroup 6 0x2452058c2270cf61a647bb8f8300f20334656812f0fc60c3409280eb027e0ffc1fe9395016103361138abf14da12440c88c4b08ea25a41ec83550b16384412f8f6280db14041d9815c80cf14ec7464001848219f434c8001025e019c036849100be08c413785ac80cf019c036c12f1f0601b4248911f019a03b40ab4067825e47b407f83b3208a04840338501120d019e09091ed01fe0eb433e86991f061e341b483670cce04a418b83550b86019c86f91c6824319f40908698808b01146c741218a9216b207fc67d025e00bc8f68f8301fe04bc076c031003617c2070c36b0eba0da2036c12f0cfa00be7ca8490800347b47c181b700023e0c8f6867d18a203841d68355005e006c03684b081c33e0c33e82ef01c206ac33e8f8301d903fe8318fad077503b662a835481c33d6c00d8354800319f41208f8301be07e400040df80ea0fb46fe8c0e800319f40008f8323da1a6406f80e1006206ec2d640e1a3da3e0c8318fad22a216b206fc067008a1e342e180ed02ae418c7d680df01c20fb41e983bb0b12074486f91c481db00bc0188e8703560eb40364067819a03448468156808b006c00f8c1902ad000612081b10242019c33e869923da070428083af0766172c0d581a90572097c6198c1b037203fc2e18c2f185600040768045084a07d47cd90f507f630c20fac2811f8e10dc21a8443186230e408693da838309040908f83001e0ddc34e41b18cfa3e0c78a80e108b2312c0ab84ae824319f412081b103823c5c1e581f502424dfa0fad26d184635dc2008d74838349b433e8f8305de308c6bb83f91ae506c612081f50362020c80181c083eb07d40fcc6ff1eb603449e041f5979643d403a8d7118460ffc6bb41e59aea35dc1fd8d7082df07640b741e398f231c43188c6683c3418c09492e082bb057435741d78ab6160c79085d283a3300c06d41c98562085415441c786f60e0a0e0cd751ae60fbc6b841bb902243d48a441218242168457e40518562014425341b79dea218416841b39aca35a41fd8d668363339463e83ff07f2398a0d7d0ab002906b6384838909cd03963fd80e50d6a0b3432841a98352310464941a98dd61c020aec1ab0b9206a40ae86fa83571c4464c826104be357a0d4c5c91881067e06b881708a906769898a248337161c39041918d9a12420c7d26d010612420c5c375007106268ff803e82bf2e945ab4041916a3b540c4931119aa0ffc1f98ef11dca127c24e90bb1b9e043c0af8049270a01020c4ced51dde0ff40418cd482ff086c098417587ba17b20b9c227046238f208bc2e9263903066648dc902b60302065c3dd00d7459c2fc4049924a003c1b7837706ea247c482891b00d601244958923015a1ccc34a892722a61f9c13587c126b21c542f28c8d1fa101264908937124e1c54024892480d7003c1bb890509e20dd448d836f123e249403585a311e624844938049802e154c97a85e500923f42035c37512360ddc482836f123e249449580ad09f61cca00bca4116ce287c00b8a4109e645fc1444017822e05fc1c8870b1096032c33c908702ea01ac08f8173062e435c87c8323112607b40f385f3002e0aa208bc17f1482212c08b8a4906221a141ba836f145a05cc52a41179512290418f836f022e29520bfca8b04822a2453b8175025e290480987e706de03e41068a5482eb287c0bf8a49170613cc803848f151212d40ba418789e64d348b0817d079a4c3c8bf930082ff297c5c184f3200e123c9458a89096a153c34a87e70f5a48dc53b417582ea2a2c03586710d261fbc3d38a7114be296c3f48a9b09ea4584533417580d619c434987ef0f4e29c43418a5f26061fa20b8c55b0bd505ae2ee88d482d302dc5b441678d0e338a0a3c0951b3904e6066832c8257030c586406b943e212c5c1806b02560d5c09bc1ef0716454c74080c309f640448b1827b02f20c1c6d1412b970601ac54481ef138a045e14a8a7680d7130c7c1892914922e0c18f81ef09e201ac7c381a11f2e1e3461390150a0101ae18f84bf05e60db47dc83570cfa33f49d7405798aa060a01cc11700222d340b88011022e04dc5a24011929600440958b4b0072401417f403982562d2c0088117027228e403c81471f062d1c584823d00d6059c8a8803905fa178444686a1048e015c3164167875e095c62c8c8502ce0584611902b187d01ae03582570009051e0958b4b022e00440a380bb168a107c4068697147201e42f086a116520f742428c96828f12d451c807902722d1c22f8b450aa20e1c594413982564d245a54039802204ac5a585e1111a051c5a381171472083c584823d0c660bf40c38245001e033403c803902fe0e4429a92910d2e0d0c802870b19da49ac6738c848257045c095803f02d22d1c0ba82cb169e05ac5848675002204ac01f8169168e05d409c880124fe09e42f286a90d4e0dec27a914d06d21e342609306830f18cc007807900f6321a0bac117169a05ac0b8c295168905ae095803f022e3b440084139968a2ca4008812b007e177c36487850f6248dc1ee854f178d04ae08b812b02722d1409581170d1a04da09cc037169904ae5a28117052a2d342a98b2908ce0f7491b83390f662d3c3c38b2923e2130416c8ca3166d045e51c8b4502ea00fc0b58b4b022e2d3c2f48b1905d204ac31a8b090fa63bec98a41179472) (q (ReplayFast.packedGroup 6 0x7dc098806d06b637da027c0e1115201041889183004e038402782af05560154077808590c60f9202ac2fd0b65013e4ac8041062249142bf80e1004e0154423804f059202141c583610b8203ba042c68b069a0d1c0aa8c1506b645442d9404f804e038434582b100b202a43848131009e03a202ac68b02a604b41b0834c808303842d78311004e4824070801b0d1601542f080a107ca1c24098924516a603fc020801f07a63aec676808503063a04036809e81430c4400d868b1a76491202ac027241211d4020c0270622006c34592451a760f9424980410d3e43dc07f404186224914013801b0d160f9424981190d3e021400f80fe804f0384188801b0d16009c2f0924500aa01047c780a10b52159483388b5010633ca020c0410143009c2f08311230629b423a916700aa038404185b30231010602a80270bc203842d48041067a11d40418119091214ca020c01b004e1a2c07085e100aa16a434f80410106050c05082bf097e122467940a1893203da020c01b0622009c922868b01c2178402a82490b521a7c050832f07aa11d40ca8083196a12642d482bf06b6122400a822d0081028620e85a90106028400a835b01e232d2050c499000608b42fd8d4d01ba09541ad40558d16006c1888027248a035402a829f01420daa06ad0f71f1e16642b240558d16006c18880e1004e491467e869f21ee459c246849f00aa0d2c1a680d50abe085c1f682a901c603446d386608083010470540d5871602c409d80ee80ab43dc00e813d0aca04c42cc834d009f0e2c742402781c20c4400d868b004e013c00e801f2516159402a859906960d341c5835a809f013c06a8959006a04ec09180e1024903560138311248a013c2af903b0b410156013868b207612c2027c311004e1a2c81d8d02804f0c44345812121f2009c45a815502a6256407080d5009e04fc02a82b11f9e2714098806d01bd01d623a807481ab0c44922815300361a2c19b8fad01d20d94275915d01aa085c24f92572062203c2cf4027804e04f40a9895901c20c4452885ae804f05540708027036a049674080ef82623a12013d15d0936038400d80270b6503b660480ef1d610386076900701c20c443458121a0ce459a076c0e109820c4400d868b0d3e13cc2758f910d32491483380ed01ff15946a2801d0aad03b63458f3f0afe15c41268fad01d10386260831100361a2c965849122ba3e4434c9245049215fc2b8902b01d1037e5518c5b0cb21d1a066c5b31951032e34f823512b103062ea85cf0bb102167cb8d6d1e4d01d62b58eb880370c442ef868b248a24ec2b18561010a48240608e1922de14fc13c922b27722eac00d803500ea376a00dc01b00be4b5c1f281828183030404280cb07ca100a065c48522fd03060428c5322ee0304749916e818305c49224049802a0bf4822856b08ea390c6668e731b323ae412e83b30092059470440b1806a49f409f40858d1649142b085df1c3245bc13c81230142121c15740758bbe38648b78279045605f40c087090e7e017c201406d92ce076a035cfd5001d01163438abe805f071413b40178fbe0d9a008c4b90a0d000600080110482012403684b900da148433e869900923e0c0178f77157e005c23a846b031e33240228d9701c203040b2857d03c2381a022c06b06ee304c1ee8994805f19f47c18075092203840178c4b121a011203ac0df05dd01b61c0899880230004120867d0d3201247c1806d00ea0bbc06f8f77002e28ec066801108d612e40658a3480db063c4c8867d0d3201247c1806d241228d4008846503b212e40608e0701da418a036c4910cfa3e0c0708f171eee482423a400184820004042818f01624824058819101623e0c33d869900da15f4070c0ed06a901b67c1867b00da19a41aa406da3da0044058800f0cf61a647bb8f8307d6162c03684a500f212e43578cd103c2477c6318527199102c67c1867b0d323ddc17787e307d6162c2be80cd0022003c03c84b90d5e02c48ef89c708d63322066c57d272a4e1a058d1ed001e1abc57e83b3027e318c9ca81d90021021600082411f0602c40668085208a49b437f80831eb6401480180cf003a06cc12881e504b636046bd83fb1afd021633d86991f062afc7bb80850ae212bc07080ff078e01e49c3805d00aa4e54984847504722efc5da8cdb0972332207fcafd07c5038633d86990962162c8f6819100da0f1a042c0cd0cf63e0c8f68abf1eee3d5427784eb010a4254815820907760b741bb83c70732283c505860313f102168f68f5509d613bc7c1878d092217c40c8890d1896016483190e70d6e33c41618085141e280427b89f8819b19ec34c8f8323da2afc7bb812f0922401c8bb818f07c2312c34f835500be01640eb858b0afa0f1c03681e10f1a1adc07082c304d627b45078a0b14121d144fc40b19f06000433d86991eee090405880cd044e063c07f812f05de1f8c07c85830afa1cbc57e8269027e0b749ca847503c503fe55f8491241217c41ec8c4b08ea017c2b6835518e21ed42c1873518f218c413440cd8162089c7c1867b157e3ddc0c780cd025e12448bb92090be20164625847500be30441aa8c7318e23c844b48c6f026612e421189ea819b089c55f80f90e0e29b406683dd13e625ac0b78bb8819b063c06687e308b631aa066c191184102c67bb80b100f2) (ReplayFast.packedGroup 6 0x118a011c047006a0a0434684f3023e00c400f85611a4a4a2c1ac804f085224ec34383e9157e11d425a802306ea012468f885f26ba003a011c4f3004612240138b14809f0a041ba8039001e09c43f3914316b61eb42ed40318502047c01a8021006204f409d87dd028e143c39e8313074a348428882db236100c6279803107ca061c1f08059034e074c024cf810fde1e9c1408375007245e490f403d8eee062201ac3750092062c01e86950fde1e9c3f686c9006a1a8c1bc82810d1a0dc4296887f10f616d48a184f310d605a408d89e50efe17446e882bb268207540ee828d0dde44742094049806a011e14092c4807b12dc0c5403583163be4346829506ea00d40b48c8d0bca1f9c3f687ad0f821b249918635007a4e7c023911d1479011e14a8c8d0bca0dd4346803502d21fb4364828d0c6900f601f936f031100d614a818b06ea32342f28213007e154c25b86951b7a1f9c3e0936c806312d4247401b86e6209200bc00b006a004e00584f30026005c90483e5034a006c343803110be2bec25983cb010900c600984f3002e06840f3801b0d0e069405383e524120904012800b010a312c0d684ff02ae12cc8058d8d016a45242d9401b8482002c1ab84f3002e004c0d2808509fe17041f280552412090412384751905005e123803124de04ec12080130b8213cc012800b007a1a9440180170fa2006c80f838f23f6407470c4017a4de13cc2e08027027600b41e583550cca1a1c68380170b5212b42278532807b008400d83cb06aa19941b381cd11ad00c612384bf08ea002c12084f300261704013848906ae0332013cffb1e4e03f40d1401389e60eac0098093004e04f409d8817004a002c9708023812604f409d88170d0e1e340be81790fba2afc1f484bf09120f5a009c0270106004c01188b5048e11d2011c247002616c40188ca88027091c013813d00161e34244803d0b523ca484f84ad0a66004c087844f00463c7201ec027091200c449b8247032a0664005802509321e342d48d19007a0ed42e68c5e807b0dec0e4821b077a17344c0403180160d5a013d2090e2a0f9401e83cb003e00c4904800b0f1a009401386870966072c0be851f01c6497c0cf4027809e482401e847509e60f9400f8055079600cc013900700161e340c285a9008e07b40f3819700920bd402d8c1504a20be452d404788ea279c1d382010b2e25a402d8e43199a3a546e5804704c2094a02ad0991e4e03f40d3404f868600f61f283e10016009c01e84f3200e02a496a804985520d846e2403d87ca13cc803920900160f84486805525aa4064024402787ca13cc8039209001600941ac89370b9a009c0be817907c2021496a81fb034e0aa415892671b5e3f8c1b085e10a3e15ac314807b19162632013c4f30f1a482480383e507b20d642e68027034e06fc9338fe3003e1e5c1e580310066024c0be851f1d22059c001815f25561eac4738efb0f6e18847508dc2804f065c7cb8c2700d5006600c8026804b00942ef803d21f213e201ec0250bbe43e401282790e6e013c2ef833d001601a41ac80750a9611d404f80a11ede1df49dc803d1756060c6258cb0814300941af82b6813f002c01280690e6e01d404f82790bbe1a0c8b786f906d23c840a084b2813f09e4749916f06d20c641d1815680eb34ac0f540698d0600942018f3b00d213ac44187cf181101a6012800b04f2177c3418d05056e34b43e68b9905221be2027c4c11e5a00040058350804b002c01284c100024cea012c025001601a2012c04f25f6013c12384f3030a0cf4341800b004a0d6403a932b0ad613240768eb1013e49bc1f28e9f02ee3f6c7fd83c31bbe349c4388c9b162a07cc24b8eb6813f01ec84a8ffb091236cc64d81631d6901ee279885f213201ba03ac04f048e0cf423a804f048e0094279833d001615ac34184c906b237d40768eb1171a077c2ca4025809e091c19e800b08ea15ac012929100b70154029c3571d7100960058683009e014c0f681e7004a187c051811101c60a12029c04f048e13cc19e802d01ae47e47f688cf11fa43ec4818e8d22ce2eec47488c307ba332a027c00b06ae3a14020c683053900d6742802b814a256a014c02b005202c2013c02b0195006e01a87dd158d002e345801b0622002c01383431a89009e005821b01c20c443459245004e010402f805b25ae12441f28115096a153c7428dbd12b5010634590bd0015009e188918300163404345801b00160c44922857f004e13cc3f184ef0d3e02fc06a824f200a3cec11a8019009e01048e48cf2809f04642828474808313bc27980e106b61244275800b200a0c44345804109660d04176404189362cbc58a86ad228d009e345800b1e764b5411a400b81c20c4400d8027241201040278053013e0f9424987090d3e4914098807b001601d203dc68b026201ec08a868b0b3202fc19b91c9191a15ac050409f80a6013c020802724120384188801b0d1649b404f8015248a166405f91c9191a15ac0508475066e3ae2050c58f096219cc6cc8ccd1b963bbc0ad898a813f010402780530ade038401392090aea00541f080590a9211d42b580491ce6390c74a80431a69014e027804101c20c440139209013e1a7c2f091830926123c23a83e100a60d6c6c38eb9194225a40ad8db7093e32d204fc04f004e482407086a109e6)))) (q (q (ReplayFast.packedGroup 6 0x350a004c61d0c3601ac1ab923b038a1eec17583b300ae02ac06984171a86343c721810503da026c038814323d60022035c0010cf2070c01b8391251a0a7431986b5018a22146a18697006a04140f682310eb1015e2a28013053601dc2a2806b07220adc04f86651ebe18940988cdd00ea015a04fc52b195d023e837834324d6340408c406b8a8a023c05d82fd2392178403583910fee4a4403a814a80230a5471b801080ef0a6c03b812b013d01de03b8243072e0e44108928d0272144a03bc077013f1a043468c3c80ef120416b8076802302dc4e0800f002200e2047c48326fa0e447c9408da04a153202ac05503961cb2045c3570c09005607d843b037a445400a408981ce193a011c6910cde404c0058023067a2d940a280238016404c04580890116002c34a901309762504011898281171a54348866f096e12f4131897681132fac0118ae880f31a0c65f91b707220a6c08f852b0a3a060c8c480ae802b00543774063876e0ee4601810b20ad01863c1800280b71a8c02d802500c208c403c822500c501e67c985a726c601e419992dc80f33ddc2d3860d27424922031c02500c60184402406380c61a8c02d8061004a3d343218e991d1601e433c808b01124ab432380e5020e0542044c6430cf20224323869701ca041c3a44089811205ca045c06300c21a8c02d808d01160c441a8408b9e5a4ab424b88d880f3018c16e8b3b11e21ed439a8a3704d201e4007406380c20094045808f162e2a4c118822501b228dc3da82e30e6a38ac13485b900c63882047c061004a4932046c6790335022e351805b0b4e4ab433c86990d46016c9248f930c1a4e6a044ce43208a0fdc63b40618cf2018414e40519f2e0142042cee11671020e5c9807b86de2cea02dc059004a01ec02d893480f7003c02dc03d00b2016c03d833d007211ac25c8b1706e6487c8a589bd0f4213cc8bf84e3164d016e02d8083010a016433c829c810b00f41a8805b069e020e1b78a4c80b7016419e805b00fb3e44260800106a1016e03d805906de089c01b802523e22e3c182823100b612e42dc407b89822cfc0008b9680eb1b94948406b8c260bdc327406980ae3a0201ac391006a1cdc0e7405ba64e4c6455b405980b629ac02c8be50d2a1f9c3d68bd91686089c8ff8bdf015a3b7202cc87d00b22f8c535897300f200045a18061098a2f3c2358e03000213142798c7508ea326a030c0010d2e47c202ccb4300b20dd41238adc80b712d44b984bd09722f945e7800124360d440058abc80b3053c4ff401f9a2e08bc1458e1c800b016437f81051bee041c74480d1019e3e5c6948f5b200a020c00e801f1c66361c1f680610ade1b7c0218fd3000a1bdc1288db7067e166202cc6ff021249b46584055889e25c2027c38f02f2036c0d081a323a60da2024c4f1183a47ec19383db0a8e142c2398c90808f003c1ba8377127e004c48b403587220a9c13c883322e6029c1b481cb1a85006e13c8616802b00d402380150026006a023c36f002900d600a837106de215200ac035002a1a4401a8047009e022c047808d0cae19c4336866f0856012443c8887114a323491d939f0bca13d402a803e809300d4337842b0cda19c432b8047009e022c047808d0092229c4578211072213d488484d70bca18543c888ac809300d4337842b0cda013c0618059009223b202cc07d001601da02ac79109ad01264288901044e0122023c015009e00d4023901300b222944288055044e01240568900808f00d40278295002a22ac338804680b3367c0274055806a0054809804f1b3e23b2023c6910069005602787e70f82015402c80150f82011c89e8035052a46e40568716808f223c1bb882f09da011a00ac7e70f1e1f0401a805b00d2005414a40698116023446388e311763c0c32d91f6802b005410d87c10f5a44f40c483751d0221b462a9069048e056202dc5dd21f2030c01a829500d1005600a803480b300d447280ad11f5015602780550fce016402d8035052a1e04047808911c601a42d188d3226622ea034c82f06ee223a02dc035052a1f04047808d22d64b3489a842b0bca329c4764059806a0a544348375006a0a5444740558fce1f040278055227a016c1ba805880b71f9c3e0804f00aa44f402d8013009e1f9c02a87c1227a030c38b405b806a02b4436405580aa1f9a02cc0c3007d01563e080c311c6015489a8c9511d9013e43f804f10b1015601a808f011a34bc809404f801621fc42c88b3004e00d2024d1ff227244f201ac049006a013c415837710fd013e024836f00350126120889f006a09041b788b6808f064c3504035807a227c1bb8837002600d201ec4c1000100d61ba88728063029439984f322fe00c40118295014a00d455c8aa90ce20f74348804b0fda2b84364842915ca186431c82e9033900d60188295102619c40a484f50e660a5401a86910fce1fb43f787ad0f021dcc3d3826723b900d61ee804b0e4a2d6a018c023052a029439984f3004e2ad45528ac90ce212dc34887ef0f4e21ac49986192295009e05284f322fe1cca011c023006a0de49428715006200d40138375154d00c60c580350852009c1ba86950d2212ec52340278fda1b240c58023006a0a041ba8b3516d61744173811f015a2c92011c02700460de405690130fce1eb41ba82810079009e01182950502) (ReplayFast.packedGroup 6 0x144504083800a2e7a040c00515a101f60028b3280f700144fa4079800a2812035c005143101a60028b2280cf0014588405b800a29ca02cc00515fd015e0028ac28097001443a4043800a2db201fc005156100f60028a1a806f001454f4033800a28ba011c005139100860028a42803b001452b4015800a00fc50a8005007e004c94a400f800a2db400e8168800b0054007800509e621ac02b868d00660132002c0150d1a00140618017000a0c4400a80c30d1a008c01b86630ac60c545718021000a008c00a80c30d1a01342ee85af07360222010c0370cc60014188801501861794149837b004100de94580048043008477f9356801f008400780150042030c4ad40238042008c007403185f602cc4044023862200542ad9180802b008c00a811280470084011401580260054002811f002647ec04740238016003a00ac03700422e9c018803d002a008403581170b190056336803d0b9a008c3f28efb0fda1b2418f802100622e844588ba3263a4bf440d907905c2005201ec03d09e223cc01085451ef500f6123811e806f015c0108037007a091c7bd403d80ae1a34012804c806f008403340338a7e0012018c0310042304a018c021147625d40098544805f177c15580f5055d00ae74084eb20d206fc0344021804200ac00580a48057004c010c545258a001401190d30fce1eb4010852d2516153c2b185610ace00ac3f94021a58a0cf4268800723ba008480992c50d1a1f9c3d6802f07b24aac5ad8429009900be45a92c500622abc08f80230622375c27b87e706f637843d683670cb61a2c0bd85670e7e00ae1ec813d07c9009e97689c880370e441b4401196ae1d6c009888a800b001400d802700224ce2013c00f0056009c80987e70f5a1f943a887ed0d921e0433680050036029401884f107ba012c91b856d0a9e19742e6836f10d602dc5e384670bbe4e3c21988130752010c194402b801e0cf40184027801e0014052801323b9006e0078031014a001434683590022006c25f8cfd14da3144343850d0bfd006e25e89308023009c007c005001e2dbc01580131ef5003e56c8371001e0014015871500262b7c577860700f9003e002802b0b9a168c7bd40058a8a004c098821b00ae0a5400780051ed237e47c087e70fde1d2c3d383990022001c1bb89d113da3b0c3f4812f09ea1c2427592d7121a0232008cf810fde1e9c3f28efb0cda13dc8bc8d9b0d56074c6c48010801f003c27881ef000a1a3400d90130fce1d2c4798033025e00dc759802f0b8d00de09785a3052a00bc5bc403389e207bc0d79110805f0834761401b801e0a5402b862317f62f0402b829516fa19c4233938f05ba40847f8400f800a0a5402b8df902da00141bb82951412404c3f686c909de27b434788f31415001614a8005001e006c311854480370a5400783c10b79003e02b8b5920261f9477d8039096e003c17e85e105324b64003400f80ae2d6480987e51df616f401c84b700ae2d64391811f05fa178414c928f000d001614a8a3b0d1a16cc3468357001e00140404007800e00f400d4007800e2c5c01b80132479001e1b78b3906de001c59f803706e2091c549400786de28dc0038b071112006c02d8059006e00bc9af87d50fa61eb477d803300f648642ef8279245601e413982ae80f700dc009811e80670dbc0178037164e4d1c2d180f2805f006c1b7805b00b217bc59d85e9007e156c003928b160d001e1b78007243100762f4803e800f00741b78b3f000e006c02d805906fa0dbc6c5802f0bca17a4063807a805f1f64765401d81364d1a00dc037003600741239335006e0074123801b268a00bc019866f0d221f9c3d685db113900ce00d8083006600bc00e8429006d0076042802f003600742e680230fce1eb401f8b3919762c9a042c02f003600742e680230fce1eb41b78b91172a32ec5c440338036021200ec01b009a24dc01b401b803a00bc00d8033015a299200ec02f0036015c02c866d003a00cc01f8227237e0f745d84033852a0244011401d805e02b400dc02f00ae016401b801b09e207bc00e85a317a63acc4798bd4803b1514017401b9a662f34017805700b219b40198bd50d221fb4364801b17a64bfc5d7401b805e015c02c88c9006e177c13c859d00362f4400e8adb017900ce38a8036803b158c019801d005e015c02c8037015a09f42878bd106f60a1c5ea85dd018100be5a08bd7012e3b5c5d98bd707ba4dec04f8be108ce05d436c91c305ba026431e8bdd0bd200bc02c409fa6f6026e1238036811f04dc08f40618bca17bc030407d88d612dc6d54037806e0ddc59c803706ee0dcc58b807d007a2d0203ec08f014900de01b809b00fa27f201bc9bd13ba00dc4fe808f811e026e4de89f913ba015c056805913f619b42a99077132d023e01187e70f5a0ddc1b98b39162e02b40bf818880570c7c0154079814e02a49158311073a45bc304817b0e7901de18b860a80d74d4405b406780ae256a017c0092521007e08f857680130e449468009017207bc0f88683210e1ad4295802e80130024012807880130d2400440199a2e007c1418d1a801301ac00480670722015c1db80750d0645fc00c888480eb08c4064406780d616ba004c06b0b5e01ac0048c8d06ad002630d82eb00d60d5c91d806700d60d5c91d81c50766023c069800903e2)) (q (ReplayFast.packedGroup 5 0xc401a80110026007c02c804b001a00cc040803f054200dc1ab801b0462026c18780eb1fe2342c07c82dd084e48c200fc03509e2001c0f78013009621ac00881e9096a007c193403580261c5403885b308ea026c1188e428063015c1b78036805f079c16a402380260242010c35700e9006e0f784f106ae00561de86a102020a9401d400f8022089c001809a801b030c047400783ce013a001c00700fa18bc0088003001e0052001c003000f01440b440038bbe09e4042862f00260224061803500ce010c03080210006156c00d800d04361024851800705ba3222001c62f0006071c0e7401b8bbe09e431780850026022401a804300c2030c03386750036156c006840900461ff435386a909ea0dec1b486871d261b1a011c7ad0046010c39b800311e20042011c013000f1e3c3c0801b000e008c0b6803922ca0634899807c8037177c8b8801a803f151c2398c46802b119c02192f524421f4c77d83dd0672005436c821b0a9e007c042802f00d2177c13c83c90c120e4c01884311a3900be1bd8ecb2456019a00fc46725ea195419a401b803e049c2ef895900ca0f24317827900361824018802e8037006c04c80110ab60274001401f807a019400f403d843618bc0088737000623c43d687d5007a01fc8a7803500ca179400d811b0c6a020c174805a807b09e4333862500ca022200fc01f0436004400d914f0bca1b6200fc21b0022199c2ad914d00060dec7fb803c803701e403e400980120cf438a4009804a4b14012801b029a0e448db804100124a4432086470d421ad435c84db0cca072c6dc88388037007c868801b0bc21934308865318ba1f1200fc055067a006c33c816b003d015603d805501161a7c00485be81170d4434d807480ab0cf400d816b0a5a006c329821902d60e448db908706024a3402a407b8d0a0e7c08e92628037006c19e8eba80370cf432c833d0036022c049807b0bc223cc04a8d550c9e040c2f290e1117209ac10d91f1002a1acc00840958c860142049c72b0ed6043c41e408b872200249488a610f2501ee19e852c80370cf404980950fe2006c868852c80a301440158715011101462f09145011200ae1238051078200aa028c2fd0bc201ec32886530b5e160c479805106ae25ec2428b1480f70bf403d810d043901ee17e808b11e500f60218377007901e61bb807a805723cc8a98e81071609d48a8802b1e9606fc32f402786ee01e2002c005004d0046002801080c300140304075800a01d200fc005003d011e002804680db00140364003800a000a04dc005082d025e002856a80e300140384091800a2e2a046c00524b902260028e84810b) (q (ReplayFast.packedGroup 4 0x44843b78475012e0f8420383cf00e60d5c01140098002005c003c231000b0004016800700260e0400080070026000c0028029003e11ac01340078002001400585b30041001600a800100160d64003802f03ee01b46f2800100120044007800506e6007200ac00100560052014c029000200bc23a8051002900be0008007070100b60128014805300040148015000201442d940298002002c02940239b0a01bc64d84a102ca04a41a2401f86ee01aa00cc475012e36cc75a816302c2326c7fd8df4801b002c1ab80018982000400583511f21002e005800d09e60064260800125890036005801f001a0064689805d09820004345802308b604ec29683110e7d008e0168028803f0064260868b010d006e23a80971d3d00660058015800e04d2006c00b200e04d480380078046006c009846306ae006c38a8013000e16ac03a400789e61a84009801b023e156c003800d251a0edc1dc918d03da018c298400d800e1a1c009801b023e156c231838d002a07b41d8800d21f600bc46e83eb06750036009801b023e156c00681951f4601dc1288f79108a171400c40158036004c08f801503460d7c49d401b8036007c06183571849007e278801b10d6004c026401b802600440f484b5003e023400d401fa28a01242f1401b801a0dc4034400d8026) (ReplayFast.packedGroup 2 0x100160d5c002800d00be000c0008007001200ac017800b08ea025c1f08eb9008a16a2006c0030002001c004802b008e00bc0098005092243ac00c4003800200bc0038025001200ac00180130022003c006801b07ba01e2007c4b5000200bc00380090056011c002821b0022002c1ec805f0912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33148 : (runProg 6 (evenMask 217) (s33148,get4 s33148 0) p33148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h100 h102 h106 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5036 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1836 36),Z5868,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2850,Z7469,Z2850,Z2850⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4269 u90 90) u102 102),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R Z5185 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6812,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3055 121),Z7668,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4719,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,Z5312,Z1228,Z1228⟩,⟨(R Z2426 u43 43),Z6925,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3427⟩,⟨⟨(R u93 Z644 93),(R (R Z4892 u76 76) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1571,Z5502,Z1571,Z1571⟩,⟨Z2644,Z7124,Z2644,Z2644⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R (R Z5062 u84 84) u102 102),Z873,Z873⟩,⟨Z1925,Z6734,Z1925,Z1925⟩,⟨Z2869,Z7515,Z2869,Z2869⟩⟩,⟨⟨Z270,(R Z4308 u90 90),Z270,Z270⟩,⟨Z1114,(R Z5207 u90 90),Z1114,Z1114⟩,⟨(R u107 Z2225 107),(R (R Z6846 u28 28) u52 52),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7744 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R Z5349 u90 90),Z1353,Z1353⟩,⟨Z2454,(R Z6993 u28 28),Z2454,Z2454⟩,Z3489⟩,⟨⟨(R Z701 u94 94),(R Z4919 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1594 93),(R Z5639 u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2663,Z7198,Z2663,Z2663⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4146 u84 84) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R (R Z5085 u84 84) u90 90),Z935,Z935⟩,⟨(R u7 Z1992 7),Z6753,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2911,Z7557,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z314 7),(R Z4542 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z5244,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6866,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨Z3323,Z7769,Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4783 u76 76),Z493,Z493⟩,⟨Z1384,(R Z5395 u90 90),Z1384,Z1384⟩,⟨Z2495,Z7045,Z2495,Z2495⟩,Z3530⟩,⟨⟨(R u71 Z736 71),(R (R Z4946 u90 90) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R Z5742 u102 102) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2746,Z7273,Z2746,Z2746⟩,Z3803⟩⟩,⟨⟨⟨Z88,Z4223,Z88,Z88⟩,⟨Z982,(R (R Z5146 u84 84) u102 102),Z982,Z982⟩,⟨(R u36 Z2035 36),Z6788,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7596 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4675 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1189,Z5293,Z1189,Z1189⟩,⟨(R (R Z2342 u105 105) u125 125),Z6889,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3376,Z7826,Z3376,Z3376⟩⟩,⟨⟨Z553,(R (R Z4832 u76 76) u114 114),Z553,Z553⟩,⟨(R u93 Z1487 93),(R Z5411 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2550 121),Z7084,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩,⟨⟨Z779,(R Z4985 u114 114),Z779,Z779⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5835,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u126 Z2813 126),Z7370,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3899,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5043 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5872,Z1871,Z1871⟩,⟨Z2854,(R Z7481 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5190 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u106 Z2177 106),Z6822,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3059 121),(R (R Z7695 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4735 u76 76) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1233 u84 84),(R Z5320 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2430,Z6939,Z2430,Z2430⟩,Z3434⟩,⟨⟨Z654,(R Z4900 u76 76),Z654,Z654⟩,⟨(R Z1579 u29 29),(R Z5600 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2648,Z7141,Z2648,Z2648⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R Z5068 u84 84),Z882,Z882⟩,⟨(R (R Z1945 u46 46) u54 54),Z6739,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2875,Z7519,Z2875,Z2875⟩⟩,⟨⟨Z290,Z4342,Z290,Z290⟩,⟨(R Z1123 u94 94),Z5215,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2235 107),Z6851,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7750 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4765 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z5366 u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6999 u28 28) u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3503⟩,⟨⟨Z705,Z4924,Z705,Z705⟩,⟨(R u30 Z1608 30),Z5645,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7223,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4176 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5099 u84 84),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2920,(R Z7578 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z318 71),(R Z4628 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5261 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2306,Z6874,Z2306,Z2306⟩,⟨Z3335,Z7798,Z3335,Z3335⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4791 u76 76) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1390,(R Z5399 u90 90),Z1390,Z1390⟩,⟨(R Z2504 u128 128),(R Z7051 u52 52),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),(R Z4950 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),(R Z5749 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2755,Z7283,Z2755,Z2755⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4231 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5170 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2044,(R Z6796 u28 28),Z2044,Z2044⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7613,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4688 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1200,Z5297,Z1200,Z1200⟩,⟨(R u126 Z2377 126),Z6893,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z7843,Z3384,Z3384⟩⟩,⟨⟨Z561,(R (R Z4852 u76 76) u102 102),Z561,Z561⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5415 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7091,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3647⟩,⟨⟨Z788,Z4990,Z788,Z788⟩,⟨(R u107 Z1805 107),(R Z5840 u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2827,(R Z7413 u28 28),Z2827,Z2827⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3978 u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5049,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6717,Z1897,Z1897⟩,⟨Z2859,Z7496,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1090 30),(R (R Z5197 u90 90) u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6834,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7714,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R Z4746 u76 76),Z386,Z386⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5325 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2435,(R Z6961 u28 28),Z2435,Z2435⟩,Z3445⟩,⟨⟨(R u30 Z666 30),(R (R Z4905 u84 84) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u93 Z1583 93),(R Z5626 u114 114),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2655,Z7155,Z2655,Z2655⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5072 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6743,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,(R Z7527 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z297 u102 102),(R Z4445 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1128 u94 94),Z5220,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6858,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨Z3257,(R Z7754 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z443,(R Z4771 u76 76),Z443,Z443⟩,⟨Z1370,(R (R Z5370 u90 90) u102 102),Z1370,Z1370⟩,⟨(R (R Z2480 u46 46) u64 64),Z7018,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3510⟩,⟨⟨(R u7 Z714 7),Z4933,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5728 u102 102),Z1640,Z1640⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7250 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4187 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z5121 u84 84) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),Z6764,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2928 u128 128),(R Z7588 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4650 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5266 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6878,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R Z7810 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z531,(R (R Z4795 u76 76) u90 90),Z531,Z531⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5403 u90 90) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z7068,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨(R u71 Z751 71),(R Z4960 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5823 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,Z7293,Z2764,Z2764⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5175 u84 84),Z1046,Z1046⟩,⟨Z2064,Z6801,Z2064,Z2064⟩,⟨(R u57 Z3022 57),Z7623,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4699,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,(R Z5301 u114 114),Z1206,Z1206⟩,⟨(R u126 Z2390 126),Z6897,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,(R Z7851 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4881 u76 76),Z599,Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5439,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2629,Z7099,Z2629,Z2629⟩,Z3654⟩,⟨⟨Z804,(R Z5008 u102 102),Z804,Z804⟩,⟨(R u36 Z1820 36),Z5849,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2833,(R Z7445 u28 28),Z2833,Z2833⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u102 102),Z6726,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2864,(R Z7502 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z247,(R Z4300 u90 90),Z247,Z247⟩,⟨Z1106,(R Z5203 u90 90),Z1106,Z1106⟩,⟨(R u107 Z2221 107),(R Z6841 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7736 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4750 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5345 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2440 107),(R Z6980 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3469⟩,⟨⟨Z683,(R Z4914 u84 84),Z683,Z683⟩,⟨Z1589,Z5630,Z1589,Z1589⟩,⟨Z2659,(R Z7165 u52 52),Z2659,Z2659⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5081 u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1984 7),Z6747,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7547,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4526 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5240,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2260 36),Z6862,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7761 u28 28) u52 52),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4778 u76 76) u114 114),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1376,(R (R Z5391 u90 90) u114 114),Z1376,Z1376⟩,⟨Z2487,Z7040,Z2487,Z2487⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R Z4939 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5735 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7261,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z5126 u84 84),Z969,Z969⟩,⟨(R u71 Z2021 71),Z6780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R Z7592 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4659,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z5289,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2323,Z6885,Z2323,Z2323⟩,⟨Z3357,(R Z7821 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z547,(R Z4800 u76 76),Z547,Z547⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5407 u90 90) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2518 57),Z7075,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨Z771,Z4965,Z771,Z771⟩,⟨Z1712,(R Z5827 u114 114),Z1712,Z1712⟩,⟨(R Z2770 u125 125),(R Z7322 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4255 u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u93 Z1058 93),(R (R Z5181 u84 84) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6805,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z3045 121),(R Z7633 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4707,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,Z5306,Z1217,Z1217⟩,⟨Z2409,Z6910,Z2409,Z2409⟩,Z3417⟩,⟨⟨(R u93 Z628 93),(R Z4885 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5495 u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2635 u52 52),Z7104,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3663⟩,⟨⟨Z808,(R Z5030 u114 114),Z808,Z808⟩,⟨(R u36 Z1827 36),(R Z5859 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2840,Z7454,Z2840,Z2840⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5038,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5869,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2851,Z7470,Z2851,Z2851⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4270 u90 90) u102 102),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1077,(R Z5186 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2102 57),Z6813,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7671 u52 52),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4724,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5314 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2427 u43 43),Z6932,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3428⟩,⟨⟨Z647,(R (R Z4893 u76 76) u114 114),Z647,Z647⟩,⟨(R Z1574 u29 29),Z5505,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2645,(R Z7130 u28 28),Z2645,Z2645⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4058 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R Z5065 u84 84),Z875,Z875⟩,⟨Z1928,Z6735,Z1928,Z1928⟩,⟨Z2872,Z7516,Z2872,Z2872⟩⟩,⟨⟨Z272,(R Z4309 u90 90),Z272,Z272⟩,⟨Z1115,Z5209,Z1115,Z1115⟩,⟨(R u107 Z2232 107),(R Z6847 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,(R (R Z7746 u28 28) u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4761 u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5350 u90 90),Z1355,Z1355⟩,⟨Z2459,(R Z6994 u28 28),Z2459,Z2459⟩,Z3498⟩,⟨⟨(R Z702 u94 94),(R Z4920 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1595 93),(R Z5640 u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2664,(R Z7200 u52 52),Z2664,Z2664⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4147 u84 84) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R (R Z5086 u84 84) u90 90),Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z6754 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,(R Z7559 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z315 7),(R Z4548 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5245,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2274 107),(R Z6867 u52 52),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3326,Z7771,Z3326,Z3326⟩⟩,⟨⟨Z496,(R (R Z4784 u76 76) u90 90),Z496,Z496⟩,⟨Z1386,(R Z5396 u90 90),Z1386,Z1386⟩,⟨Z2498,Z7046,Z2498,Z2498⟩,Z3545⟩,⟨⟨(R u71 Z739 71),(R Z4947 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z5745 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2748,Z7274,Z2748,Z2748⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4226,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5147 u84 84) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u36 Z2036 36),Z6789,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2955 121),Z7605,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4679 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,Z5294,Z1193,Z1193⟩,⟨(R (R Z2344 u105 105) u125 125),Z6890,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3378,(R Z7828 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z555,(R Z4834 u76 76),Z555,Z555⟩,⟨(R u93 Z1490 93),(R Z5412 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2551 121),(R Z7085 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩,⟨⟨Z780,Z4986,Z780,Z780⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R (R Z2821 u102 102) u114 114),Z7378,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3915,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5044 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨Z2855,(R Z7488 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5191 u84 84),Z1082,Z1082⟩,⟨(R u106 Z2180 106),(R Z6829 u28 28),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7698,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4736 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1234 u84 84),(R (R Z5321 u90 90) u114 114),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2432 107),(R Z6949 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3437⟩,⟨⟨Z657,(R Z4901 u76 76),Z657,Z657⟩,⟨(R u93 Z1580 93),(R Z5603 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2649,Z7145,Z2649,Z2649⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4071,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,(R Z5069 u84 84),Z884,Z884⟩,⟨(R Z1946 u46 46),Z6740,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2876,(R Z7520 u52 52),Z2876,Z2876⟩⟩,⟨⟨Z294,(R Z4347 u114 114),Z294,Z294⟩,⟨(R Z1124 u94 94),(R Z5216 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6852,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7751 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4766 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5367 u90 90) u102 102) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7009,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R u7 Z707 7),(R Z4926 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5648,Z1614,Z1614⟩,⟨(R (R Z2714 u84 84) u114 114),Z7241,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4180 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z956,(R (R Z5116 u84 84) u102 102),Z956,Z956⟩,⟨(R u71 Z2007 71),Z6759,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2923,Z7582,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z319 71),Z4631,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5262 u102 102) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,Z6875,Z2310,Z2310⟩,⟨Z3337,(R Z7801 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4792 u76 76) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1391,(R Z5400 u90 90),Z1391,Z1391⟩,⟨(R Z2505 u128 128),Z7054,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3564⟩,⟨⟨(R u71 Z746 71),(R Z4951 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5750 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,(R Z7285 u52 52),Z2757,Z2757⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4235,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5171 u84 84),Z1023,Z1023⟩,⟨(R u36 Z2047 36),Z6798,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3018,Z7614,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4689 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1201,(R Z5298 u114 114),Z1201,Z1201⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6894,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3385,(R Z7844 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z564,(R (R Z4856 u76 76) u102 102),Z564,Z564⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5416 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7092,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3649⟩,⟨⟨Z794,(R Z5005 u102 102),Z794,Z794⟩,⟨(R u107 Z1808 107),(R Z5842 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2828,Z7416,Z2828,Z2828⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3982 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5051,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z6723,Z1911,Z1911⟩,⟨Z2860,Z7497,Z2860,Z2860⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4297 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5200 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6835,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7716 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4747 u76 76),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5326 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2437,Z6964,Z2437,Z2437⟩,Z3446⟩,⟨⟨(R Z674 u46 46),(R Z4908 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1585,Z5627,Z1585,Z1585⟩,⟨Z2656,(R Z7156 u52 52),Z2656,Z2656⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4107,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5075 u84 84) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6744,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7529 u28 28) u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4447 u114 114),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1129,Z5221,Z1129,Z1129⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6859,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7755 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z452,(R (R Z4773 u76 76) u102 102),Z452,Z452⟩,⟨Z1372,(R (R Z5371 u90 90) u102 102),Z1372,Z1372⟩,⟨Z2482,(R Z7020 u52 52),Z2482,Z2482⟩,Z3512⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5730 u102 102),Z1649,Z1649⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z7252 u28 28),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4190 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z5123 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z6771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2930 u128 128),(R Z7589 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4651 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5267 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6879 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,Z7811,Z3352,Z3352⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4796 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5404 u90 90) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z7069,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3574⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5824 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2766 u125 125),Z7294,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3826⟩⟩,⟨⟨⟨Z141,Z4247,Z141,Z141⟩,⟨(R Z1049 u29 29),(R Z5176 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2076,Z6802,Z2076,Z2076⟩,⟨(R u57 Z3029 57),(R Z7625 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4702,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,(R Z5302 u114 114),Z1207,Z1207⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6898,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3412⟩,⟨⟨(R Z620 u29 29),(R Z4882 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5442,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2630,Z7100,Z2630,Z2630⟩,Z3656⟩,⟨⟨(R Z805 u76 76),(R Z5009 u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1822 36),Z5850,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2834,(R Z7446 u28 28),Z2834,Z2834⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5056,Z864,Z864⟩,⟨(R Z1921 u102 102),Z6731,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2865,(R Z7510 u52 52),Z2865,Z2865⟩⟩,⟨⟨Z267,(R Z4303 u90 90),Z267,Z267⟩,⟨Z1108,(R Z5204 u90 90),Z1108,Z1108⟩,⟨(R u107 Z2222 107),(R Z6843 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7741 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4751 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1305 30),(R (R Z5346 u90 90) u114 114),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2444 107),(R Z6982 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3470⟩,⟨⟨Z689,(R (R Z4915 u84 84) u114 114),Z689,Z689⟩,⟨(R u93 Z1590 93),Z5631,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2660,(R Z7168 u52 52),Z2660,Z2660⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4127 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z5082 u84 84) u90 90) u114 114),Z917,Z917⟩,⟨(R u7 Z1986 7),Z6749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2905,Z7548,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4531 u102 102) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5241 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,Z6863,Z2261,Z2261⟩,⟨(R Z3263 u125 125),(R Z7762 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4779 u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1378,(R Z5392 u90 90),Z1378,Z1378⟩,⟨Z2489,Z7042,Z2489,Z2489⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R (R Z4941 u90 90) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5736 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7265,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4210 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5141 u84 84) u102 102),Z971,Z971⟩,⟨(R u71 Z2022 71),(R Z6783 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4662,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2325,Z6886,Z2325,Z2325⟩,⟨Z3372,Z7823,Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z4806 u76 76),Z548,Z548⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5408 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),Z7078,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3609⟩,⟨⟨Z774,(R Z4980 u102 102),Z774,Z774⟩,⟨(R u36 Z1713 36),Z5830,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R Z2771 u125 125),Z7337,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨Z162,(R Z4261 u90 90),Z162,Z162⟩,⟨(R u93 Z1060 93),(R (R Z5182 u84 84) u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2080 u102 102),(R Z6808 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3046 121),Z7636,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4711,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5308,Z1222,Z1222⟩,⟨Z2411,Z6918,Z2411,Z2411⟩,Z3422⟩,⟨⟨(R u93 Z631 93),(R Z4886 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1553,(R Z5496 u114 114),Z1553,Z1553⟩,⟨Z2640,Z7120,Z2640,Z2640⟩,Z3665⟩,⟨⟨(R Z809 u76 76),Z5032,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1829 36),(R Z5861 u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2842,Z7461,Z2842,Z2842⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3895 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),Z5040,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5870,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2852,(R Z7472 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4271 u90 90) u102 102),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u30 Z1078 30),(R Z5188 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u106 Z2173 106),Z6814,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3057 121),(R Z7689 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4733 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1230 u84 84),(R (R Z5316 u90 90) u102 102),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2428 107),Z6933,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3430⟩,⟨⟨Z652,(R Z4896 u76 76),Z652,Z652⟩,⟨(R Z1577 u29 29),Z5506,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2646,(R Z7132 u28 28),Z2646,Z2646⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4059 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R Z5066 u84 84),Z877,Z877⟩,⟨Z1931,Z6737,Z1931,Z1931⟩,⟨Z2873,Z7517,Z2873,Z2873⟩⟩,⟨⟨Z285,(R Z4311 u90 90),Z285,Z285⟩,⟨Z1118,(R Z5211 u102 102),Z1118,Z1118⟩,⟨(R u107 Z2233 107),Z6848,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3231,(R Z7747 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4762 u76 76) u84 84) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5351 u90 90),Z1358,Z1358⟩,⟨Z2461,(R Z6995 u28 28),Z2461,Z2461⟩,Z3500⟩,⟨⟨(R Z703 u94 94),(R Z4921 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1604,(R Z5641 u114 114),Z1604,Z1604⟩,⟨Z2665,(R Z7217 u28 28),Z2665,Z2665⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R (R Z5087 u84 84) u90 90),Z940,Z940⟩,⟨(R u7 Z1995 7),Z6755,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2916,(R Z7566 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z316 7),(R Z4552 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5246,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2280 106),Z6868,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3327,Z7777,Z3327,Z3327⟩⟩,⟨⟨Z499,(R (R Z4786 u76 76) u90 90),Z499,Z499⟩,⟨Z1387,(R (R Z5397 u90 90) u114 114),Z1387,Z1387⟩,⟨(R Z2501 u128 128),Z7049,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3546⟩,⟨⟨(R u71 Z740 71),(R Z4948 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5746 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2749,(R Z7276 u52 52),Z2749,Z2749⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4227,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5168 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u36 Z2041 36),(R Z6791 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2957 121),Z7607,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4683 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,Z5295,Z1195,Z1195⟩,⟨(R Z2345 u125 125),(R Z6891 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,(R Z7832 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z557,(R Z4835 u76 76),Z557,Z557⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5413 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2556 u114 114),Z7087,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3644⟩,⟨⟨Z783,Z4987,Z783,Z783⟩,⟨(R u36 Z1771 36),Z5837,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2825,(R Z7401 u28 28),Z2825,Z2825⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3947,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5045 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨Z2856,(R Z7491 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5193 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6832,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨Z3071,Z7707,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),(R Z4744 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R Z5323 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2433 107),Z6956,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3441⟩,⟨⟨(R u30 Z660 30),(R Z4903 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u93 Z1581 93),(R Z5606 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2651,Z7147,Z2651,Z2651⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4094,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z885,(R Z5070 u84 84),Z885,Z885⟩,⟨(R Z1947 u54 54),Z6741,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2877,(R Z7524 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R Z295 u102 102),Z4355,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1126 u94 94),Z5217,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6856,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7752 u28 28) u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z436 u105 105),(R (R Z4767 u76 76) u84 84),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1365 u28 28),(R (R Z5368 u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7011,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3506⟩,⟨⟨(R u7 Z710 7),(R Z4931 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z5652,Z1637,Z1637⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7244,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z5119 u84 84),Z958,Z958⟩,⟨(R u71 Z2010 71),Z6760,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2925 u128 128),Z7584,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4635,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5264 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2313,(R Z6876 u52 52),Z2313,Z2313⟩,⟨Z3339,Z7803,Z3339,Z3339⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4793 u76 76) u90 90) u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1393,(R Z5401 u90 90),Z1393,Z1393⟩,⟨(R Z2506 u128 128),Z7055,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3568⟩,⟨⟨(R u71 Z748 71),(R Z4955 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5817 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,Z7286,Z2758,Z2758⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4239,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,(R (R Z5172 u84 84) u114 114),Z1030,Z1030⟩,⟨(R u36 Z2048 36),Z6799,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3019 57),(R Z7616 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4691 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5299 u114 114),Z1203,Z1203⟩,⟨(R u126 Z2384 126),Z6895,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,Z7847,Z3386,Z3386⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4857 u76 76) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5417 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7096,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3651⟩,⟨⟨Z798,(R (R Z5006 u102 102) u114 114),Z798,Z798⟩,⟨(R Z1814 u100 100),Z5845,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,Z7427,Z2829,Z2829⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4006 u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5052,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z6724,Z1914,Z1914⟩,⟨Z2862,Z7498,Z2862,Z2862⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4298 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5201 u90 90),Z1103,Z1103⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6837 u52 52),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7725 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4748 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5341 u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2438 107),Z6965,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3449⟩,⟨⟨Z679,(R (R Z4910 u84 84) u102 102),Z679,Z679⟩,⟨Z1586,Z5628,Z1586,Z1586⟩,⟨Z2657,Z7158,Z2657,Z2657⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5077 u84 84) u90 90) u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1977,Z6745,Z1977,Z1977⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7532,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4455,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5236 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6860,Z2242,Z2242⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7759 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z454,(R Z4776 u76 76),Z454,Z454⟩,⟨Z1373,(R (R Z5372 u90 90) u102 102),Z1373,Z1373⟩,⟨Z2484,(R Z7029 u52 52),Z2484,Z2484⟩,Z3515⟩,⟨⟨(R u7 Z719 7),Z4936,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1653 u94 94),(R (R Z5732 u102 102) u114 114),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2719,(R Z7253 u28 28),Z2719,Z2719⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4191 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5124 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7590 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4654,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5286 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6883 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,(R Z7817 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4797 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5405 u90 90) u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u57 Z2515 57),(R Z7072 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3575⟩,⟨⟨Z765,Z4962,Z765,Z765⟩,⟨(R u65 Z1704 65),(R Z5825 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2767 u125 125),(R Z7297 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4248,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u93 Z1051 93),(R Z5177 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6803,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z3031 57),Z7626,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4703,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5303,Z1210,Z1210⟩,⟨Z2401,(R Z6899 u52 52),Z2401,Z2401⟩,Z3413⟩,⟨⟨Z621,(R (R Z4883 u76 76) u114 114),Z621,Z621⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5463 u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2632,Z7102,Z2632,Z2632⟩,Z3658⟩,⟨⟨(R Z806 u76 76),(R Z5010 u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1823 36),(R Z5855 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2836,(R Z7448 u28 28),Z2836,Z2836⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,(R (R Z5057 u84 84) u90 90),Z868,Z868⟩,⟨(R Z1922 u102 102),Z6732,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2866,(R Z7512 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z268,(R Z4306 u90 90),Z268,Z268⟩,⟨Z1109,(R Z5205 u90 90),Z1109,Z1109⟩,⟨(R u107 Z2223 107),(R Z6844 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7742 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5347 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2446 107),Z6985,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3471⟩,⟨⟨Z693,(R Z4917 u84 84),Z693,Z693⟩,⟨(R u93 Z1591 93),(R Z5632 u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2661,(R Z7192 u28 28),Z2661,Z2661⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4131 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5083 u84 84) u90 90),Z926,Z926⟩,⟨(R u7 Z1987 7),Z6750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2908,(R Z7550 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z310 7),(R Z4535 u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z5242,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2262 36),Z6864,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3319,(R (R Z7764 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z484 106),(R Z4780 u76 76),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1379,(R Z5393 u90 90),Z1379,Z1379⟩,⟨Z2491,(R Z7043 u28 28),Z2491,Z2491⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R Z4944 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5739 u102 102) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7267,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4211 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R (R Z5144 u84 84) u102 102),Z973,Z973⟩,⟨(R u71 Z2023 71),Z6785,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z7594 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4666,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨Z2330,Z6887,Z2330,Z2330⟩,⟨Z3373,Z7824,Z3373,Z3373⟩⟩,⟨⟨Z550,(R Z4812 u76 76),Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z5409 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2547 121),(R Z7080 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨Z776,Z4983,Z776,Z776⟩,⟨(R u36 Z1724 36),Z5833,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2800 126),Z7338,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4262 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1067 93),(R Z5183 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2081 u100 100),Z6810,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7641 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4716,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,Z5309,Z1223,Z1223⟩,⟨(R Z2423 u43 43),Z6919,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3424⟩,⟨⟨(R u93 Z635 93),(R Z4887 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1560,(R Z5498 u114 114),Z1560,Z1560⟩,⟨Z2642,Z7121,Z2642,Z2642⟩,Z3670⟩,⟨⟨(R Z810 u76 76),Z5034,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1831 36),Z5864,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2848,Z7463,Z2848,Z2848⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),Z5041,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5871,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2853,Z7479,Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4283 u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1079,(R Z5189 u84 84),Z1079,Z1079⟩,⟨(R u106 Z2175 106),(R Z6816 u52 52),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7693 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4734 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R Z5319 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2429,(R Z6936 u28 28),Z2429,Z2429⟩,Z3433⟩,⟨⟨Z653,(R Z4899 u76 76),Z653,Z653⟩,⟨Z1578,Z5507,Z1578,Z1578⟩,⟨Z2647,(R (R Z7135 u28 28) u52 52),Z2647,Z2647⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,(R (R Z5067 u84 84) u114 114),Z879,Z879⟩,⟨Z1937,(R Z6738 u28 28),Z1937,Z1937⟩,⟨Z2874,Z7518,Z2874,Z2874⟩⟩,⟨⟨Z287,Z4339,Z287,Z287⟩,⟨Z1121,Z5214,Z1121,Z1121⟩,⟨(R u107 Z2234 107),Z6849,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7749 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4764 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R (R Z5365 u90 90) u102 102),Z1361,Z1361⟩,⟨Z2463,(R Z6996 u28 28),Z2463,Z2463⟩,Z3501⟩,⟨⟨(R Z704 u94 94),Z4922,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1606,(R Z5642 u114 114),Z1606,Z1606⟩,⟨Z2697,Z7220,Z2697,Z2697⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4172 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R Z5089 u84 84),Z942,Z942⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2917,(R Z7568 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z317 7),(R Z4627 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5260 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,⟨Z3328,Z7790,Z3328,Z3328⟩⟩,⟨⟨Z514,(R (R (R Z4788 u76 76) u90 90) u102 102),Z514,Z514⟩,⟨Z1389,(R Z5398 u90 90),Z1389,Z1389⟩,⟨(R Z2503 u128 128),Z7050,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3547⟩,⟨⟨(R u71 Z742 71),(R Z4949 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R Z5747 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2752,Z7278,Z2752,Z2752⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4229 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5169 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u36 Z2042 36),Z6795,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2962 121),Z7608,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4686 u114 114),Z334,Z334⟩,⟨Z1197,Z5296,Z1197,Z1197⟩,⟨(R (R Z2346 u105 105) u125 125),Z6892,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3382,(R Z7842 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z559,(R Z4836 u76 76),Z559,Z559⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5414 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7090,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3645⟩,⟨⟨Z787,Z4989,Z787,Z787⟩,⟨(R Z1791 u43 43),(R Z5839 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2826,Z7404,Z2826,Z2826⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5046 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6716,Z1894,Z1894⟩,⟨Z2858,Z7495,Z2858,Z2858⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4291 u90 90) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5195 u90 90),Z1088,Z1088⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z6833,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7713,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4745 u76 76) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5324 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2434 107),(R Z6957 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3443⟩,⟨⟨Z663,(R Z4904 u84 84),Z663,Z663⟩,⟨(R u93 Z1582 93),Z5625,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2652,Z7153,Z2652,Z2652⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4099 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6742,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2878,(R Z7526 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z296 u102 102),Z4367,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1127 u94 94),Z5218,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 (R Z2238 u105 105) 107),Z6857,(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨Z3255,(R Z7753 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z440,(R (R Z4768 u76 76) u90 90),Z440,Z440⟩,⟨Z1369,(R (R Z5369 u90 90) u102 102),Z1369,Z1369⟩,⟨(R Z2479 u64 64),Z7017,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3509⟩,⟨⟨(R u7 Z713 7),Z4932,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R (R Z5726 u102 102) u114 114),Z1638,Z1638⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z7249 u28 28),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4185 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R Z5120 u84 84),Z961,Z961⟩,⟨(R u71 Z2012 71),(R Z6762 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2926 u128 128),(R Z7586 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4644,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5265 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6877,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z7808,Z3341,Z3341⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4794 u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1427,(R Z5402 u90 90),Z1427,Z1427⟩,⟨Z2507,(R Z7058 u28 28),Z2507,Z2507⟩,Z3570⟩,⟨⟨(R u71 Z749 71),Z4959,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5822,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,(R Z7292 u52 52),Z2761,Z2761⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4243,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5174 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2054,Z6800,Z2054,Z2054⟩,⟨(R u57 Z3020 57),(R Z7621 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4695,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,(R Z5300 u114 114),Z1205,Z1205⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6896,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3388,(R Z7848 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z572 u28 28),(R Z4876 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5437 u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2613,(R Z7097 u28 28),Z2613,Z2613⟩,Z3653⟩,⟨⟨Z800,(R Z5007 u102 102),Z800,Z800⟩,⟨(R u36 Z1819 36),Z5848,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2830,Z7437,Z2830,Z2830⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5053,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u102 102),Z6725,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2863,(R Z7499 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4299 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5202 u90 90) u114 114),Z1105,Z1105⟩,⟨(R u107 Z2220 107),(R Z6840 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3117,(R Z7732 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z392 1),(R Z4749 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5344 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2439 107),(R Z6972 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3458⟩,⟨⟨Z680,(R Z4913 u84 84),Z680,Z680⟩,⟨Z1588,Z5629,Z1588,Z1588⟩,⟨Z2658,Z7163,Z2658,Z2658⟩,Z3750⟩⟩,⟨⟨⟨Z35,Z4115,Z35,Z35⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5080 u84 84) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1981 7),(R Z6746 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7541,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4463,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2259 36),(R Z6861 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7760 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z461,(R Z4777 u76 76),Z461,Z461⟩,⟨Z1375,(R Z5390 u90 90),Z1375,Z1375⟩,⟨Z2485,Z7038,Z2485,Z2485⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R Z4937 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5734 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2735,(R (R Z7255 u28 28) u52 52),Z2735,Z2735⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5125 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),Z6774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z7591 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4655,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5288,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2321 u61 61),Z6884,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,Z7818,Z3355,Z3355⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4798 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5406 u90 90) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2516 57),Z7074,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3577⟩,⟨⟨Z770,Z4963,Z770,Z770⟩,⟨(R Z1706 u105 105),(R Z5826 u114 114),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2769 u125 125),Z7300,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4251,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u93 Z1054 93),(R (R Z5180 u84 84) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6804 u52 52),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3033 57),(R Z7632 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4704,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5305,Z1212,Z1212⟩,⟨Z2404,Z6900,Z2404,Z2404⟩,Z3415⟩,⟨⟨(R Z625 u29 29),(R Z4884 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5493,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2633,Z7103,Z2633,Z2633⟩,Z3661⟩,⟨⟨(R Z807 u76 76),(R Z5011 u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1825 36),(R Z5857 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2838,(R (R Z7451 u28 28) u52 52),Z2838,Z2838⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4046 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,(R Z5060 u84 84),Z869,Z869⟩,⟨Z1923,Z6733,Z1923,Z1923⟩,⟨Z2868,Z7514,Z2868,Z2868⟩⟩,⟨⟨Z269,(R Z4307 u90 90),Z269,Z269⟩,⟨Z1112,(R Z5206 u90 90),Z1112,Z1112⟩,⟨(R u107 Z2224 107),(R Z6845 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3207 126),(R Z7743 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4755 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z5348 u90 90),Z1341,Z1341⟩,⟨Z2451,(R Z6990 u52 52),Z2451,Z2451⟩,Z3472⟩,⟨⟨(R Z699 u94 94),(R Z4918 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1592 93),Z5636,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2662,Z7195,Z2662,Z2662⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4145 u84 84) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,(R (R Z5084 u84 84) u90 90),Z930,Z930⟩,⟨(R u7 Z1990 7),Z6751,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2910,Z7554,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z312 7),(R Z4539 u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z5243,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6865,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z3321,(R (R Z7768 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4782 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1381,(R Z5394 u90 90),Z1381,Z1381⟩,⟨Z2493,Z7044,Z2493,Z2493⟩,Z3525⟩,⟨⟨(R u71 Z733 71),(R Z4945 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z5740 u102 102) u114 114),Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7270 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4222,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R Z5145 u84 84) u102 102),Z976,Z976⟩,⟨Z2030,Z6786,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4670,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,(R Z5292 u114 114),Z1187,Z1187⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,⟨Z3375,(R Z7825 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z4831 u76 76),Z551,Z551⟩,⟨(R u93 Z1485 93),(R Z5410 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2548 121),Z7082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨Z777,Z4984,Z777,Z777⟩,⟨(R u36 Z1725 36),Z5834,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u126 Z2807 126),(R Z7357 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4263 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1072,(R Z5184 u84 84),Z1072,Z1072⟩,⟨(R (R Z2082 u100 100) u102 102),Z6811,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z3048 121),(R Z7644 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4717,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨(R Z2424 u43 43),(R Z6922 u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3425⟩,⟨⟨(R u93 Z641 93),(R (R Z4890 u76 76) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,Z5501,Z1563,Z1563⟩,⟨Z2643,Z7123,Z2643,Z2643⟩,Z3671⟩,⟨⟨Z811,Z5035,Z811,Z811⟩,⟨(R u36 Z1833 36),Z5866,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2849,(R Z7466 u52 52),Z2849,Z2849⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33148 ok33148)
