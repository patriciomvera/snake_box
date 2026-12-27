import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 1130534363252768862) (lf 57349)) (node (lf 35736342732825) (lf 7379400274593406222360) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 8412535051706494795828) (lf 13624713411) (lf 13624713411)) (node (lf 16175128777) (lf 136347495645260) (lf 16175128777) (lf 16175128777))) (node (node (lf 13490004101) (lf 3539327) (lf 7453178241490100633620) (lf 13490004101)) (node (lf 12282290339) (lf 83568924131352) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 864791189114060854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194321) (lf 1080989262411497562) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812111379) (lf 819754097288069172) (lf 96767761055776) (lf 1812111379)) (node (lf 16040583343) (lf 8264961085922410414108) (lf 16040583343) (lf 16040583343)) (node (lf 102157552558725185994768402) (lf 117653516156986) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1720444884563640414) (lf 1130534357749841932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261021641035644936) (lf 117656804573260) (lf 15972810822) (lf 1261021641035644936)) (node (lf 105015642841239) (lf 810742496027377708) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658228184424664121374) (lf 1053947873035239488) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178789) (lf 1130534359360454692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597573) (lf 3514795) (lf 104462731952136) (lf 1597573)) (node (lf 123708011454617) (lf 8412490000317058220056) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926090784102505085681668) (lf 8486367063997741006900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545428901930) (lf 1080992560946430028) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017453136398098442) (lf 83571944095768) (lf 9932685332) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 963853889181499416) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1008906378532192310) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 8634112179761805312100) (lf 2056439) (lf 2056439))) (node (node (lf 29138736029715) (lf 900819990092513334) (lf 11006427172) (lf 29138736029715)) (node (lf 12953460911) (lf 900805692481929244) (lf 12953460911) (lf 12953460911)) (node (lf 14967038163) (lf 117656200593466) (lf 14967038163) (lf 14967038163)) (node (lf 3293443) (lf 1130491477466808342) (lf 3293443) (lf 3293443))) (node (node (lf 50029859676187) (lf 8456339467) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559213) (lf 1080958476085575724) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 1035937872303718472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 138000118366250) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 7453160222693544607756) (lf 2483134469)) (node (lf 15235063971) (lf 819738698957897752) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 98962086985780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 1026943867054456916) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 864776894657298439) (lf 91269531746326) (lf 1187975)) (node (lf 26941055131685) (lf 1035911485635477528) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978771065200842) (lf 8412679167994082541622) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8121147495) (lf 1130480481410842632) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657349) (lf 117656804573242) (lf 130853024677926) (lf 86321931657349)) (node (lf 3557187603) (lf 85770363306012) (lf 3557187603) (lf 3557187603)) (node (lf 136354475983000) (lf 126452293746746) (lf 136354475983000) (lf 136354475983000)) (node (lf 3195149) (lf 1130494776270176282) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 136347495596043) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070832541726) (lf 1080958476085723180) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15369789635) (lf 1117002666804461640) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 16845881406) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3375481) (lf 7010555458514021908492) (lf 1105927)) (node (lf 125906229436579) (lf 1080947480969297944) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646789) (lf 9150666023434607001652) (lf 1646789) (lf 1646789)) (node (lf 13503584177088541573198) (lf 131949851967572) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 5435957257) (lf 819749699241558060) (lf 90170288537626) (lf 5435957257)) (node (lf 130303739076749) (lf 810733698726395932) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 1080963974583681078) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924214) (lf 1130534357481406472) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546404981246148614) (lf 109956263641099) (lf 130853695766576) (lf 84023517546404981246148614)) (node (lf 1387137825643986964) (lf 8412724189696705167388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794653) (lf 105561572606016) (lf 794653) (lf 794653)) (node (lf 3211543) (lf 16845635616) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413228684) (lf 1080987064931844192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691323553) (lf 8412724198492798189612) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369543845) (lf 128649974677580) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 1130517868430622782) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3391829) (lf 7231790284410349322248) (lf 548869)) (node (lf 53330676293657) (lf 702645110793535512) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 98961147248692) (lf 15235375299) (lf 15235375299)) (node (lf 1974501) (lf 1053965465221333068) (lf 1974501) (lf 1974501))) (node (node (lf 221195) (lf 117656804573195) (lf 7453205263087864905748) (lf 221195)) (node (lf 8486322024707295297670) (lf 1053925882802569240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128656686538890) (lf 8412580088802280210486) (lf 128656686538890) (lf 128656686538890)) (node (lf 17248952529) (lf 126452293746778) (lf 17248952529) (lf 17248952529))) (node (node (lf 5570224147) (lf 98965375254580) (lf 111061412429856) (lf 5570224147)) (node (lf 62126769446957) (lf 8855256896282189807644) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933445) (lf 128649974612026) (lf 5704933445) (lf 5704933445)) (node (lf 17249018049) (lf 1130496974890811412) (lf 17249018049) (lf 17249018049))) (node (node (lf 84122774184073) (lf 123154631229516) (lf 130855843250256) (lf 84122774184073)) (node (lf 1107989974220161190) (lf 819749694074175532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034212566) (lf 8486529200181396406336) (lf 15034212566) (lf 15034212566)) (node (lf 3309861) (lf 16845684774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3457381) (lf 114358336749576) (lf 1204363)) (node (lf 1008911880453062800) (lf 6715425574329711493144) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 109964384813188) (lf 900818887158333492) (lf 109964384813188) (lf 109964384813188)) (node (lf 130307900334283) (lf 1026938369496236116) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 6346382602072256233604) (lf 1035911486239457304) (lf 130851816718356) (lf 6346382602072256233604)) (node (lf 10994520700901422022666) (lf 8855401009271242670104) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302214727) (lf 1080963973643862070) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1053967665586847844) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 100064618512438) (lf 7231979450987862016036) (lf 46731190542357)) (node (lf 16174686381) (lf 8265042150715703230492) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 128649974726714) (lf 16577650839) (lf 16577650839)) (node (lf 3449251) (lf 1130500273559961622) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 9328869460) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 864785692495446060) (lf 12684992669) (lf 12684992669)) (node (lf 17248821409) (lf 963880277192114248) (lf 17248821409) (lf 17248821409)) (node (lf 3309873) (lf 1130534359763107882) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 7453178237092054122508) (lf 4630814725)) (node (lf 1351717) (lf 819738700702728216) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1053941275965423668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1035953265466703956) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 85771235721244) (lf 107762206408726) (lf 1695883)) (node (lf 1351106279510458404) (lf 6641602571436743295004) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843434569) (lf 1053942375477100598) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800663) (lf 1130491476527284232) (lf 8523800663) (lf 8523800663))) (node (node (lf 6641530511650192507012) (lf 126452897726522) (lf 11409080362) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 1026906483659014172) (lf 3959840803) (lf 3959840803)) (node (lf 6376087627) (lf 136347898544186) (lf 6376087627) (lf 6376087627)) (node (lf 3326221) (lf 16845586458) (lf 3326221) (lf 3326221))) (node (node (lf 2214830101) (lf 1035945568885194763) (lf 2214830101) (lf 2214830101)) (node (lf 12886466734) (lf 1026915279752036396) (lf 12886466734) (lf 12886466734)) (node (lf 15504007331) (lf 1026930674659786824) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 2056262) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3473785) (lf 111060070252556) (lf 581639)) (node (lf 12148056197) (lf 864774696976515096) (lf 12148056197) (lf 12148056197)) (node (lf 14027399305) (lf 100060658876470) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994799) (lf 8486529212276024311894) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9731940489) (lf 94563637493767) (lf 7453250302382673575962) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 810733700873879580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898670280) (lf 105558753935418) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056427) (lf 1130491476795719692) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 109960491597896) (lf 111063425695806) (lf 118209782145171)) (node (lf 103915996881045) (lf 1008892086894460956) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839366270349736509468) (lf 1026926274868314176) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3326231) (lf 1130517866417356832) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 1080989263955099748) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305052832) (lf 1026915281496997932) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029808136231) (lf 117653784674380) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 1130517868833275972) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 7453160220494521352200) (lf 286739)) (node (lf 87046201075363972919787536) (lf 9150287705672744402968) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530236715075) (lf 1026919677798334516) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040049) (lf 1035953265466703948) (lf 2040049) (lf 2040049))) (node (node (lf 1269899) (lf 774702707851493400) (lf 91269397528596) (lf 1269899)) (node (lf 11879637129) (lf 963853888913047576) (lf 11879637129) (lf 11879637129)) (node (lf 5436448843) (lf 9150449851752004452406) (lf 5436448843) (lf 5436448843)) (node (lf 811091) (lf 136347898544218) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 963869285364187188) (lf 7453340377673756033056) (lf 14161191059)) (node (lf 1369155863667154988) (lf 963856087936090140) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1761367) (lf 6040485946) (lf 1761367) (lf 1761367)) (node (lf 1157561459784024256) (lf 1130507970007253012) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10268893321) (lf 126452897726540) (lf 7674728344649111994430) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 819749698637578284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 8634112159970596012096) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1130517866820010022) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3408231) (lf 855758700689211400) (lf 1597603)) (node (lf 2885984291) (lf 810731501447970840) (lf 2885984291) (lf 2885984291)) (node (lf 125357748953220) (lf 98962086920244) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444023324234498250) (lf 117656200593492) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 139275) (lf 1116976279532273688) (lf 8191237155624174780436) (lf 139275)) (node (lf 129204361732267) (lf 1008889887871205400) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 100061598613558) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 9150639029324633423974) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 1026920777309929479) (lf 7453250308979743342630) (lf 46732801187861)) (node (lf 12953460881) (lf 85767544733724) (lf 12953460881) (lf 12953460881)) (node (lf 15101255833) (lf 1035951066443415610) (lf 15101255833) (lf 15101255833)) (node (lf 3383707) (lf 1130511268676403222) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 125351037140999) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 900814489514475564) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 1035937872303784008) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 1130511270421233712) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 7453205258689818394636) (lf 13221568645)) (node (lf 55528357404677) (lf 819738703521300504) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453641) (lf 1026919677798596660) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 125352782102612) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 927837190414745734) (lf 85771235786780) (lf 122055857782806) (lf 927837190414745734)) (node (lf 130304007577771) (lf 774704902915325980) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 8855446061760190873654) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 1130500272620437512) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 9060728890) (lf 130853293113386) (lf 810733704834072708)) (node (lf 12148170899) (lf 1116978477548601372) (lf 12148170899) (lf 12148170899)) (node (lf 6107521051) (lf 105558754033728) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 1130514567479771162) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186389) (lf 126452897726554) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 94566456393772) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 8855491107652069310536) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 16846028880) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7231979437793722482700) (lf 1122313)) (node (lf 8412526040113556504708) (lf 864774699795087384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 1008906378532044854) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080995317913600174) (lf 9150666042126304673878) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10805715081) (lf 1035922481624170540) (lf 114359544709146) (lf 10805715081)) (node (lf 11879702695) (lf 8855247889082935050268) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906933904) (lf 1035933474257109050) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105589) (lf 1130500272888872972) (lf 2105589) (lf 2105589))) (node (node (lf 963870386017198214) (lf 1035937874518523976) (lf 13153910852) (lf 963870386017198214)) (node (lf 9002857884217955877012) (lf 8634112140179386712092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701911) (lf 1116998268757901376) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 1130496975964553252) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 1080990361923141639) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231053472) (lf 8855491092258906521644) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911075) (lf 1053959967663112268) (lf 16040911075) (lf 16040911075)) (node (lf 3162443) (lf 138002668585030) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 90169080578056) (lf 1106053)) (node (lf 106113677893777) (lf 774702702684110872) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 864790089602433076) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 1053968763756265548) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 900803497418096664) (lf 96766955749396) (lf 42334217805837)) (node (lf 1450149) (lf 1053925882802634776) (lf 1450149) (lf 1450149)) (node (lf 5167996941) (lf 900819989488533558) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 8855491120846208843872) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 96768029491236) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 864776895999770652) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12618104422856248672326) (lf 128649974677562) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3219847) (lf 1130517865612050452) (lf 3219847) (lf 3219847))) (node (node (lf 10805780617) (lf 131948912148487) (lf 936859778536783942) (lf 10805780617)) (node (lf 1414164371814629402) (lf 94564040261676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510223393) (lf 109956800544840) (lf 6510223393) (lf 6510223393)) (node (lf 3244331) (lf 16443064362) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 7010429357724455305228) (lf 1409359877)) (node (lf 3422871587) (lf 8486313005409049673752) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 1053941275965358132) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444022773874507946) (lf 128649974726740) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 253959) (lf 819740897712504839) (lf 8781559987581718446100) (lf 253959)) (node (lf 1053937981860438154) (lf 9150611964845915668504) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040730831) (lf 1053942375477051446) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 1117019159881777254) (lf 2007269) (lf 2007269))) (node (node (lf 83418980840616371454885892) (lf 1116992772206690358) (lf 11140644902) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 1035913683047907356) (lf 1466419) (lf 1466419)) (node (lf 15101141145) (lf 1053967664244621370) (lf 15101141145) (lf 15101141145)) (node (lf 3260681) (lf 1130525562327777302) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 126450682986507) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 94564040409132) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913024067) (lf 8265105225299742343240) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 1130517867491098672) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 91268860657676) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 83568521330712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1477224663142137864) (lf 8855464075059188760628) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076833871) (lf 126452293746772) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 87971265249306) (lf 3288473613)) (node (lf 97318390243469) (lf 8486276978811053899804) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1026920779055136822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 137997836664840) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 105562176651328) (lf 11811733552) (lf 47830836387863)) (node (lf 1482805) (lf 8486466129995403804700) (lf 1482805) (lf 1482805)) (node (lf 745549) (lf 1026926274868248640) (lf 745549) (lf 745549)) (node (lf 3195157) (lf 1130494776672829472) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 9060728922) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 1035922479141044268) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 195719848296484) (lf 6040485964) (lf 195719848296484) (lf 195719848296484)) (node (lf 3547567) (lf 16846274670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3408255) (lf 7231799298206673846292) (lf 9740205143286557491204)) (node (lf 1324114368157466630) (lf 8412616101106624823320) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979607107) (lf 1080963973643714614) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 1053965465221333082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071633) (lf 1080958477897957420) (lf 90170691190816) (lf 14027071633)) (node (lf 12819226795) (lf 7379517370382741323804) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 109956800512058) (lf 5704933443) (lf 5704933443)) (node (lf 2007229) (lf 137998105100300) (lf 2007229) (lf 2007229))) (node (node (lf 13745439023113) (lf 5637767175) (lf 130855037943876) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 1053928083168247836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451359) (lf 8855401031261475225664) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 137999715713060) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 136348502573176) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 7084369478396991160372) (lf 5033730115) (lf 5033730115)) (node (lf 16175128805) (lf 125351037190220) (lf 16175128805) (lf 16175128805)) (node (lf 3178833) (lf 1130525565817438282) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 76974940848136) (lf 90117)) (node (lf 53328528777241) (lf 702645109854011416) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 8855256909476329340980) (lf 14161584323) (lf 14161584323)) (node (lf 1974503) (lf 8456454220) (lf 1974503) (lf 1974503))) (node (node (lf 13490135177) (lf 83571943604235) (lf 87970862596116) (lf 13490135177)) (node (lf 12282355879) (lf 1008889885857775640) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 864791189650931766) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194289) (lf 125352782102618) (lf 16175194289) (lf 16175194289))) (node (node (lf 3422724115) (lf 900818890580885556) (lf 104464342564896) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 8412535038512355262492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 6040420410) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 1130485979774369812) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261025489527685128) (lf 6040420359) (lf 114362765934666) (lf 1261025489527685128)) (node (lf 105015642742935) (lf 810742496564248620) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658223678075989245982) (lf 1080969471202115648) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 1130496976098770982) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3375461) (lf 107761266884616) (lf 1204359)) (node (lf 123708011454609) (lf 8855211858086892765208) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 8855301945472603127860) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 128651317035084) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017453136196747268) (lf 963853892201398296) (lf 111060607123476) (lf 81000834017453136196747268)) (node (lf 58826892337187) (lf 8265105198911463276568) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465223) (lf 1026920777310109750) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8855473108646722584676) (lf 2023651) (lf 2023651))) (node (node (lf 29139004465171) (lf 100060658843655) (lf 111061680865316) (lf 29139004465171)) (node (lf 132504104607919) (lf 900805693018800156) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 123151745499194) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 1130493676490096662) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 117653516222471) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559197) (lf 94566456180780) (lf 12953559197) (lf 12953559197)) (node (lf 123710025113761) (lf 1080973869248512072) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 1130514568553513002) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 84671790792716) (lf 4630618117)) (node (lf 11476983971) (lf 7084369463003828371480) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1008905279020630068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 1035951066443415636) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 864776894657298443) (lf 93468555034646) (lf 1433745)) (node (lf 26941055131661) (lf 9150666008041444212760) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8486466144289054965814) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 1130484879457419272) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 9060433978) (lf 7231979452087373643814) (lf 99516339658901)) (node (lf 3959873587) (lf 963856087936303132) (lf 3959873587) (lf 3959873587)) (node (lf 136353804779672) (lf 1080992560946430010) (lf 136353804779672) (lf 136353804779672)) (node (lf 3244301) (lf 1130496975293464602) (lf 3244301) (lf 3244301))) (node (node (lf 1946378261) (lf 9060728916) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372719) (lf 94566456328236) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 109959619231816) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 16443277380) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3408249) (lf 104463000387596) (lf 73735)) (node (lf 12148121765) (lf 83571339903000) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 1080962875072053300) (lf 13490495625) (lf 13490495625)) (node (lf 13503584177088541540430) (lf 1080981565830021206) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 3288604689) (lf 94561892663303) (lf 7453223280784909303834) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 7379508363183486566428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 1116992771602710582) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924214) (lf 1130484879725854732) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279848181766) (lf 109960491532360) (lf 7231979457584931782704) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 8486511165991677591580) (lf 169328347742228) (lf 169328347742228)) (node (lf 696397) (lf 963875879145603136) (lf 696397) (lf 696397)) (node (lf 3227927) (lf 1130507970812559392) (lf 3227927) (lf 3227927))) (node (node (lf 846763051944411276) (lf 1117015861950873696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744801) (lf 8855446056262632734764) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003074083391570215076) (lf 131948912214092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 1130525565012131902) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3473749) (lf 666607516339306504) (lf 155659)) (node (lf 87045020344130017658339344) (lf 8412417942723020161048) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1017928978064244931) (lf 98961684119604) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2040037) (lf 1080987063388209228) (lf 2040037) (lf 2040037))) (node (node (lf 352267) (lf 123154362793995) (lf 7674566191972782178324) (lf 352267)) (node (lf 11879637157) (lf 1080947480969445400) (lf 11879637157) (lf 11879637157)) (node (lf 128656485138570) (lf 8486367065097252634678) (lf 128656485138570) (lf 128656485138570)) (node (lf 16174948529) (lf 1080992560946430042) (lf 16174948529) (lf 16174948529))) (node (node (lf 10134659219) (lf 98961684070407) (lf 114359947362336) (lf 10134659219)) (node (lf 62125695672337) (lf 819740902544556060) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933397) (lf 131948912148538) (lf 5704933397) (lf 5704933397)) (node (lf 17248952545) (lf 1130500273425743892) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893333) (lf 125351037075463) (lf 130856782774366) (lf 10268893333)) (node (lf 1107989974220161174) (lf 7084369473998944649260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15034212558) (lf 8634103152771341254720) (lf 15034212558) (lf 15034212558)) (node (lf 3162407) (lf 1130507971215212582) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3506533) (lf 122054918258696) (lf 1597579)) (node (lf 1008911880453030032) (lf 810731499703140376) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1026930679425286276) (lf 8412616116499787612212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307900137643) (lf 1035945568885194836) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 702640716170477700) (lf 1035911486507892760) (lf 7453340371076686266388) (lf 702640716170477700)) (node (lf 10994736873683535806474) (lf 963853891597418520) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6375989323) (lf 1116992771199696950) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 9150666049822886068324) (lf 2056403) (lf 2056403))) (node (node (lf 29138736029701) (lf 963870384875814966) (lf 7453340379872779288612) (lf 29138736029701)) (node (lf 106114751766673) (lf 8412616103305648078876) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 131948912263226) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3482023) (lf 16442900502) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 123154362794068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044384964764) (lf 8412580083304722071596) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345375905) (lf 109957203263560) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326257) (lf 16443113520) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 87970325725196) (lf 9463472261)) (node (lf 29140078338083) (lf 7896026202248525037592) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646665) (lf 1080962874132299828) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 1053967664244621396) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 85767544340487) (lf 10066903062) (lf 1433735)) (node (lf 1351106279510458380) (lf 6715389547731715719196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192783) (lf 1080963973643976758) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800631) (lf 1130493675550572552) (lf 8523800631) (lf 8523800631))) (node (node (lf 702645114753925252) (lf 128651921014842) (lf 111062083518506) (lf 702645114753925252)) (node (lf 3959840787) (lf 1035913683047972892) (lf 3959840787) (lf 3959840787)) (node (lf 6376087579) (lf 900825483691229248) (lf 6376087579) (lf 6376087579)) (node (lf 3162383) (lf 1130507970409906202) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 1117010364392734806) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550638) (lf 1035922479140995116) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772442819) (lf 8634112164368642523208) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 16443326538) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3506553) (lf 114358605185036) (lf 1122439)) (node (lf 15369412773) (lf 8412580072309605793816) (lf 15369412773) (lf 15369412773)) (node (lf 14027399305) (lf 100061195747382) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913796814) (lf 8855464093750886432854) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10805715085) (lf 94563637493771) (lf 104463939911706) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 8264952078723155656732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 963875879145439290) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105595) (lf 1130493675819008012) (lf 2105595) (lf 2105595))) (node (node (lf 819738705199775878) (lf 963880280480464968) (lf 114361960628286) (lf 819738705199775878)) (node (lf 1098981675319574692) (lf 8486529180390187106332) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 1035933474257272896) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 1130525562998865952) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 1080989262411497483) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231151792) (lf 8634112148975479734316) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13208400242012121219142) (lf 1008923970718318668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 1130525565414785092) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 7453178234893030866952) (lf 548883)) (node (lf 88521223381137) (lf 702645113209454616) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734412128323) (lf 1035926877187293236) (lf 46734412128323) (lf 46734412128323)) (node (lf 1974473) (lf 1080989262411497548) (lf 1974473) (lf 1974473))) (node (node (lf 1400971) (lf 810731504870522904) (lf 7453232284685629177876) (lf 1400971)) (node (lf 1450151) (lf 83568924196888) (lf 1450151) (lf 1450151)) (node (lf 44535388921869) (lf 864791192469504054) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1026943868799320160) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 909815090625691680) (lf 10403111059)) (node (lf 1369155862660481040) (lf 85767947239452) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 47834326425623) (lf 123151745450042) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 1103489670777962516) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 126450682920971) (lf 8781532989073698357310) (lf 88520954912905)) (node (lf 34638576050203) (lf 864785690750566444) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 1035933475868033088) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 1130525563401519142) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7674701293364533772296) (lf 7158066364012550996100)) (node (lf 3422855203) (lf 7896017195049270280216) (lf 3422855203) (lf 3422855203)) (node (lf 56629748359235) (lf 1008905279020564532) (lf 56629748359235) (lf 56629748359235)) (node (lf 9224444023324234498218) (lf 123151745499220) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 139271) (lf 83571944439832) (lf 909808493555925012) (lf 139271)) (node (lf 129204227498147) (lf 8486529178191163850776) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1008906378532257846) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1053968765098475622) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 1026920779659116598) (lf 96768163708966) (lf 46732801122309)) (node (lf 16174817457) (lf 85767947386908) (lf 16174817457) (lf 16174817457)) (node (lf 14430052505) (lf 1053965465221333050) (lf 14430052505) (lf 14430052505)) (node (lf 3178761) (lf 137998776188950) (lf 3178761) (lf 3178761))) (node (node (lf 10470252682) (lf 125353386082388) (lf 10470252682) (lf 10470252682)) (node (lf 69823350956091) (lf 9150485875051465343020) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 1080973869248577608) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 138000521019440) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 90169349013516) (lf 10000375941)) (node (lf 55528894275589) (lf 864774695634288664) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 1035926877187555380) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 1053968763756265556) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187857) (lf 963856091224653852) (lf 130851950936086) (lf 1187857)) (node (lf 103915460059301) (lf 774704903452196892) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 8486529194683838267446) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 16442785800) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733705035423876) (lf 900825483422728203) (lf 7231979454286396899370) (lf 810733705035423876)) (node (lf 12282388643) (lf 85770363371548) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 963875879145537600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 1130517866014703642) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186381) (lf 126453166162010) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 8412679162496524402732) (lf 175926223028272) (lf 175926223028272)) (node (lf 195719848542276) (lf 1053952272424058952) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440961) (lf 16443490398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 7453340366678639755276) (lf 9739988966106397196292)) (node (lf 1368103) (lf 900803493458673688) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1026920777309962294) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317645164718) (lf 1080981566769725526) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456905) (lf 1053936877918584843) (lf 130852219371546) (lf 11879456905)) (node (lf 12819243183) (lf 9150395794262824747036) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898621072) (lf 1053947873035026490) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2105581) (lf 16442818572) (lf 2105581) (lf 2105581))) (node (node (lf 963870385950048390) (lf 1053952273028038728) (lf 111063828348996) (lf 963870385950048390)) (node (lf 1098981675319459988) (lf 8855473069064303984668) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332690001951) (lf 105561572671552) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 16443015204) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 126452897923174) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096835744) (lf 1053936879261270060) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16577847527) (lf 1080981565829988428) (lf 16577847527) (lf 16577847527)) (node (lf 3195211) (lf 138003608223814) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 91268592222216) (lf 1138821)) (node (lf 123705863938193) (lf 774702703892070424) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 864790090139303988) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1080990361923141708) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 83567984181255) (lf 7231916391796985692180) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 1080947480969510936) (lf 1351817) (lf 1351817)) (node (lf 44535388872717) (lf 100061195894838) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 1053965466563592288) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 100064618299446) (lf 7010555471708161441828) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 864776896402423836) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 131948912214074) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 1130525562193559572) (lf 3227907) (lf 3227907))) (node (node (lf 720660063086346376) (lf 131950455947340) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814563866) (lf 1008900880973905964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321425) (lf 963880277192048712) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 16845717546) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 7231790286609372577804) (lf 2483101701)) (node (lf 3422904355) (lf 8855247886883911794712) (lf 3422904355) (lf 3422904355)) (node (lf 56630151012419) (lf 1080962874132234292) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175177963) (lf 131948912263252) (lf 16175177963) (lf 16175177963))) (node (node (lf 647199) (lf 85765799510023) (lf 87970996813846) (lf 647199)) (node (lf 1053936882281627786) (lf 1026904286380720152) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972619) (lf 1080963973643927606) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 9150666053121420951658) (lf 2007221) (lf 2007221))) (node (node (lf 86321931657363) (lf 100064618856502) (lf 111061815083046) (lf 86321931657363)) (node (lf 3691421747) (lf 1053928081825824796) (lf 3691421747) (lf 3691421747)) (node (lf 16711950489) (lf 125352782102586) (lf 16711950489) (lf 16711950489)) (node (lf 3293449) (lf 1130534358420930582) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 128649974677515) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 1008900880974053420) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024035) (lf 963880279876485192) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 1130525564072607792) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 7453232280287582666764) (lf 13221666949)) (node (lf 11611185315) (lf 963853888912834584) (lf 11611185315) (lf 11611185315)) (node (lf 14027399365) (lf 1026919679543509044) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324303) (lf 1080992560946430036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957261) (lf 1116978478823964700) (lf 7010483408616565243930) (lf 5435957261)) (node (lf 103915728511117) (lf 8855211860285916020764) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901283135817486237712) (lf 8855473083357955145782) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 1130514566271811592) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 963875882433953856) (lf 111062486171696) (lf 47832447000599)) (node (lf 29140480991253) (lf 8855401011470265925660) (lf 29140480991253) (lf 29140480991253)) (node (lf 745501) (lf 1035933474257207360) (lf 745501) (lf 745501)) (node (lf 3227925) (lf 1130496975696117792) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 9329164378) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 1053936877918961708) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789637) (lf 123151745450060) (lf 15369789637) (lf 15369789637)) (node (lf 3457347) (lf 1130511271360757822) (lf 3457347) (lf 3457347)))) (node (node (node (lf 9740205143287027277830) (lf 3441023) (lf 7674521155976508391444) (lf 9740205143287027277830)) (node (lf 1324114369164140550) (lf 900803496814116888) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99739700883462732043010058) (lf 1116992771199549494) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723713616) (lf 1080987063388209242) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14027202705) (lf 1116987274648551468) (lf 91270202834976) (lf 14027202705)) (node (lf 16040452267) (lf 819740899189112860) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 109957203165242) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 1130514566540247052) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 9060384844) (lf 13556596806) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 1080949680932519964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364418639) (lf 963875881829974080) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 1130514568150859812) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 6346382606463792283672) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 819754093328646196) (lf 5570601027) (lf 5570601027)) (node (lf 16711999717) (lf 126450683035724) (lf 16711999717) (lf 16711999717)) (node (lf 3211601) (lf 1130534361910591562) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 7453115184498247565320) (lf 155653)) (node (lf 35736342700049) (lf 702645110390882328) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 819754096684089396) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 1026943867054456908) (lf 2040039) (lf 2040039))) (node (node (lf 7379382255801213173892) (lf 100064618266635) (lf 7010483405318030360596) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 1026904284635693080) (lf 15503581351) (lf 15503581351)) (node (lf 128656686538946) (lf 7896071254737473241142) (lf 128656686538946) (lf 128656686538946)) (node (lf 132507191877809) (lf 1053968763756265562) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570207763) (lf 98965106819124) (lf 107762877497376) (lf 5570207763)) (node (lf 1450033) (lf 8486322014807327686684) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 125351037075514) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 1130491477332590612) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527668744) (lf 9328869452) (lf 122059347443786) (lf 1261025489527668744)) (node (lf 135802505322647) (lf 810742496966901804) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 105561572720704) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227941) (lf 1130500274633703462) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3391845) (lf 9127378952) (lf 1335431)) (node (lf 864779649611399312) (lf 9150359763266782461976) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125907571875973) (lf 864790092957876276) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245347) (lf 1117024657037197388) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 95118293082253) (lf 1026904286984699928) (lf 114359142055956) (lf 95118293082253)) (node (lf 58827831877675) (lf 8412679151501408124952) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1035927976699068470) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1035953267077333092) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 100064618446902) (lf 114360215797796) (lf 46732801122323)) (node (lf 12953460909) (lf 7896107269240841109532) (lf 12953460909) (lf 12953460909)) (node (lf 16577716439) (lf 125351037190202) (lf 16577716439) (lf 16577716439)) (node (lf 3326211) (lf 1130494776001740822) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 117656804573268) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 864785691555921964) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 1117002666804346952) (lf 17248821457) (lf 17248821457)) (node (lf 3244337) (lf 1130517867088445482) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7010456379322219577356) (lf 2483200005)) (node (lf 12013887651) (lf 7379517368183718068248) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 1026919677798547508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 1053965465221333076) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 900805696441352220) (lf 96767089967126) (lf 1695889)) (node (lf 24741897609229) (lf 1080947481909264408) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 963870384271835190) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 1130485978969063432) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 9328869434) (lf 96768432144426) (lf 99516071190661)) (node (lf 3691405347) (lf 85767947452444) (lf 3691405347) (lf 3691405347)) (node (lf 1117015867253129368) (lf 128651317035066) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3260685) (lf 1130500273828397082) (lf 3260685) (lf 3260685))) (node (node (lf 1946378253) (lf 8456405003) (lf 1946378253) (lf 1946378253)) (node (lf 105565935550638) (lf 963864884029325356) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772475619) (lf 1008916276150272072) (lf 15772475619) (lf 15772475619)) (node (lf 3211583) (lf 16845930564) (lf 3211583) (lf 3211583)))) (node (node (node (lf 188423) (lf 3424633) (lf 107761535320076) (lf 188423)) (node (lf 11611185285) (lf 7379562404179991855128) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 864791188308705334) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090831) (lf 117656200626262) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436088337) (lf 94567060308012) (lf 91269800181786) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 810733699934355484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353737) (lf 900825483422728250) (lf 132506252353737) (lf 132506252353737)) (node (lf 3080313) (lf 1130485979237498892) (lf 3080313) (lf 3080313))) (node (node (lf 84023517546408279781031942) (lf 109960223162440) (lf 107764890763326) (lf 84023517546408279781031942)) (node (lf 103915996995749) (lf 8855446047466539712540) (lf 103915996995749) (lf 103915996995749)) (node (lf 696349) (lf 105559156752448) (lf 696349) (lf 696349)) (node (lf 3277079) (lf 137999447277600) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413179532) (lf 123154363039840) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557105825) (lf 8486529189186280128556) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 136347495596108) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 1130534361105285182) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 7453151213295266594824) (lf 286731)) (node (lf 87046200935750735069642768) (lf 8486204919017992585240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 98962086772788) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 1117015860944044108) (lf 1876169) (lf 1876169))) (node (node (lf 614411) (lf 702645113813434392) (lf 90169885884436) (lf 614411)) (node (lf 11208532105) (lf 1116976278525280280) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576127045770) (lf 8633941017687197483062) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9445818464107209818288) (lf 128651317035098) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403094675) (lf 98965106884660) (lf 122056528871456) (lf 10403094675)) (node (lf 62126769446929) (lf 85767007715356) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704818709) (lf 8456339514) (lf 5704818709) (lf 5704818709)) (node (lf 17248952513) (lf 16442884116) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954929289) (lf 125353386082380) (lf 882809985267433534) (lf 88520954929289)) (node (lf 1107986125593821334) (lf 819749695819005996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269340878) (lf 8855464081656258527296) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211559) (lf 137999849930790) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3539301) (lf 130851011411976) (lf 1335443)) (node (lf 1335331) (lf 7379508360984463310872) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 98961684267060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962027) (lf 1053959967663112276) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 774698310208405636) (lf 1080947482513244184) (lf 882786895523250196) (lf 774698310208405636)) (node (lf 10994736881380184383498) (lf 1008889885857890328) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7449731147) (lf 100064014467126) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1080989263351119972) (lf 2056371) (lf 2056371))) (node (node (lf 46730922074117) (lf 100064886997046) (lf 909817289648947236) (lf 46730922074117)) (node (lf 132504104607917) (lf 8855337961075482624028) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101255881) (lf 8456454202) (lf 15101255881) (lf 15101255881)) (node (lf 3514795) (lf 16845553686) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 123151745449995) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 864785694911365164) (lf 1564735) (lf 1564735)) (node (lf 1153045214564843680) (lf 1008916274136907848) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375413) (lf 16845766704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 7010483400919983849484) (lf 10000343173)) (node (lf 55528894275619) (lf 8412535036313332006936) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 1116991671688134708) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 1080989262411497556) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695879) (lf 85770967351324) (lf 111060741341206) (lf 1695879)) (node (lf 97318390292645) (lf 774704901707366428) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 100064014581814) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 1130494775062216712) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733705035423890) (lf 128652189450298) (lf 114360618450986) (lf 810733705035423890)) (node (lf 12282405043) (lf 1053928081825890332) (lf 12282405043) (lf 12282405043)) (node (lf 6107586635) (lf 900825484228100160) (lf 6107586635) (lf 6107586635)) (node (lf 3211535) (lf 1130511268944838682) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 117656804900950) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819284142) (lf 1053936877918912556) (lf 12819284142) (lf 12819284142)) (node (lf 15772442787) (lf 8855473093253559795784) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 16845979722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3539321) (lf 122055186694156) (lf 1237127)) (node (lf 125906229502117) (lf 8633941001194523066392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646729) (lf 963870381587251254) (lf 1646729) (lf 1646729)) (node (lf 1080995317913796782) (lf 1026938371241181270) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879456909) (lf 963864887317676076) (lf 10335338522) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 8412526031313100505116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823360086160) (lf 105559156588602) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056429) (lf 1130494775330652172) (lf 2056429) (lf 2056429))) (node (node (lf 963853893275631750) (lf 1008916276754251848) (lf 122058542137406) (lf 963853893275631750)) (node (lf 1098981675319574676) (lf 8634103132980131954716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332690034775) (lf 1053947873035190336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 1130534359092019232) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231151776) (lf 8855473077860397006892) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13208400242012121219110) (lf 1026938369496236108) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457353) (lf 1130534361507938372) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 87970057289736) (lf 548899)) (node (lf 106113677893785) (lf 6641602569237720039448) (lf 106113677893785) (lf 106113677893785)) (node (lf 55531042021443) (lf 1080962874132086836) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040009) (lf 1117018059967332428) (lf 2040009) (lf 2040009))) (node (node (lf 1663115) (lf 819738704125280280) (lf 7674593213570546450452) (lf 1663115)) (node (lf 1368201) (lf 1026904284635758616) (lf 1368201) (lf 1368201)) (node (lf 5167996997) (lf 900819986133090358) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 8855473106447699329120) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1026919680147488820) (lf 91270471270436) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 1053928081825677340) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 65427317907527) (lf 125351037141050) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 137998641971220) (lf 3187075) (lf 3187075))) (node (node (lf 10805780629) (lf 128651921014860) (lf 936853181466984510) (lf 10805780629)) (node (lf 32439015923739) (lf 94563100737580) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338081) (lf 1053947874377547840) (lf 6510338081) (lf 6510338081)) (node (lf 3162411) (lf 1130534359494672422) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3457383) (lf 909801896486158344) (lf 1089541)) (node (lf 6644080675) (lf 810731501850624024) (lf 6644080675) (lf 6644080675)) (node (lf 47834058006599) (lf 1026919677798481972) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 125351037190228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253969) (lf 83572212875288) (lf 936830091722801172) (lf 253969)) (node (lf 783720904639398026) (lf 8634103130781108699160) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 1026920777310175286) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 9150666050922397696102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83417800140907063963435012) (lf 1026920777309929483) (lf 104464745218086) (lf 83417800140907063963435012)) (node (lf 132504104607889) (lf 1008892084881031196) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711868569) (lf 1080987063388209210) (lf 16711868569) (lf 16711868569)) (node (lf 3211529) (lf 1130514567211335702) (lf 3211529) (lf 3211529))) (node (node (lf 85772310036618) (lf 125351037141003) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356211743) (lf 94563637755948) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 109959619182664) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 1130514568956166192) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 7010501415318493364236) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 900803493190123544) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1477224663142154308) (lf 1080962874132348980) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826572574799) (lf 1080990361923141716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957193) (lf 1008892087498440732) (lf 7453340372176197894166) (lf 1140957193)) (node (lf 95119232770189) (lf 7895981168451274506268) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 8634103147273783115830) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 16845438984) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 105562176585792) (lf 104465416306736) (lf 1237015)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 12282388627) (lf 12282388627)) (node (lf 794715) (lf 105559156686912) (lf 794715) (lf 794715)) (node (lf 3326223) (lf 1130525562596212762) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 128652189450330) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 1008900880974168108) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848542244) (lf 1080973870188331080) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473729) (lf 16846143582) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 909804095509413900) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 900803493995544600) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 1035927976698921014) (lf 58829979623499) (lf 58829979623499)) (node (lf 1076488969238724782) (lf 1026943867054456922) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14026940553) (lf 1053936880133685292) (lf 909811792090808346) (lf 14026940553)) (node (lf 16040468655) (lf 810733703289798684) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1116998268757737530) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 16845471756) (lf 2105533) (lf 2105533))) (node (node (lf 1253401) (lf 1080973870792310856) (lf 114362363281476) (lf 1253401)) (node (lf 1499191) (lf 1035913684658733084) (lf 1499191) (lf 1499191)) (node (lf 69825498701855) (lf 8486466149786613104704) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 16845668388) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 126452293746699) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1080958477025542188) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 117656200593484) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 138004682096710) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 7453232278088559411208) (lf 1204357)) (node (lf 123708011454621) (lf 774702704428941336) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 864790090541957172) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 1117019159478976588) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 83571944030232) (lf 104463537258516) (lf 81000833945388945089052676)) (node (lf 1450121) (lf 1116976278525345816) (lf 1450121) (lf 1450121)) (node (lf 5436448781) (lf 963870381587398710) (lf 5436448781) (lf 5436448781)) (node (lf 2007251) (lf 9150666047623862812768) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 864791188308672519) (lf 104464611000356) (lf 1220629)) (node (lf 106114751783085) (lf 8633941003393546321948) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 8456405050) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3252619) (lf 1130534358286712852) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 136348502523980) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1035922479140782124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821471) (lf 109957203198024) (lf 17248821471) (lf 17248821471)) (node (lf 3309867) (lf 1130507971483648042) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 7453151215494289850380) (lf 4630585349)) (node (lf 11476967587) (lf 9150395792063801491480) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 98964502839348) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906726117) (lf 136347495645268) (lf 15906726117) (lf 15906726117))) (node (node (lf 9961593097067841011718) (lf 85765799510027) (lf 90170020102166) (lf 9961593097067841011718)) (node (lf 1053937981793255562) (lf 8855473066865280729112) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 100064014532662) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1117021358905032810) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190675) (lf 5100748811) (lf 114360350015526) (lf 99516071190675)) (node (lf 3959857203) (lf 1080949679992700956) (lf 3959857203) (lf 3959857203)) (node (lf 136354475983048) (lf 1053968763756265530) (lf 136354475983048) (lf 136354475983048)) (node (lf 3326217) (lf 1130491477735243802) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 131948912214027) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 1026915279751970860) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 1008916274136957000) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 1130534360165761072) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 93467883945996) (lf 13221798021)) (node (lf 12148056227) (lf 83568923983896) (lf 12148056227) (lf 12148056227)) (node (lf 14027399365) (lf 8855473082258443518004) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291535) (lf 128651317035092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 85770362912779) (lf 720660607472500762) (lf 2214731785)) (node (lf 130304007577741) (lf 774704906270769180) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 1035927978309894198) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 1130517864806744072) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 1008911878707740736) (lf 114361021104176) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 1035913683048022044) (lf 169328347856932) (lf 169328347856932)) (node (lf 794709) (lf 1053947873035124800) (lf 794709) (lf 794709)) (node (lf 3277077) (lf 1130500274231050272) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 1026943869403299936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691421873) (lf 1080958476085837868) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 125351037141068) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 138001460543550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9731907717) (lf 3473791) (lf 84672327663636) (lf 9731907717)) (node (lf 10847144912192639614982) (lf 83568521478168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 100064014319670) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713584) (lf 123153758814298) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1204243) (lf 94566456066055) (lf 7453232291282698944544) (lf 1204243)) (node (lf 12819226791) (lf 819740899725983772) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 109959619084346) (lf 5839151123) (lf 5839151123)) (node (lf 1153058959936815292) (lf 1130517865075179532) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143619751945) (lf 5637767179) (lf 13959299142) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 810742494819418156) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418591) (lf 1026926274868363328) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244321) (lf 1130517866685792292) (lf 3244321) (lf 3244321))) (node (node (lf 35736342749209) (lf 6715317487938654404632) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 819754093865517108) (lf 5033746499) (lf 5033746499)) (node (lf 1892581) (lf 128649974726732) (lf 1892581) (lf 1892581)) (node (lf 3244369) (lf 1130525566220091472) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 81372987424776) (lf 286725)) (node (lf 53328528744465) (lf 7895909108658213191704) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161633475) (lf 864790088797077556) (lf 14161633475) (lf 14161633475)) (node (lf 1892553) (lf 1035951066443415628) (lf 1892553) (lf 1892553))) (node (node (lf 106507) (lf 9060384779) (lf 7231844334202947633172) (lf 106507)) (node (lf 15503646887) (lf 1035911484024651800) (lf 15503646887) (lf 15503646887)) (node (lf 113263322349706) (lf 864791190053584950) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175177937) (lf 1080990361923141722) (lf 16175177937) (lf 16175177937))) (node (node (lf 1812127763) (lf 98961147199499) (lf 10737991712) (lf 1812127763)) (node (lf 35737416605713) (lf 8633895967397272535068) (lf 35737416605713) (lf 35737416605713)) (node (lf 117661905731730) (lf 126450682921018) (lf 117661905731730) (lf 117661905731730)) (node (lf 17249018081) (lf 1130494775867523092) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954929301) (lf 123154362794060) (lf 122059750096976) (lf 88520954929301)) (node (lf 855784546461073558) (lf 810742499382820908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269340878) (lf 8855446067257749012544) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260709) (lf 16443031590) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3424613) (lf 111059801817096) (lf 1597575)) (node (lf 1008894837687255184) (lf 774702707247513624) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125357748953282) (lf 900818886621462580) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407546245323) (lf 131949851967564) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293049477) (lf 1026904287253135384) (lf 122055723565076) (lf 95118293049477)) (node (lf 58827831861283) (lf 8486466127796380549144) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 1053942375476985910) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 8855491123045232099428) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 100060658843659) (lf 122056797306916) (lf 29139004497941)) (node (lf 11879686289) (lf 900805693421453340) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 126450683035706) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 1130496975025029142) (lf 3350935) (lf 3350935))) (node (node (lf 32437673615379) (lf 117653516222475) (lf 32437673615379) (lf 32437673615379)) (node (lf 12685058205) (lf 864785692092792876) (lf 12685058205) (lf 12685058205)) (node (lf 15101206689) (lf 109959619117128) (lf 15101206689) (lf 15101206689)) (node (lf 3260721) (lf 1130525563669954602) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 693631313126834188) (lf 4630683653)) (node (lf 15235113123) (lf 819738700165857304) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 1035926877187506228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080994218402152620) (lf 1080987063388209236) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1433739) (lf 85767007469579) (lf 104463671476246) (lf 1433739)) (node (lf 26941055082509) (lf 1116976278928293912) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 1035927976699183158) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800679) (lf 1130488177992351752) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626117) (lf 123154631229498) (lf 107763548586026) (lf 99516339626117)) (node (lf 3691405331) (lf 1008892084881096732) (lf 3691405331) (lf 3691405331)) (node (lf 136354475868312) (lf 131949851967546) (lf 136354475868312) (lf 136354475868312)) (node (lf 3293453) (lf 16442933274) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1008923970718318603) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466742) (lf 94564040474668) (lf 12886466742) (lf 12886466742)) (node (lf 15504007363) (lf 8634103157169387765832) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 2007110) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3449251) (lf 9395814412) (lf 319495)) (node (lf 15369347237) (lf 864774696439644184) (lf 15369347237) (lf 15369347237)) (node (lf 1712329) (lf 900819985864540214) (lf 1712329) (lf 1712329)) (node (lf 131407411994831) (lf 1008923972731666518) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436219409) (lf 94563100622859) (lf 7453232287984164061210) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 810733700471226396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 105558217064506) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040055) (lf 1130488178260787212) (lf 2040055) (lf 2040055))) (node (node (lf 118209782161559) (lf 109956800512011) (lf 12751257662) (lf 118209782161559)) (node (lf 99517816152213) (lf 9150593952646429409308) (lf 99517816152213) (lf 99517816152213)) (node (lf 630813) (lf 1008911876090396736) (lf 630813) (lf 630813)) (node (lf 3293463) (lf 1130514567882424352) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 1035953267681312868) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 8634103141776224976940) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808365639) (lf 8456405068) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 138001863196740) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 82472499068936) (lf 548875)) (node (lf 87046201075363972919820304) (lf 8855139800492854706200) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734143692867) (lf 1008905279020417076) (lf 46734143692867) (lf 46734143692867)) (node (lf 16712081609) (lf 123153758814284) (lf 16712081609) (lf 16712081609))) (node (node (lf 1155211) (lf 702645114081869848) (lf 7674584206371291693076) (lf 1155211)) (node (lf 1368229) (lf 83571340050456) (lf 1368229) (lf 1368229)) (node (lf 44535388921925) (lf 8855301946572114755638) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 131949851967578) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 98961684070411) (lf 130852622024736) (lf 12013707411)) (node (lf 1369129474381414416) (lf 85767544586268) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1531270608053633044) (lf 117653516222522) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 16845537300) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805780631) (lf 125351037075467) (lf 7453367415764194721854) (lf 10805780631)) (node (lf 1107989974220062870) (lf 8633895976193365557292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14967029966) (lf 1026926276613275712) (lf 14967029966) (lf 14967029966)) (node (lf 3227943) (lf 1130514568285077542) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3359079) (lf 7231979435594699227144) (lf 1597587)) (node (lf 2617548835) (lf 810731500911099928) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 963869282075770932) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411765419) (lf 1080981565829988436) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 774704907479523466) (lf 1080947482781679640) (lf 7674728321559367811092) (lf 774704907479523466)) (node (lf 10994736881380117200906) (lf 83571340165144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6375989319) (lf 963870381587464246) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 8855491124144743727206) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 1008906381149601846) (lf 93469628776486) (lf 46732801155093)) (node (lf 132503030833297) (lf 900805695837372444) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950551) (lf 1026943867054456890) (lf 16711950551) (lf 16711950551)) (node (lf 3547567) (lf 1130507970141470742) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 123154631229524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 900814488574951468) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1026930672914825288) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 1130507971886301232) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 720652910891106316) (lf 11074084997)) (node (lf 55528894341157) (lf 8855256894083166552088) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 98964502904884) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 1117018059967332436) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695919) (lf 85767544340491) (lf 114359276273686) (lf 1695919)) (node (lf 97318390292621) (lf 7084324429206577840156) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 8634085132875273601078) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 1130496974085505032) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 136348502523962) (lf 122057199960106) (lf 810731505810817156)) (node (lf 12148170915) (lf 1080949679992766492) (lf 12148170915) (lf 12148170915)) (node (lf 6107586587) (lf 900825487046672448) (lf 6107586587) (lf 6107586587)) (node (lf 3244303) (lf 137999044624410) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 123154631229530) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1080958476085788716) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1035937873914544200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375425) (lf 16443375696) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3187075) (lf 130851279847436) (lf 1368199)) (node (lf 125906229436549) (lf 8855301930079440338968) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 100061598400566) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1035945570495938646) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940557) (lf 94564040146951) (lf 111061009776666) (lf 14026940557)) (node (lf 11879702699) (lf 8486313007608072929308) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 1026926274868150330) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056381) (lf 1130496974353940492) (lf 2056381) (lf 2056381))) (node (node (lf 7896026202252887867526) (lf 1026930675263766600) (lf 130854635290686) (lf 7896026202252887867526)) (node (lf 1098977826827436180) (lf 8855464061865049227292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701915) (lf 1080969471202066496) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 1130494776941264932) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 125353386295396) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1035922480751755308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400238163494748198) (lf 1035945568885194828) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490121) (lf 138002265882694) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 7453205256490795139080) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 6715389545532692463640) (lf 123705863938201) (lf 123705863938201)) (node (lf 46734412161093) (lf 98964502691892) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117024664420122824) (lf 125352782102604) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1155085) (lf 83571943882776) (lf 93468420816916) (lf 1155085)) (node (lf 11879620745) (lf 1035911484024717336) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 900819986669961270) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 1035951068054077536) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 1035926879402246196) (lf 93469494558756) (lf 14161207443)) (node (lf 1369155863667154960) (lf 1080949679992553500) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 52232641372183) (lf 126450682986554) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 1130514567077117972) (lf 3195139) (lf 3195139))) (node (node (lf 10268876937) (lf 128649974611979) (lf 7674755366246876266558) (lf 10268876937)) (node (lf 1414164371814629418) (lf 94563637608492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 1116998269160849472) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 1130500274902138922) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3539303) (lf 81373255860236) (lf 872488965)) (node (lf 2886000675) (lf 8412526029114077249560) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 1035926877187440692) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224435015574619766954) (lf 126450683035732) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 647185) (lf 810733703893778460) (lf 999880487445512212) (lf 647185)) (node (lf 8633859947400709554314) (lf 8855464059666025971736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 1035927976699134006) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 1080990362862747750) (lf 2040053) (lf 2040053))) (node (node (lf 83418980732527781374738436) (lf 1035927978913873974) (lf 107763280150566) (lf 83418980732527781374738436)) (node (lf 8855301943827497320592) (lf 1026906483658948636) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950537) (lf 1035953265466703930) (lf 16711950537) (lf 16711950537)) (node (lf 3227913) (lf 1130517865746268182) (lf 3227913) (lf 3227913))) (node (node (lf 10403070090) (lf 126452897726548) (lf 10403070090) (lf 10403070090)) (node (lf 69823350956087) (lf 963864884029259820) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 963880277460566088) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 1103496269726875696) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 7453223273088327909388) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 83567984459800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477220814650114056) (lf 1116991671688183860) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438324327) (lf 1117019159478976596) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 1080949679992307723) (lf 999881586957139990) (lf 2214731789)) (node (lf 130303739125901) (lf 8412490002516081475612) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843385361) (lf 8855464076158700388406) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781975) (lf 1130507969201946632) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830433718291) (lf 105558217064459) (lf 107763951239216) (lf 47830433718291)) (node (lf 819754100241744018) (lf 8412679153700431380508) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 745557) (lf 1008911876090331200) (lf 745557) (lf 745557)) (node (lf 3178773) (lf 1130534358689366042) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638229) (lf 136348770959450) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441187619047604256) (lf 1026915279752085548) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 117653516222540) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522881) (lf 16443621486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 82473304375316) (lf 9740205138888510980100)) (node (lf 1324087979878400006) (lf 900803494398197784) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 58829979639883) (lf 1053942375476838454) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1035951066443415642) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 1080958477629521964) (lf 7674755346455666966554) (lf 11879587985)) (node (lf 11745452199) (lf 7084369465202851627036) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 109956263641146) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 1130507969470382092) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768341) (lf 109960223506504) (lf 122058944790596) (lf 18143619768341)) (node (lf 34638307581975) (lf 8855491083462813499420) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 8634040102376557953088) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 1130507971080994852) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 1080992560946429963) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 819754092120686644) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 123151745499212) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342667) (lf 1130517869235929162) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 96766150443016) (lf 1335429)) (node (lf 106113677861009) (lf 7895981166252251250712) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042021381) (lf 8412580087702768582708) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098538) (lf 126452293746764) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 83567984181259) (lf 107762072190996) (lf 81000834017446539126980612)) (node (lf 96768164659336) (lf 83571340115992) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 100061598548022) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 1080987064327864416) (lf 2007219) (lf 2007219))) (node (node (lf 15944596496403) (lf 864791188308672523) (lf 107763145932836) (lf 15944596496403)) (node (lf 132503030849709) (lf 864776898818342940) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248573974) (lf 117653784674362) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260675) (lf 1130488178931875862) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 136347495530507) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559221) (lf 1053936877918699564) (lf 12953559221) (lf 12953559221)) (node (lf 15101321377) (lf 1008916274136842312) (lf 15101321377) (lf 15101321377)) (node (lf 3391789) (lf 1130511270018580522) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 82472767504396) (lf 1409392645)) (node (lf 12013838499) (lf 810731504266543128) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 963869282075836468) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726061) (lf 8456454228) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 85771235573788) (lf 7453223278585886048278) (lf 1187979)) (node (lf 1417261) (lf 9150620972045170425880) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 963870381855916086) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 1117024657439916144) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626131) (lf 5637619723) (lf 122056931524646) (lf 99516339626131)) (node (lf 3557187619) (lf 1116978477548535836) (lf 3557187619) (lf 3557187619)) (node (lf 123159665246360) (lf 1080990361923141690) (lf 123159665246360) (lf 123159665246360)) (node (lf 3178765) (lf 1130493676758532122) (lf 3178765) (lf 3178765))) (node (node (lf 2214830107) (lf 136348502523988) (lf 2214830107) (lf 2214830107)) (node (lf 11732417495893935570974) (lf 1035922479140929580) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15772459235) (lf 1026930672914874440) (lf 15772459235) (lf 15772459235)) (node (lf 3440955) (lf 16443228222) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 96766418878476) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 1026904284635545624) (lf 15369281699) (lf 15369281699)) (node (lf 114912455598217) (lf 1035926878798266420) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143666995278) (lf 1117024657037197396) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3288473609) (lf 819749693805658119) (lf 7453205266386399789082) (lf 3288473609)) (node (lf 103915460010125) (lf 6715425576528734748700) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 1053942376819408950) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 25233924214) (lf 1130525561388253192) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517438318590189256710) (lf 109960223096904) (lf 122057602613296) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 1116978477548650524) (lf 169328347856916) (lf 169328347856916)) (node (lf 794701) (lf 1080969471202000960) (lf 794701) (lf 794701)) (node (lf 3162391) (lf 16442982432) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413228692) (lf 1035951068658057312) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421857) (lf 94566456442924) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 126450682986572) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 1130514569895690302) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10268778629) (lf 3506559) (lf 7010456383720266088468) (lf 10268778629)) (node (lf 11745419427) (lf 963853888912982040) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855918090) (lf 7379562420672666271798) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723467824) (lf 1053967664244621402) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1543675923) (lf 94567329153068) (lf 7674593220167616217120) (lf 1543675923)) (node (lf 16040452263) (lf 7896026204447548293148) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 5637767226) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 1130525561656688652) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527685140) (lf 9328820300) (lf 14898937926) (lf 1261025489527685140)) (node (lf 105015642841255) (lf 7084360466799689891884) (lf 105015642841255) (lf 105015642841255)) (node (lf 105784551419033653416149022) (lf 1035933474257322048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 1130525563267301412) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293663) (lf 702645108646051864) (lf 53330676293663) (lf 53330676293663)) (node (lf 97322144410151951708749891) (lf 819754094268170292) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16712081639) (lf 131948912263244) (lf 16712081639) (lf 16712081639)) (node (lf 3260753) (lf 1130534362313244752) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p39591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7a971d28925163d0c7d08fa51d9e12c433c8e871a7e06a4970c0bd0e961d3c38a871d0e661f94949d29300ed4b7e42f87e4a5bb0be47cd52d1a4520f241e683cf06ea0c5c3d087150e961e2c05e827b25a14b6e16a82b8a5b3112c23492cea5ab1e4c40f87e8a59f022c96986a10d5217dc37686eb0d1a4b3c96a8fe90f161e3c38a871d0f421d3c96b86791fe23d4c7fe84b103e602f296bc6e91d5e34fc1528312a5ab022c3748f911e823e4c253867903e63abc69f80bd054a1d4c94c8312a5a7019c0348f8ca59f022c37492cf094e19e47578e871a7e0a9418987a10e2a1d2c3c580bd1fd24b460d48f40a59f3e447f88fe909621e4c39187e90886111c1fe85111fee4b3625d858ea59709e405bc22d057902ce05980b71f123fa611b8278816f039c07180b701661e4c39187e91f92112c22183f708d23da48e48fe8a5930ff422152c785564b1615f80aca587023c3748488a5830a9469f52bf8dde1bac35686a1071a0fcc1e352bd87fa145c22452bb805a0af295cc0670dd209dc915822d1f2e0be415e52b7a4d23d7295ac21d0b154abe0288084a50b03e4931c5a704552fb62cf858a91eb3f6417e928524be4ad447a83c9079a0e0c1438fad0dd61bbc1f983cf016a022c0378ef5058623c418787a10f461c5438c87950e822fb48da80f9252e034492681cb096a06e404d8007007e0aac30d8f1697db1bb4375868d11fe19e479b81ef051e3d4c7be924d03724aba47fc6e917da4adc5f848f59fb24ad4942925f05fa01bc93183c9079a0e0c1438fad1dea0f3c1619291093e129c25988f101a203e4111858b1ff923c637488ff11ea195c47852b78cae2fd2931c2fd24c54a4604582c301b24a4295ad28524be48b47cd52b381fa041c9088f42a56301cc002815c862b0c5405e52af81b20104956c09b061e4aae3a092a990e21e8a953c095096a0342952d2a101794a7694e80bca547217c3b152a18ec64a7e42f874ea53b1d4494dd1d702b94a161479284862b1d4c18a92998e461ea294bd2951eaa07dc78f529583de07cc79c52938012110a948d22700ca4a3e0348f32a51b186c79a528b8112022c7a1528981ce037c76e5287811e02b2942c2fd011e49e403786ef0dda1bac17283c9079a0f3c1c1921507e6034493492851e5a3eb47a481ef0112127c0478065244e037c91b8ed4a50b3eb4941d2831ee9486e04781d524354a0e1608f9aa50321bc3af527f80e602f4910d2210e6549f628b8164a4f721143b952158dde1bac0759214a4f31ba412182bca4ef0dd41e79266a4eb0c941e4527380ce02f4913874f079e1c741e3878f06ea09da938d22b079e49be1ba83c6a4db023c0555241a4821e2a935c1ef02b949a60e6924ca4cf0c3c8f08276a4cb21bc3c552638dde1bac90a526190e21dba92fc6ef0dda1ba417482ed01260be411e82bca4bb21bc3f0525b835a02f492cc76f24af21c43a6525585e6494e1f083c8a4a31de4106524f879203441e7849f041602f49108778a49b02440d9521da43a06f40478f00a42f1ab4350806d00de0e3490b524b8e2a1ccc0395249821605aa923c765108a1e42922c15d00e6490e3af924190de1cca91fc20b026a1dec91ec8710eb148ee02591d2a47321dc429522d8dd2024c9165237809602b291ac767046e09dc919c7230f2548c610e85ac907721cc41d522f8f2602f43918752a45b0be415c5229812248a205cc0b9245708dc13b5229822606da913c30f244b02f4911c7a1244321bc3a5521f85320fca90ec1b9037606f478e8f012437014c0545219895e3fd290bc0cb0799213e06183cc8e571cac427521587e60f22909c26b23cd484604881b6a3531afc8d447b986020f22397c72f0f7147d68fa87ba8e5b1cb4435520fa3f61cc63988874a41b059c1c6520b8d821b7a904c6bf0e09204640887baa40f0cf4902c6e306be480e43187af90e61eba900c6bb24011ca643287290fa60f4a398c73110c21b8a28cc6cd08721462900c34d06d947fe35f86e2a3fb090401947cf8e621f3a8fdc6cb0e0947e61ea837b0f9e1ede43b87b6a3ef21d48fac8770f5947ce19d835ea3e3056c1bd4be197c2157c5de485790ae1a5a3b5c72d0ed5204643b88608f6321dc408433590ce1ec2191c335064603428f7c02d005e173a8f6c2f9056913ce186820507b513a627480c509e547ae36583b706f147a600e802f08510b4e11e82d30569479e35d839f06d547960c3810b0291478e18991e18f16477e43787a0a3bb0e8437e51db80d603c40c98084a3b31f9c8ebc8450ec9475606480cd0065090611f82410d69474e03580f9033247462348084a39f03c40c68224a39b12fc06845078222141a26ec4a109b9472e078818d044d4726078806b0332118c04251c7a36a46da8e2c1950a8d470e085814aa3831ba46a251bf81ee0cda8dec7e1237721bc3fc51b985ea19ca2d5c5ab0df916862d086fca36f3b6c2a98ede84df0254200826ea36b168c25b858aa36701ac07a845f010909be25a848684c3140c28286b30d3a0dac1378261006546c61d186fca35f090c15a51ad8dc21754412c86309cf21cc41244e189c2139c06851ab8d7e17dc32491a98dc21c0c43091a790ee21d28d2c6c30dc5468e36286e2a3430c2433f519f86860ebc1cb519d84860bdc14442c986120b228cdc43908a9) (ReplayFast.packedGroup 6 0xe403952ef83de07dc7a08f93256b4ad492652ed8d5a1a841c683cc816723d47ec80b31f924bae2f48f88a5cf3e3c2f48feea5cb21c43a05225a44a0c4a96bc0e701b23e449618eeca5a323d47c4529f846e019c3748e8b1a864a7c0d48715017a1e843a783170e3a0f3c3c783c725830dd491552af9e8217a47a74579811e15e294fc74b0f2a02f40d482aea473469c41151e38d2e48e441151c78bd23e82759c0ef16e301540544b5d8116019c11b8fe905561e3456cc8710f2d23fe94f878e91e308741f94843811e01542bcc0ef01590a9e0338fe8816748a47ec8fad11ea1bb437586a90d4217dc5ae88f1011e02cc15f82c10af20a9c34680ef2586210c30d8ad91ef5210e97892d30dd23a1432f88430e3a1e3c7f48f410aa23e3a2bcc2c1057e022c96986ef0dd61ba433c92f506120c2c1528d911d663a1447f865501de2dc405e81a90af23d545f7d1b507e52dc604792d30e9e1c743c78fe91ede2b6602a80ac91ff022c9698f911fe23d4c7f484b125de1e3a153c6e925823aba059c8f116ba022c47a92d30d421aa42fb92291fb23eb437686eb01663d0411b8fe90f161e3438a87190f421e5c155861b1ea24b0c3468f5301ce19e496b40b38dde1bb45ae82a1054e0b94478808b016623d496986a10d5217dc7ec8fad0dd623fc3468ad916e22fbc33c92f51f223fc411b8fe909620a6c3c692890e3249cc3cb81a905563ade3268e8897df023c91486e925e63abc7438d3f1d6e029496e865b2512122406792d096e3022c7fb92f11f1e039c33c823724e63a1c0d48d3e91ff1bbc3768b5d05420a9c17288f1011602cc47a92d30d421aa42fb92291fb23eb407792c325e22dc456c8f8f046e3fa43c687190f2e0aac1548bef25e64b7447f4bef8c9a3a2414d81a91db6037c9394ad98dd22b625b8c6ef0dda0a8417286e90cee0a6c47f8ad98c36154474248ff9f1e3b6c7f480df23c50a9e4788b5d011602cc47a86a10d5217dc9148fad1fb21bb437586e917b22e745f58bef11fe0a9c30d865b0d1a03bc9618f8f1ea206a40d2927315b2038c06f92dd238e3d9a478cb5d011623d496986a10d5217dc9148fd91f5a1bbc92f92af03c24b9497382c301b22dc406788f0a5cf022c7768ee71dd23fa407181e7245d23c637488f117b22e745f58ad90c3606942448f50a5cb1ba424f92f1259f025424452af81663eb47ec92cf255e129c25984b11fe246d47f952cfa452034c07380df01b23bf476092dd0b4e472a957d25f16ba022c47a92d30d421aa42fb92291fb23eb496780c3018a0f245b882230586162c95752cfa4be2d7405988f50d421aa42fb92291f5a3f6437686eb25ca1a3496788ff05863be47738efd0cf2114497992dd1d8123fe3748beb17de193447f52e581164b4c91491b5255e0b0c9838b70a55f022c7768ee71dfe4bac7f44b718dd22f645ce8beb17de19349684b5d91ea4b4c35086a90bee48a47ec8fad255e4b947c18f431f423b3c25880df25ce3bbc01b92c908a2113c7d28f9f04de3e8c5ae80f9236a4c1c9768fa70aa6274a5aeceef1e864a2c37786e903c23d6c0de930516e211d45ae5307a45201b4377818f0b4e08ac11383c32492078a982c1e7037a02f404e92fb8e9621bc39f52e7a5f64abc47a92e51d9e3e8404792e708a2113c7d28f9f01de4c0e02b80aca5f74abc47a92e51d9e3e8405986ef0dda497c172826725ce015422784311f3d4b96374809305f20ae4972925ea55f02cc03686ef0dd61ba4957809305f20ae415e83c924be007c0748085031a0fca957c0b311ea4b4c35086a90bee48a47ec8fad0dde1bb49458f831e863e8425892af01ea4b7497d829b05ca3dc411782790f161c543d092ff1dde4c0606c82c706254bfe047804b01514bee37786ed0dd20a6c1728f71045e09e43c7871d0e9e4bd497d8b7125fb19345ba52fb833e069405e830b17b14bd63748d410c9a34f2979ce871a7e06945b952dd80da1bbc96e8085031a06240ef52dd8dde4b66025804d03c54abe7ec8fa1096248a494580b311ea4b4c35086a90bee01b47d686ed0dd61a347d280e70cf23a1c69f8dcd25a211340618f9f03224aba059c8f525a61a8435485f724523f647d686ed0dd6112c979925f245a4a2c0598eef1f063e8406c84b125923b3c234868d1f4a19e47438d3f25ba4b42964c037252601dc13c8733002a1c543f08442816748a4979925f245a4a2c22588f50d421aa42fb8fd91f5a1ba497a80b325b24b2497cc09525ef12d424440b381be0364760808101654bd696780e701b23bf2979c44b11ea1a8435485f724523eb47ec846d25ca4a2c97392f325124b3a979d2c9258712d496152c98dd24bc496480e301be3b247638edb238e186c74252f1895a12c47f752c9a5a61ba49648f8d1e9e3fbc7f4861b0f1e34f474292ef8e3a06a497452c9a5de3fa43c992930e463b6c3f492c8a5df1ba47a08f8f0c360ff469e8e85088606a4393c7eb017a1c9c3aa52938f161e4c38a87230e661fa494952e791ea4b9404792d30d421aa42fb92291fb23eb47c18fa11d9e12c406f92e701de4bb406792c31f460ff422187e10fd21c5439187330f2601dc0038278a5db48a47a1928b00da0f340688375096e09ec7d392eb8f1e07cc38e92e98e9e02f2973c6ed0dd61a3497152e5811e1ba417c82b905aa)) (q (ReplayFast.packedGroup 6 0x21fe40a882110fd202643988088f9f0cf41af431197e20c447a48fc124521bbc37587cf12961ab4350838a8f9f1ab4350838b079e1ba43e793432381252e1f5894a99931e548ef830e92971ba43e78cf28e33019c374922b04ee02dc7a14311a6560f245f8894b19923d141888f4100ce1ea492f808f01664cac37483cf242e48541e680d106ea12f425c8f511ea602340738719061e3d0c3d282bd10be08b43c7827686231ea492f808f265649e41884cc9a6561ab435086e9012248a499d9211005a0e3415e83111f592fc64a586ad0d421ba4664932b24ea4d04914933b07920e341928333050e2fc4336932917d54d064a5927519924cac3749341064a0ccc9168bf11e860a4c3748f4116ba17949a353419296332499ad32b079149d6664932b0dd249d45f94cc999921ab435093411e964d1419293350f9d4d169a08f4b19921ab435086e917e60ef499a8b8e8f9f1ba43e783af077a36523e7c6e919be0ecc64647bb87a61f3c3dd5341a452332435686a10dd20e2c9a0832517e64d145c753418d5a1a841c58cc90dd24d046468d95268b0ef47e053418d5a1a841c58cc90dd23f041d983af19bd332635686a10dd247045cf8325063633cc1e48f4924520e2c9a2494b8d5a1a843748cc923824d044a5932b1e9248a499d83c9071a0ccc1438d431a7a4d1e336932892974d04664894b1e914d0e1db8c769a670a2c1c4494ba3821ab435086e924520e2c63b894b268633ca4a5c6e91296253469491c10dde1bac1f6832106660cc46a181b301a20874699856f1faa12dc7e884d11a114d066649341268e3d229a4d20306b94d1e91491c10dde1ab435086eb0dd20fac1c58cf3268b31dc9a1c3b71f814d067a482bf245a4c9c7d64cc9857e1ab43508cc9245a3d24914933b264e0e341498fac999333247e0533f867a0d7299ed2711fbd4ce604886e926714cee99583cca6730aec99bc02d242133266648f48a66b0a4c1c44cc9875a1ba466483bd075e36543748e8d01221bbc37583ed036608742aa8e9a999348a41d6933507663322667c6bf260d332691480910dde1ab435086eb0dd20e2c6648c8d07da06cc10e8555199d4cd635686a10dd20e2c66f53338b6246b2998d32307e54cb6048932ca65f024401b80391dee3c44996c10d039e06d2995c30105e602ca994c6511fb14c9e91486ef0d5a1a84375830501660c041e683c9071a0fcc934828f257d4c961a183bd07314c8e075921a9dc705ec0bc8f0524d23b8a990c6e9060212e4959c6810ce121d643b887524114a263ac88710e6948de7a1861b1ea146de8db8ec69ee3041c38a47a9860a02cc18083cd245a0c4418280b30602485c37786ad0d421bac1ba838d07920f3c1f987a901a6036407388f9019212e494492371df923e637493188f7312e406847a9a5a648a418787a510be1e3c3d487b924563e223dcd2d31f0609dc117829b1ee11ea618787a510be1e3c39b92d325161ba43d4827b245609dc2f28ecf1f42001c33680770d0211447d247a9861e1ea440f880125a61ba47a08f8d1d9a1ee433b8671093e12fc91381f31f251ee63dc8f9101f21a0425c88f901a11ee62518451244a137c0f985911f260c6625f858a86230c1405983010dd21ee41e783cd06ea0a1c1c1866d0cea19dc34084bf051e0a54944831106321e9442f871b0ec64c8493ec0651f4e3e8495981f724f94c8603283010dd219d425f84bd01160c5494b81f724223fcc76f8f7f1ff203f4118803b07fa005a188d28906223cdc79987a51e463b14228806910be00ec39b8076a63f49c47f7531d81d24bfa98dc10d24214c6633a86030ce10c56374866d0cea19dc24f8314a62f3d9c0f48f34a62b03c411252d1a5a23c7c0f38f20a6273d6c0f381e91e8648a4793529ba536197603387510f2202f432e827ca6230aac987c0bd24ae1e5a982c86f0f294afe95f93051ddd49ce04982f90dd20ae415e82bf045a49ca8e3c0672456471c13d530d91fe48aa984c85f0f1d4bce7938f091d9e4bbe0bc815ca5af037c06c8ec0a57f0b1c1618f70a53f1df4948c85f0e6d3cc603392f28e3b186c7c7471580ca02f49508164816723d47ec8fad01664a7c38e87151f1d1c8e28885170b1e3e4a38acf8d09623c9403292d70d5a1a841c692bf078e4bb41e780cf05f24bbc7c1929101163bb405e92c30e963e4438a86790f420c5a38ec0b31fb23eb447a86e90d5a1a840339217071a4afc1e3884f25da031c06782f926121234010802f07ea1004908871d1e663cc479384b10bd23fa43c987230fd2110c225844f1d8a0664042471da5160f3c0338f9b1f923d2411b84b10bd207bc13c92910f1e3bd438e92c30e9e3f44985c0e701794c2694f8fcca4e31ba49674719846e019c15587950f2e1c5438c87a10f1a49c41875307a4061b82968c1e903de3cf295ac79725520c4a94fc0b31e5a23d405992bf25da033c35086ad071a0f1c94f81ef03ee3d2495a8fd4a53f23d405992bf25da0be406386a10d5a0e341e383cf109e4b447ec84ad011a3eb47cd92911dea49a47a48107253e46d47ea8553260e037c91d8ed4a60f08dc0339273017a0afc160874d1eea1c6402a876f015206e40d6529f9fb223d405992ed05f23e6c30d92d1095a02347d686ed0dd61a347e880e70cf24a7a982c2c11dd5476e02691daa5e7) (q (ReplayFast.packedGroup 6 0x166c2c552db8126018c374844100ee144401b803b0b1e3c047c080cf25b54e463a7885f0f1e1d2c43787331f52024c9948f9500c61ba49c882ef045e4e5c15e827702ea0094016837506ee05ac79d52cb8dd212fc965943985fe4912965d435259550de1bb8766a86b50cc7f78fa109424acc7f854338952128c7d192b31fed4b2e25f81f10112018c37480bd0e9e217c3f2878f28663e8496582fb27254b2e03186e91f1a3e8404982fb259550ce25f858f0a22162c03186e9285e0ff422484410bca114433a82fb2863166c7d2542f9f464acc9f6542d897e4f9e3749372a5ef041c1bb8714a5c3152c7ea4feb8bd248ba4a4cfeb011207c41c989489fd7035407093e6929340047f586e91fe612c404a89491f764b846a192f71ff9350e37586ed0dd2130c33c868d1a8e195c6a149499fd640047f984b100c602f43a5886f0e661d3c42f87e50f1e0a4c8008ff30962018c35486a11f2617dc11b85e904fa2524221844706ea0ddc00485111e7201d4a15c17502e13fae7f9844f08a23fac1378ffca85317dca13c5e91a794dd61779374a84b0abc00881aa88e7505c04d84730347068c00b541da83a19e43309423812a018c37484512832192ca115419812a1ba4a0c542389be15b4a0d5419a8325022a10d3f524aa3da2a0fc37507994fd604a86e9096a03ec9fa848ca83b018c22880950dd215dca0dc44128330fd424553c580c63fd49e28feca82f00dc04f54158bd24b829ffc0dd01be4ffc7b3541380c648aaa08d2910f31503e25e9270a81b152c2a88ff8a3c30c5c8f0922aa80f128403183fd280d502e37486750bca1284070808900c602f43a6874f10e2217c3b787970fca4efc7f9940980c6501e2288442a80b48ac3c5929327ef21bc2f287a127ee19b2981c2bf2605500e03186e9057a08f49ee8f7e9de3037c06a8ef0a8031fe426d4323a42e0c8a9ffd2551f694ff625c88f8a7e31ba404982bd004a1bbc37686e901260ae415e80d1047a4fc29fdc44100ea4fe6288817502d94fde33b8316a7eb009c06853f3a59e3f7a9f8c0ef05d94fbe04986e905f60af401884bd09194fb603186e91f463fdc04982fb01c24fb2959c4b90dd20bec95953ed857a114411e8f7b27bb02f401d93dc8d0b1ba43388fb30d0a3fc29f5c5a709d54fa680085171e754f9e77f92c31ff93f9679d8fe5020e4f961c981b0a43b3db47f2921d07260afc0d8801105514f8e79c85531e694f8642f871aa78f12349e384011fb549d694593e11a5a06c40839274a7c34df41c98f271f4e1bfc28b8582a7bf02f49eec74b10de1ccc03b53db9eb606ec78453d988a205e403a53d782f2057a9eac06302f6057a9e4c06327914f4e031803500ed4f4628b8f34a79f0c4491b8f56a79b3bec78085532797186c24053c9817a4f1e3a5886f0e66018c9e2c03d089e01da9e1c75501794db62cb936ca7834a443fe53bf8726004c00a81b108f20aba970c06325c14ef62ad81aaa777145c38a534d82f64d329dcc17b26b54bc69788ff509523fea9dbc74b0179488e91180bca76b08dc9175223a4460c5a9d9c45109bd4ec61c98d22a75f0ca415c53ad9f3a3e8c37f85531d114eae2f48fe8a45f48bc13c53718dd24dc29d3d3a704f54ea630d8f9ca74f478418b485590e6215434b53a5846e0e4c15f82a8999b33346c2c3af076e34b2643cc871b0a0ef4676539780c64e5a9d1c393077d4e8694887a4a73f166c7f0539d81ba4e6e031807aa73314442c88588a72f00ec039539582f603743b353938bca19d29c8cfa926ca3e024e3c6a10dd61aac0458087011a3d6c7778fa31f424b0c28b852b0b5a3e942cb89c6a71f018c93f524b80c6492a996c03700723bb49968f06a71b0f4418b52b18b2e137a922c5f50ce91d9e0318767103e1e4c13b8011000e49123b3c0630e761d9c95852198966486247fc8ff04f54e2e3418f6c999b33341d98c6e8f9321143e4524ba4961d2a9c4cfaf06ee3ca23c8c1e9249a1bbc04881b7021a07ec0f280ed01fa06e411b808b02ba1d7c3b2886f108a1de43a88791041a02f413e8591012206dc011849f0cb203442c582f5243240029c3c2f307994e1608381ef01160e4c1bb81ab26b64a8c3b85257802e02f492b8716a707207c3ce538182164dfa9bed37d1ead4d9611e9364a6ff01b4293816ca6fb0e4c7d447cb83e202243e5537b85de3e0a9bcc46108514dde3e687eaa6eb023c37482cf05714dce17a93718d0619c23e5c3bf03561f2c40f8774a5f74bec05e536f8e9a02f292cc393017a49640d551bb817a46ec26c536d817a137c8ddd1bb0e954dae7cb83931f5d4da60499328a6cf4cec1ed53658dd2024c16682baa6c74a7c105535f80c603549af536182f23c3a9afc09b00ea4d769488742a6b7041c0ae535987260aa29abc2f307914d5604582a8a6a7484408681e4a6a30ecc1e9534f85de0af2994c6e926511ef643987bca69b018c06e81e904160574951877ca69721143cd41b38dde02440d99211021a079404b92291dc63c0c0be8f20a68f200c3e68748a68b026c9a1c79d103e1d1a5b8c08f01da0b645b85341a4aa3d1299dc8650fa54ca612182f7057949e640f8720a4eb3ce437f8f3aa44302f49108074a42b1a14338472d8e5a2032432c86710c9477e3a980bca3833d2c9148f2e97e33cb44a5d2291e91) (ReplayFast.packedGroup 6 0x3f6425892e10b1e1444044806308a24bac24294690bd23e2c92a80bd03ce3d62a34c06303464b842c785110b1616449f38fd908a24bac24284b10d421aa42fb808928d251b625892f528d7111c8de84de890b12c4374874f10be1f94220844707ea121497352eb88a2068c9f38fd909621a8435485f725c2162c2c8858f0a22022403183fd08821f843f2886f10be1fe43a784df09b211d49759469835202f2975c6770dd23514328944883473f2497084b71fa20c0c97084bf09764bac0d188f50aa23f7a9d9c74f10be1f943a5886f0ff2114403183fd280e11042f485111f0a162433c93b2a5d70a4c0d1d2e1034612eca348fcd25c212fc35086a90bee3f64374861b25d634f2a34c30325c212fc7ec81a30976127c067808900c606a405e874f10be1f943c78f89046e17a4a03827d283e3f7a0d1d2e1097e0c0c0d1946926d223d47ce5469a5c212fc25b86eb0dda068c34684511fb212ec24f80cf0192067435486a10dd217dc97182b9057e51140d49449289717a46a18f84a8934bd469f54458112018ca248fb50cf24892971c06300e23e5c7c185e925c5068e0d18ee9a6d23e6a0d1c30325c212fc7ec84bb093e033c064808900c61aa435085f7289651aca3481a326ea3e747c19255288a4c4c39341a386063bdc0d1925503ce3ba2a34c49328d151ae3748fa325ce3f7c15c92f507920cb469f54698dd2519e6848d0d0cae341aa25d2e1093e02240d481a5289650ac0d193751f35068e97084bf1fb212ec24f81a31ddd512e97084bf1fb212ec24f81a31f4550ae01b83fd092602743a1874110be21c43f287fb27310c0e970830301ba0384a15944aa8cb0ddc30d8c76a8c712dc7f8542ba5c20c0c06e80d501c2518404780df1eba51741c980d30dd250aca31848928bd518e03782f101a150ae97084bb2855518677e91b51dd1517e35486a10dd24f9c2fb945f236a3d9c7b68f590c36509aa2fcff71ffe186ca144f5d9eba46d47dc545da8b646d47ad93751dd1516e77e93751f4951367d493751e0150ae18180e125c212dc2a88ff6a8531aa435086e928523e42181d2e10dd25144181447188a61362181d2e106064ef47f7942b06060e4c374847108ee34229dec49f0b1612a425193bc86070c0ca2654398dd250e297bc1f101124bda9b9c4bf1fe90c0ea15808903e2018c05e874f10be1f943a6887107264b842a883030b1e162c288945926e61102a2cc451277b166c7fb53738ede022400993bc860702240f88063017a0c0c2a893730e9621bc3fc92e1096e3fdc22882931f6a19e42ac84daa76b018c0048076a767164426f5373860650ac04481f100c615447c7894da5ce4ed2181d2e10dd20c0c4a68ffb097e50e24a6d42b011207c403180bd0e9e217c3f2874d10e21e5c3b792e1277e253406782ff0b1e162c288844108a25152181d3731f9a50ac04481f100c602f43a7885f0fca1d3443887970ede1d2c43787f90f420e4c15083ad25c21ba49df945928a6515c2c7858b0606144422485e50cd619dc2cd8fb90b3e4e347b45373811207c403180bd0e9621bc3fc92e10dd24dcc178894d1ff612fc33893fd0b1619dc7fb859127652536a15808903e2018c05e874f10be1f943a688710f2e1dbc3a5886f0ff21ccc1c992e10dd24efca2b84512732110423a84930a224f4c4a682ad0b1e0afc06284bf015a3c029b9d2e10dd2516c7fd84bf26e5516ea15808903e2018c05e874f10be1f943a688710f2e1dbc3a5886f0ff20e4c97093bf28b2514ca2b858b05ea5152a2cc06308a24e6422084750a220abc2c78237097e3e52a2bc0630dd2514c2c7858b0a2211242f2867528ab166c7ff5453896e12fc7ff539980c61144220939909b150ae97086e92856514604a9440a89f0254374944189761222a15d2e125964bc4a2081f125c2022403180bd0e961d3c437885f0ff21f94a1593691f463e84a18d36900c60ff4a1884b705263e947cb867908a2137c9cc8440a863018c2c7858b0a2211042289430a85751049709447285651362a88fee9ef3024c3a7885f0f1e1d2c43787a10e66018c3748fb3289a0afc15d802d045a08f413b8f7906ea0ddc9cb8f3302ea05aaa26c30f06260f4433c944b9eca46d47f8542b812602240f88063017a1d3c42f878f0fca1d2c43787330dd251247c792e704f209ec1168015000e0dd41bb82bd089201cc79a80cb0a2250aaa24c08900c602f43a7885f0fca0ff42398eeb019e163c2c58511088211447f5c59b1f213bae049874d10e21c5c3a5886f0f021ccc04480630dd20ae415e82bf003e00b4116823d1ede00ec00b807304aa04040ba8359029e3c1a239c3fd0126018c05e874f10be1f9437485e9089214442c780cf057a08b491741a38126022403180bd0dd20bbc9b2937505720af415f822d03463fbc3a688710e2e1d2c437873f0112018c7bc8ef9007611ca0d1c08900c602f43a688710e2e1d2c437873f1dd600ec7bd8f8f1dda0ff40d14f7b80c63faa775c74d10e21c5c3a5886f0e7e02240318f7b1dd60ff401b81a38346026aa23c08903e2018c05e874f10be1f947d18f831f42511603183fd0bd21124a0385111f4a510e25b858ea8834b849658ffb25e23ea40f8808900c602f43a5874f10de217c39987e525b63fd2a1fc5110e294b6e1fe92db08a23ffca1ec4b72877)))) (q (q (ReplayFast.packedGroup 6 0x1f9421e8f8d1f1e3e541fe946d273110f604481f100c602f43a688710fe61e5c3a5886f0e7e12ec06780c903421ba473b845126e63fbc21e847f08f6186c00484449cef02240f88063017a1d3443887f30f2e1d2c43787330d4212fc35485f7097603340d08e771fde10f49da847a9cef02240f88063017a1d3c42f87e50e9a21c43b7874b10de1ccc0d08e77072606c469380fd0026001408385e9088201d49fc8f3a9cef02240f88063017a50549c84303860639dc7ee5479894a3fca73bce77060606849f3942ea8ef03dc068542f8d521a843748ff31fea17dc37f8e891a5a3a344ec864b07263a3c7d093af85de49d29d2c063017a1d2c437873300ee001c91752758dd2024c15c832f01a139de1818e771fb93f9e9e5847b1f3a124c9ba8ef69cef0c0c0d080631cee3be22c1c6ff0b053be606780c903421aa435086e91fe63fd42fb86ff1a5a3a3474483930c963e849d78e8e9cef07c424f80cf0192022437484bd1fde3e3405e874b0e9a21bc438873f0ede1e5c3f9843d08f600249df84459f424dd415c8ef9057e027a21ec0c50192022424784931fce3be49ba80571f424e9405643038342022403186a90d421ba4251845106064f9c2fb843d1fc63e2c7ec81f30bd202f47448e850e961d3c326886f10be1fe43f284df0ae2506a21ec30327ce114425181a10112067403186ad0d421ba40f880bd0e9a1d3c3a8887110be21143b787e5103a506c2888e7701ee10f404a848d004e00bc06882ef088a49d221ec74f10be1f943a688710fe61a8435485f709460684044843d281250bc97385e908f651b69e5849328c33e0c9ba8eeca85f128c0d086a10d5217dc21e874d10e21fcc22880891ff64e4423d8393091e33ec2308fec887b0ff421e8ff91ff61bfc7444e7780c6128c22893e70e9e217c3f2941b0e9a21c43f9876f0e9621bc3fc873303e21a8435485f70dd24ec496784c30dd616b422884a30342022473b940925ce17a42408f931eb2192c95853b189861bac2d681a120023db49c88597276139de0d0808900c6002400983fd087a01d40d68f67040639daa0dc441088e0fd41fe947125ce3fea181c4510946068404480630d521a8437483031fc63e2c0f9941b1fb217dc2f480bd1d123a143a5874f0c9a21bc42f87f90fca137c2b88446a837033c251808900c61ba425e8fdf0e4e3dc4a0352e19dee4dd47ce430388a2128c261808900c607c497084c1017a1d2c3a6874f10de21c442f87330ede1f94a0d8511285e0c0ca308175030e01d4004803928123c742f48f06a8c3033406486e902da517e017848a860703340d08302a85f02240f88063017a1d44422881d0e9a21c43b780cf019206840ce86e924ea4fa4a0182bd0a2e08b47bd8f24a8371d3c42f87e50192114425180630dd2506a9edc6ad0d424e9e1c48170a73f018c3a6874f10e2217c3b787e503461102970c1f10946022403180bd097a033c25186e90e9a1d3c438885f0ede1f940d194091ee31794341866c9a870334181c6ad0d420c0c222c38902e50c0e0f880cf01920224374802d01fa042c15e81b1035a0e4c9ed41a383e20684044801307fa06c41c9942e83434b8418181a101a6037406f80d501c21d547ae946105e649540478f69096e51a20d0c44503424b840d18bef8b16166c7f844859fb20c041e486ef0dd62fba222c1a3090a50e46a188f50889350e18181a325c2163c0d0848528723f64253851101120bc422283cd24aa0dd41c194731ee23cca242d2e10346121422280b30fd7163c35686a105e60f34293838c8f5702f4950815e890b068c9f381a1088a018c374830107920f343388675079e0dd433b85e51f664e9c7c6444583420c0c7ee41a1a5c2068c2c5830303421214222943911ea4e7a222c4850342068c18192e10112018c2228fd909623fac3f2885f0e9e02f40f380b30ea9111697081a30b161fac254844524e25162222c1a3034212143f584a925c2163c28883030dd21114063830109123f7a222c0630dd219c433a86770bca1a047f08fb91a860f2422283cf0f551fae24281a125c2068c2c785110b160c0c03186e9273e0c041e486710cea0f3c33b85e50d02350c7dc84490f571fac18b87cd0f55350e1fa83fd28e23fda3aacfe1236a3d8a242c1a125c2068c2c585910b1e1444181808900c6128c228848528963f6447a8faf0cf2137c3fe880310be1f343f28755088e02f40d48d42a8970bfca2f448588a2128c0d092e10346162c2c8858f0a220c0c044806328ea3f64a2581a9017a4ecc242544b8d421aa42fb944b28d951d622884a300c6517c18082fb1f3a3e2c11b947508820fd41fe94711fbd51d637487e10fd221bc40f87f90f26137c13c86770bca19aa0d0c293034151ce0ce81e725a23d8ca35c3830799517e25186e90ce219d433b92eb8bca51aa0d0c1a306064b84044806327ce3f6425892eb1fd61f9442f874f017a079c0d094291ece3d8ca10c2f3284150a68da92551fc106860d193e71fb212c404492eb00c64b847f587e510be1d3c05e81a10352079c3f0886f0e7e067437786e908de517ca2e8097006e027423a9429162a46d40f04feb8962163c288858b00c63fac1fa83fd28e24b9ca2c8446a8e31ba4a37c095091951a690b80d09fd712c42c785110b16018c22485e91fd54bae18181a327ce) (q (ReplayFast.packedGroup 6 0x1bc0d08089063e12240f8947324aa03dc19180d1011e02544a28fdd1dee3f7c0cf942a8913122405b82f1079a0e0c1ba92551fcd122618f80b7091250e49588fdc97df2fbc7ef52b1a6d206843748ff524e23e841c98d29242f186c7f74489863e02dc9b481a10112018c2289217091202f43a688710fe648747ce8fd91eb24cf290ec74f10be1f943a688710fe61dbc05b93690342022403189490b1e14449388441139e004c9f24949834202248008fa712923d647fc4489816e0bc49b4921d09123f8a90ec45100c6163c2c585110b22512a244c1a10dd23e9ca05839309123fe290bc31f016e4da40d0808900c61ba490b80bd0e9a21c43f9921d1f3a3f647ac8fdf012a4f1a90ec31f016e0bc49b4806f0342067490e80f701a225144ed86ff26f948763a88845103a15ac05b936903424ec437f8d2d0b020e4c2cb8f5aa42f114418f80b705e201bc0d0808900c61ba43388677242e4db47b180f701a2023c04a8ef71fbe124c4c25217816e0bc418f86e90cea1794338867726d201bc0448063242e03dc0688095034602f290bc4510342022403186e926da3d6c05e8393034612264a28488863f02dc178831f075a49541e6947306ea0e0c7f352159e664ee47b24fe78112018c05e874f10be1d8c796935b02f63d827acc3fd27950596220801307fa059479a47eb9a5a348c2b88d1e863f1fac7ee80b726d20c7c3f581a10dd23fd47ac8fa1072634a430d8ff309763fba7acd3690dfe34b41c98fa08fd71fac0f88fc08fd70c7c0d0808900c602f43f5874d10e21fcc7ac8fe31fb212ec7ef83fd1fcd3d6605b831f0112018c05e874d10e21dbc3a5886f0e661fac22881a113a60e4c73dc1b1000a01da4e9d3691f4e12ec4e7c74f10be1f943a5886f0ff24da49c894311f451fae18f8fc10112018c05e84c30ad6130406481a10dd21fac1c98d2d27921bfc7f6840109151fae3a88845103a06849c886ff0b27164c2c0431f816e4da40d0808900c612fc25e8323063e3f747d08fef072602f43a688710ede1e5c3f993b4864707c40f98fe2863f022403180bd08a212f425f80b705e24da4374874b034621bc2f287f90cda19dc26f8fd5097a11447cd8fc1060706849cf83930ae234b20d1c74f10be1f943a688710ede501ca0481a31fbd02de05b8303093e0c7c9f382f31fb212c47f893f525e10c7e24f84a30fd651e2181c0b705e6485c0d086e906060c7c1918f9101f64fd44ec80d11f1e3f6404989d50c363e0a191c3231f9123fe4ec8fd086470c7c18180b705e6485c0d086a90d424f9c7ec85f70bd23f444e980fb01a10c7e18180b705e60f2492a81a10dd61ba426187eb0b5a0c7c7ac8f930b2e39f473c89cf064619c473d864d1fb10c7e92a831f05e60f2437488ff1fb20ccc338430386063f2247fcd7f09860bcc1e6837524aa1bac2d688ff1fa935fe92a8f6091ff022403181a10dd2165c73e8e790cae11fa181c0b724aa0c0c0f38f6086070c0c7ec8f89016e0bcc1e683750112018c2f4847e860712e41818fd088ff23fc05e4303816e495425f831f06063f2218fc1f303ce3daa181cf89097e3f5405b808908a20bcc1e6837500c602f43a5874f10de217c3fc87e50f1e0c0ca04801504f90c0e324925505e61ba42f2866d271619dc95840b7860602dc7f080fb034211fc4ec831f1fb92fbe37480932752275218fcfd91f161aa435086e90bd217dc4e889d31d0a349c74480d10c9a0bbc7438f9d063e0a945ec49d98dd20bd490a447f860602dc7f08f8b03421aa435086e909723f742fb8fd90bd23a14744864d0d163a1a05bc0b7093e4f9c196c49f0dd24b3c97840b7816e0c0c19681f10112018c9f380bd0e9e217c3f2847f1fd62fba23fd4550b150cb60d086a90d421ba406480cf096e12fc25d945328c63e447fb85f70bd23a146938e890c360ecc32694471afe3a1c19682b8816f0c0c0d080b727ce11fc7c98f911f2a1bfc07d8d2d13b2276c068839326f511fe0f8808900c602dc9f3847f017939de7fe8fa701f639da23fc30303421aa435086e90bee50bc23f85e913a23a146938e8907261bfc3268fa7275e3a1a23fc74d10e21e5c3b781f1034202247ff939101f60e4c11b81af03620aa490e8101057e3c740e293231e0102de181847f1df207c40448063017a1d44422881d03421aa435085f7016e3e4c7c88f950b071bfc2c18e890872119c6e140b783e2022403180bd0e9e217c3c780cf0192068437494150bd2349c7448393077a1bfc7d380b704f950560f8808900c602f43a688710fe61e5c3b781a11ffe4e4425a8fcd277f0e4c9dad3bf274f06bc3f0c56708f511fe06780cd03e20c0c0d0808900c61ab435084bd09723fdc7fe8ff107fa02f43a6874f10e2217c3b787e5087a4af42248f370a22350c0c793a6887b1ba47b8430388fe10f47c5830303424ed42c7858b27ce14442c88fd91fba1aa435086e908a211142f485f70fc23a24742886f0c9a1fe426f53b58342022425f84bb1fba3f647ef85e907fa501c7f393998fc64bde43887f2887b10f423fc49f0946129c9f38ff4887b0c0c21e847e9cef024c17780d088ff163c28893e7011207c403180bd0e9e217c3f284451f1a4bdc2938f32888b018c228941a887b07c418181a10112018c25f84bb017a1d2c3a6874f10de21c442f87f90fe6) (ReplayFast.packedGroup 6 0xc8c2c7858b0a221644a3a41a382ca114404480630dd2068c05e874b0e9a1d3c437887110be1ccc3b787e50f1e33ec1c98f8b274a48ac03b807b0bca0dd400481750cea1104065851102b605c4797426f8112018c05b80bd0e9e217c3f2874d10e21dbc3a5886f0e660a840d0936b128606c407e8013000a041c220807527f23ca20d1c26f02ca114404480630dd202f428a93ef05f64e4c0d145158112018c05e874f10be1e3c3a688710ede1d2c43787a10e6606843748f831f3a4e9403b85e5000a001c33581b104ee19dc1d7831684df02dc7d78f9727de0bec96585151f75059626180b703421bac37686e904de4da40b288f50d1a12047f381f106463f647ce84bb0cf23f7c30d8e8a9fcf068405b826f26d2059447a8e7b89861bac376868d090211440448063017a1d2c43787f91fb219e426f855f09b533ee0d0808900c639ea240c6e926d63ef46948d2d06071934695416584de033c25f8165064651ac94a4165897a12fc1379369019e1144031830307920f341e78375070633ec22880b70112018c05e874f10be1f943b181651f3e3f5424093d09f3f3eec28b8f2899f73e9c7d18f2707fa49f428b876926ee1102181c4bd097e031406780c908a2068404480630dd233ec05e874b0e9a068c43788710bca1ccc3fc876f0cda4f4c33b84df09b60c0c7fc8fe309260e4c77f81af0d0b06e405543038e9e217c3f284510342018c1818fdf07fa123c22086851fb533ee25e84bf04de4da406784510342022403186e91f3a3e9c7d183fd017a1d2c3a681a3273e21bc43885e50ff21fcc336847b0cee123c26f8f9f0d0b15c42308dc284df114426180b703421aa435086eb0dda09bc34685f719f607c47ec8f770cf21a147d74f778dd23a3c74586571d0d1a160318f850d0a17a49494cfb816e09bc05980b704de33ec0448063017a1a8435485f709861bac376868d08a23f9c7bb8f931f163e5425d839327664b9ca244fe783423ddc7c588ff1f293dde04493a50bd23f62748cfaf11fe3ef267dc0b70dd2033c064819d098611441378cfb05720af415f80310112018c05e874b0e9e21bc42f87330fca3a44260944525b63fea748c6e9091533ee35086a90bee1bac376868d25c63ea2137c0cf08a202dc03186e9097e09bc0f983231f263eec1e483cd079e0dd45f794051f4d2fbe06780c90dd20af415c860f845a0afc933426f897e033c05b808900c609bc1e6837517de3e4c05e930d0c1d2fbe5f780cf04de0f341ba83c9079e12f405b808900c602f43a7885f0f1e3eb424094131f1d12060448063017a1d3c42f87e50e9a21c43f9874b10de1fe422881a10dd20ff4a03848108821794288866d062a19dc15284df0b221faa5f7c26f016e0224307c6e9019e032422883c9079e183c15c82bf00c602f43a7885f0f1e489c342c0cf079a0dd406492b91f09183e03186e91f2e3e0c05e93a527ee1d2a137c4bf019e032422881a101121ba41378f931fc6500c9d28fa70bca0e4c336861319f509be25e80cf0192114404480630dd21a1413782bd047a14549ee8f768a2b192422884c30342022403186e927da02f41fe874b0e9a068c9cf886f10e2179428a87f90fe619b424086770b6e137c30f85711072370c43b860f10c21b7c7484685897a031406780c908a202dc04480630dd202f43a581a310de17943fc866d0cee137c26d83031fbe3ebc249848f244a3bdc9818fda84df12f406280cf016e068404480630dd23e5c7ce8f83017a4e943a5874d273e179443788710a22145c33687330f421dbc793867700ee0c4c6a1803700720afc777921b1e1102de0d086e9060a02dc03782f104de127c18f8bef0d0a3f6425689d301f603444ed865b13a92fbe18f849f05e212a44e993f513b24bc24e9d2711fed0c7e24f84a309424c7a137c0b705e20c7c13781f128e64954a14832284df02dc178826f13a649541e683750706022403180bd0e9e217c3b1921493a709bc18f80b705e24da403783050342273c34292b11fc23f6407d93f517de03424e7d4631f421f847ee8ff311ff0e4c37f8d2c8fc33fd42c0c4b91fe109be18f80b705e2022413783cd06ea1f8447f8fd913a6041c2c08fd5287e163a3f0c26f016e0bc41e6838306ea0c7c9b481a10112018c3f08fd913a616047ea84b709763e944e78ff693a709bc05b82f1079a0e0c18f9369034202240318f371e4e4fd479a89cf817a3d6497b874c8b0302242c047e1811212e42448f370b03041c9dd426f863e02dc178936903420224031826f26e202f43a6874f10e2217c3f987e50fc2160490e89490b1649c44e7945907fa3d64a2b45818112018c05b82f1063e09bc9b880bd00de06842c083931a5a251437f80d101f63ffa137c31f0112018c13780bd13a63f8425b8fe293a71d3443887f3063e122405b9369034202244e98949096e12eca298f591fed122625f84b91ff909be18f80b705e24da40d0808900c6122405e874d10e21fcc13787e19f3a3f847ec93f51eb23f7a137c08900c602f43a688710fe61dbc18f81a10b020e4c69693c9036206bc37f8fed00263ffc13787e11f9916063a88845103a1d3443887f3063e02dc1789369034202249c88fa50dfe4fd42c08fa307fa157c23d4489811212f425c8ff71fc23e941fe8393017a1d34438876f0fe64e9a18fc0b705e2))) (q (ReplayFast.packedGroup 6 0xe4c174944f27790ba615086ef0dda3fe496182e91dfe0b0c5cc407b80f63fc40b2807b095212bc7fb944f1ff90aa605b82a91f650c7e6668c868553059405b84a9095e3ed4a278fba84df09bc1544303a8764002154c32d02c909be0b2826f1f4212bca19944f1f4d09be9f79434835f3ee47cb82fb27e1059605b8165035e02ca0d8c06317dd06be0b2807b0dd20c041e681af036212e433a82870dd2059418080b700f60f3413781af036212e4338867707920f3c324808900c612147c981f3244506c61ba80891f220e0ca1c8f370b02122408381ef277506be13781af02ca0c041e6837507920f3c03d808900c61ba491587930f16207c43787530f4202f418b81f30cee122433841af82ca0c04137807b26420f341ba83c9079e018c3748fa501264ca491682bd0c1e3e420b2c26f00f602dc0d0808900c614540b29369017a1d34438876f0f2e0c7c24089491fba273c28a80890dd20e4c6948945036206bc1818011020206e415482bf05860b04938921708b92526240831f00f614540448063017a1d3443887f303421ba44a48fe11fb23d6497c8fde9293120418f807b0a2a0224031826f016e05949b480bd0e9e217c3f2874d10e21fcc3cb876f03421ba41c98d291a5a25140d881af0026004408081b905520afc16182c10606361422e88ff0cae252422485110b1d117678e8f011f02016422e4d8583420e4c4a28d2d0112031425b84b512924f3437f80a91e3a01647c043039a5a1ba469486eb0dda1a341818ffe89033ba40b2431f80f61454044806304de059405e874d10e21e5c3b786e905fe12046c2831f1fc1361617f807b034202241c98945036206bc008810103720aa415f82c305824ff478c8efd1efa50e402c80c50151120617f93690dd23e9418fc4b92489059603d851504de02240318481017a1d2c3a6874f10de21c442f87330f421dbc3c78165063e3f740d0807b0542273c37483931a5249c46c2871d8e3a3e526c2c07b0a2a02240d083930362001407e89431a5a018c9158fe900e60dd46c2817502d63f9218fc1651fba05947c6816500f614540448063090202f413780b703423a3c18f8e7b01963a347fa4d858dd2195c3288d851a513a363a5886f0f421ab435086e91ef23fcc37f8e8d0c960c5c1c48ccc9d1f05947d04e7b812602f43a5886f0f421ba423f922f06ea08b466682bb0b070afc187431f812609bc374831e82cb01ec28a808900c6120405e874f10be1e3c3a688710f2e1dbc3a5886f0e6609bc05b81a11cf605942c183931f164eac7ec45838d421aa42fb81a101121ba46948d2d128a06c40d78d27002204040dc865705523c749e282bf0586016c780845d81de02a20b2c6a109021aa42fb807b0a2a09bc0d0808900c61ba40b28f8b1f3a3f6404985e91d0a48bc744822d0c9a0aec15f922482cb068405b807b090239ec35086a90bee14540448063017a1d44422881d0e9e217c3f281651f2a3e0c22e8feb0b063e4a22ec0cf096a3bac1fe8f8e82cb068405b807b090239ec35086a90bee14540448063017a1d3c42f878f0e9621bc3d0826f0dd23a3c75b809327e2030c0b28677244a0c5c15f8ccd05760dd4116827682cb1a8435485f703421ba422e85e902ca3dda22ec1a1016e01ec73d808900c602f43a5886f0e664f1422e84ec9d6f3ea48e385e91a4e0ef47444e8f834202dc03d84811cf61a8435485f70a2a022403180bd0e9a21c43f9826f0dd2032406784b7096a3a3c18fc2bd063e0ae2747cfa9129217a49d64e7b8d421aa42fb86eb0dda1ba47c8868d1ffe17a40b28e86890301ec240851583e2079c3aa83228903120428a826f0342022403180bd0e9a21c43b787971cf63e2c1c98945036206bc00881b905520afc16182c11dda3acc7b74e7b8e9e217c3c784b900c61ba47f485e51b831a043354515816e01ec0d086ef0d5a1a843758fe107260e241f58ccd19d9120613786e9090212e49598f9d03e2145422586810ce2030c276448184de01ec3748f911f4a3f8404982fb057a0ae40f8831f845a0afc240426f816e09bc059826f00f602dc9908fb884df02dc7d980b71f5e07c4044806304de02f43a7885f0fca1d3443887f300f63ee40d0831f26d23e5c748943d12910c7e7de8fb919f612dc7f5426f816e3ebc0f8808900c602f43a688710ede3ecc05b8faf03e201ec7dc81a101124acc7cb936b04de06c40d7844f01fa040408381b91f623c2c794818b00b6052a03dc31f00f536161d983168903022403180bd0e9e217c3c781a1244e361413b41a38cf21bfc747407b9f92130c05b81a10d521a8437586ed0dd2068c346807b11ea3f642fb8dc11eee3e142f481659d6e3a1203dc4c3016e1bac37681a30d1a059422881a100c601ec9b484811cf60c8c7ec858f0b1619e46e085110b224baa73dc1a300f64da40d080b71cf501ee26180b70dd61bb40d1868d02ca068404480630d521a842fb807b017a07c47ec8dc11f5d01ee35086a90bee130c37586ed0d1a11443a5874f10de217c39987e50f1e1114288858f19f637049f4806d00f5370633c8f7680f714440318f9527d201dc03d800702ea09dc1ba817099f71a8435485f71f5e3e147de8fbb0c031bfc2f48e888347059422881a10dd219240d183ad060219c433a86010bfe370c8d48dc083470594a1c81a303e2) (q (ReplayFast.packedGroup 6 0x183e793934d1eb510f603d843d1d22033c06483110dd2183c3f08f4f036e00b415e8fa10c363fbc9fa8ff09d23033c064807b06221ba425b945309763d4c7fb81b70c3600b415e8fa48c1f1a8405686a90bee10f4067807b0d56183c9fa8fff1ea63e447fe85e924521bfc79b852b1d1f145c737460f80f606bc05680cf01920c4435686a10dd2183c91481b7072200b407e810d057a3a3406e80d508f233ec30d8f6724d23bea23cc6a10d5217dc7d3859308f1183e24f80cf019201ec18886e91eae3d047a89237011a4dd415e8ee7045a03547bd443d852601ec21e860f035e3a3a307c0cf019201ec18893730976485c3074e8f81c2127c06780c900c61ba47329229036e00b407e810d057a3e847c68f331e2a022c1bb817925393a3624f807b0622018c73b808b017a1d3c42f87631cf6186c7c78f351afe3c5a73dc0631e763c746bf8f949cef127c06780c900c601c42c08f831e4e02341bb80bd25424bca732c07b1e9d349e22880e1093e033c064806302ca160479a8f17011600e40bc9220887b02b421e82930e3b033c37480c9036e00b415e810d01fa48a403d83110d5a1a841c88d2709761c746c2c1f51e763cd44a1c61b1e4d1c76070849f00f60c4403189430b26022c05e874f10be1d8c38e80630bd23cec78e8d7f86ee4bba4a1c6a10d5217dc070849f019e032403181651ff63e3c2c08f351e2e08dc04589429a4f1ba406481b7005e130c24584c099f73db49348f0097df01ec0d786a10d5217dc03190011f4e3e4c79c8f1b011617a411b894386ee05e494d8cdc8b273ea42f48f8288f33ea47c18f270dfe0ddc66e443d81c2127c03d831100c63d5c21e9369251648dc25d81af1eaa02f437f874b0e9e1d44437885f108a1fe43f2881d2846164a21ec07b1eae1144070849f06223d042f4843d246e12ec154443d80f6018c9ba92c91dcd0aa603d8f571e8217a435086a90bee0384261849f00c606bc2608f550dfe27d405e874f10be1f94a0c40ad80f61bbc17a8727016e02b47a58fe1012249340db8023021a10f403d91c11e9602440db810d1e2205e49978063093e12f425f8fdf1fc63f741fe8942815b4f9c1548727016e01ec35086ab0192127c25e84bf035e2fbc0568f5309123fdc91481b7011a11e479b4bef80f612fc0d7849f01921c9c05b82f500c6183c04580bd0e9621bc3998bee815b01ec25f81af097a127c06482a90e4e02dc17a86a10d5602b42c08f511ff2022c91481b71e6a11e629580fd0a2e399468f83bd0e2902b623c807b097e06bc24f80cd01921c9c05b82f5015a48a40db802d139e17940b24c878a2e4f5a4e7c6ad0d420e2c14440ad80f612fc0d7849f018a032439380b705ea1ba40d08165091e124c2f28f4d1dce19b402b8329015911e603d84bf035e12f424f80c90e4e02dc17a84791f1e16047a88ff90116273a23cc07b097e06bc24f8727016e0bd43748f7102c90aa639380b705ea01ec37782a91e963f84048924d036e008c086843d00f647047a58091036e04347888179265e0c44031849f097a12fc7ef8fe308f23f724a2c091249a06dc011810d087b251406842a98e4e02dc9f3807b097e06bc25e849f019210f4045872705ea018c05e874b0e9e21bc42f87330ec62fbc1548f53091248a40db8f3701fa043428b93d71e312fbe03d80631e9e48a40db8f33021a3c544ecc03913a705e403942a980f6018c1548f511ff248a40db8f3501fa043428b93d71e2d274603d84bf035e12f424f80c905523d447fc8f8f139f48a40db8f3501fa25261bb93ba887b1c9c21e494581da03dc0f2447988f2250e228851700ea110447fd25d0e651c9e25c89d888bb01ec3748f4b1f3a024422e443da7ce1c9c17a807b019212f425f860f0b0206bc21e472781aa0384a2d443d811a127c17a807b00c602f43a7885f0fca0aa47a98489087a48a495e8f368c1f01ec3748f4f08ba3e822c0c07b0dd23d447d1845da57606da154c07b062211d40d041af83ea07e479c92291ea90686046845100c61ba40b280bd0bca1d2c336886f0cee50020b2c063011a1c9ca03407b80f6034c06f80e102ca06847788fb9011e02cc18084b928d106860b2807b01ba35fa0b2c07b01c2037c06e81a102ca0aa40d78f5d1d223eea0d7c2930552068403d80df01aa03840b281af08ba3bdc7ec92c31fbe186c28acf8b1fb21aa435086e90bee3f742f48e8488bb0684154839302ca34b43748d290d521a842fb8d270cae3f62154c1a100f6037c070816501ba0aa47788f5d1f2e023c9948cfb1f650cb620d8e3e855301ec06a92e1052601ec06a946101ba0384a2e8165289a0684154942f0d521a842f485f713a23a2437f8e768553068403d80df01aa03840b281af0d521a8437485f71df217a47428e890c9a1a2c7bb41af8dd23ee47f08fff28b60e4c47f8d291ffa186c7fb84bb13a505960b284b913b201ec06f81a11f5e1bbc37582a902ca12e44ec807b01c2037c0d78faf072606840698ef1011e250c06882ff08b9059603d80b781c23f4203dc0b700f60594059426f80c647820b2c16500f61ba424f8301263101ee0b2832d00f609bc17f93fc84df09bc7ee81a1016e120637786eb0552117635686a107110ba60dc822485530fac18f426f80f60aa41378165093e1ba425493f302ca12bc25480b70342) (ReplayFast.packedGroup 6 0x273c0db802d01fa043422286ad0d420e4421e827b095612b425083031ffd09ee99c808d012206dc08680fd139e48a403180bd0e961d3c437885f0e661d8c73d847304f64cb479289d31e0d09ee0468063017a1d3c42f878f0e9621bc3d0873f057e01ec1888313244e192c666922f04f611d4003822f06ee027c79182d51dc911ce0318f291e1635fc7c2443d812206dc08680fd24521d944fa4315834202b403d8311062a4da43f09229139e11cc6c287e1012206dc086922925e2018c23c843d1f463cd478b808b007205e405e874b10de1ccc03a845128b23a442c5443d812206dc07e922900f60c44031808d0e4602f43a7885f0ec610f42c7858b0a22167c0d9815e887b018c04680bd0e9621bc3bc873300f60c449148723012206dc086924d037212dc748843d2856186c7718cfb07a2082a23cc7e1012206dc08680fd24524bc403d831100c611e404680bd0e9e217c3b187230f22186c9f493d71e391e460318f09190e3e9a391c9431e7511e60318fa31e6a3c5c7fc808b02f2145c3d544739f6a3e5c30d8fbc862b068403d82f124520c540d789d10e3a3a4218ac0ad03420bc404881b7021a03f401686ad0d4248a41c889cf25e2111418a858f0b16167c296859b0a6206cc522845128b23ffc7c8808d08e61d9218ac1a1015a0bc40489229139e06dc01680fd021a11149788063129a02f43a7885f0ec61c8c0d080ad05e248a44a68091036e03f435686a10722273c978831508f24ce415f8790929b1aac350852b0d5217dc0468ffb1e6a3fe4973851713911e4635086a90bee018c7749227244a17a497a83af08fd11e67da93891e523e7c0468714862b0bc40489229139e06dc01680fd021a11149788063062a11e43c8808b1299111637480cf057a3a320d0c1a12872111247cc1b7021a23e2222c0ad0342111473280912452273c0db810d1f1a274447ccf3314aa3c52222c1a128720684222922913a202b44e78091036e043447c82fb062a2fb67c78f351e2e29561bb81790ecd274603d81f503d606bc5f68f20939f037406f92b71de10c561fe84a9011a02440db810d01fa48a403180bd0e961d343a7886f10e2217c39987170ec61e3c18a89cf0e473c94783872327ad273e04881b7021a03f49148063046e005c01c8f0308bb0ddc9154315812206dc08692291e123c9c18a8f82888b068403d8f51287202b403d8f450dde1ab435086eb1e8211142c7858b0a4e166c296859f1e3e0e447a983ef1e7a0ddc22883d118fd111603d8f4111f20bec7a182370952023406f831100c61ba40d780bd245e1d2c3a785e510de217c33587a10ff21e3c33b868106260c5c13b8f53054a0edc22884db08ea34b20d0c07b00c6032424f84b9097e02dc0d782f1245206dc08681a11fde3ccc78a808d007205e493f41a1819e032417881b7005a48a406681a10bea273a21ec0b700c63c247938fa500724f620d0c0cf0dd2032417881b7005a0af408680fd245201ec25f81af097202dc24f80631cee022c05e874b10de1ccc21e81a11f1e3cd418a8f16887b02dc7c88f371e320c560bc8f3083430ff424f80ad00f612fc0d784b9016e018c06786e901920bc40db802d057a48a407e810d1cee022c05e874f10be1f9435686a107221aac295924d06221bbc37584511a4e27440d084410bca333418f84931f3e0c541f782a524d208743f58efe85e301ec7a440ad80f60c4403186e9015a0bc47a591c11fb202440db932f005e04347888179087a022c30d8fdf091a3f7424f84b5097602dc7f08fe308a207dc910443d85e211741778f9c85e302b4374843d088a4da41788945259e1f82222c43d00f61ba42228a55012a12347a7802f036d295622280ad087a01ec1888e65012248a40db894501fa043417789f5242e48a47d18f2703ea1d924fac0631e763ea47ca81f506ee48d473d4765812206dc08680fd245201ec1888063011a12b430d8f831e123c9c0bc837702ba1d944228751017a037406a8f5b24d23bba3c8c07b035e02440db810d01fa48a40318fa9200239ec04592190eca21143a88eb701791116056843d00f6018c37484450b1e14443c88095091a00c401783f524223d5c7a092af096211243f4881f0f264d3c03d80631fd23d0a3c8c43d088a163c288858b015a01ec18886ad0d4227d4914894507220bbc2cd85310a5a167c05b81b30f22291422894590c363e92522ca4514f60ef452a4791836648a403d831100c63cec7d48f951eda0ddc3c849f5a5e201ec0318f571e823d443f085e907fa4d942248f3f0fd208bc40f879304f1111635080ad0d5217dc21e807b00c61ba40d78445012a123401783f5080248447a68f571eaa4abc22784b10dfe110c4fa87e510be1d3c05e80d5016e4b0c77344458d4202b435485f7087a01ec18886ad0d564bc42228bef245225141c8852b05de11e40458ee90c364b9c7fc8f350dfe3a3a774c091036e03f4914807b035e3cec9f48f9506ee1c5475bc0dd01aa33ea5f7c6a10d5217dc03d8f531eae3d047aa87e101f61bfc2f4809305de27cc0684445815a4bc403d81af087a0c4403186ad0d42038475b8091245206dc4a2839101fa0434177847917de022c05e874f10be1f943b184451cf6145c9464eb781c24bc403d8f571e823d442f48164928b1bbc4a247e180f64f3a21ec2930879))))) (q (q (q (ReplayFast.packedGroup 6 0x3435486a10dd23b3476b8edb1dc20e4c30d85f7284e3b6203dd3e71e9212fc7e68fd525a6127c03d80f71f364a2c2a980ad10e21d343f1878d103602f405b80b90a2215fc2c891cb08da4b7205cc18d00da4f6a05bc55325a6127c393806d001a3b3476b8edd1db20e4c1fe8d2d016e15fc288818f258205c205bc571034502b62a9849f0e4e1fcc05680b71fc23f741fe847b0926123c77b8fdb0096472205bc49f016d02b63f987970ede154c00693bf1dad01ee39380ad1ea63cf4072807b27cd02b69f387271f364a2c24f84bf00f602e40d880ad1ed6039424441b19fee03947b340ad872602b496986eb0b5a154c05b8d2d1a4621c42b887e3032229741038f651ed20ff40d1c4d5088102e67f080e51ec502de3f987970ede154c9df40ad801a3b240728edc80f74b4c25f849f0e4e4a2c05e807b015a02dc7a484bf001a02e40d0c29d1dad02e61ba940d063d02de24f92d3017a1d3c42f878f01920bd405b87191e8102de24f92d3017a1d3c42f878f097e1ab4350838924563e2c7c78f930aa60c7a056c6eb0dde0fb203dc751108a20743a688710ede127c7ce8fa31e863e947d38f5b0aa6165c2bf85111a85003600680b700f60bf41e483cd079e0dd41c180ad0172495496881a10976251205cc0ad00f606cc00640ad801a01ec17e83c926d21bbc37580ad01720fcc934925f088a01ec00680b911ea02b404882fd00de49341e486eb0dde0f341f9821901a212fc1c180b71e5207dc7dd40b9815a003403d82fd079a0e0c1ba83c9079e4da492a894504f6068425f8fd8815b003403d82fd079a0e0c9b480b7252e0aa43f0407b801a1ba405c809500f648a40db802f091a033c976407b8172025405680b7016a003403d86e91e823d140d18f4305f20f241e682bd079e0dd401881b10919068e056807b1e8a3d0405c800d016602dc05a800d0dd20c0425e83c9079a19c41e783750cee09ba05cc0b9015a00340d180b285e321143ae427b816e01ec18893130c364c5a0d1c00d24520c0497641a1812206dc07e924d037248a405b81a1269a07dc7b541a19e4207b479c40b9815a02dc05a800d00f6018c3748f411e8a02e4049922d05f20af415f83c9079a08b493b40b980f63d4405b80b5001a1ba43f08f4306020f241e683cf06ea09bc05c86770f2619c4336881f097217943f48f53280e3d3a05bc00d016e06840d181b3a81e23d20d1c0b7034606840d982f08347003406e80e1034650844e741a1816e02b4006827b016502de006807b062206849b482fd07920f341e78375070610f405b93ff0346024492681b7139e06e407e92550e4e183c30d8fd8888b4c9c3d4443d801a068417e83c900de018c37786eb05e2024492681b7263603f40d983f30432034424f843d017a022c0468580887b003417e83cd06ea018c3a7885f0ec610f49b0815c887b01ec5f841b3812206dc07e924d0372003498d82fd079a0e0c1ba83c9079e4da4037806324aa25140d9860f018a127c045924f017a3c1401c924a8343003435686a10342068c91489cf071a4e1a0d1c0df01ba003403d93411e79068600681a1265648a4976800c834302b4006807b1e8a3d447a081a1095612b42508f55090a3d4a0d0c07b1ea202340068063017a49cc3a787e11e86217c180878f25820f32056c00d00f61ab435082f3079a252c1c6400d80f61ba40068f4b012206dc01780ad09163f7a056c07b001a47047a58091036e04347888179015a273c9978311011a06847c593691f3a186c7ec81a3271e07dc7f182a9897e50e20d1c4a91fb90686046807b001a47047a58091036e04347888179249a06e405689cf265e3cc439a88710e8206840fb81e91fc63d8c3aa92691dee124c04e41a1815a003403d91c11e9602440db810d1e2205e44e78f310e6621bc3af874b011a03f403180bd02be127c25585110b1e3f8a006c0ad00f61ba40d08095001a01bc9b4940f034651040d741a38dd2025403d81a3087a3d3a0d1c6e9012a0aa40d1843da8be06da18ac451060719e426d41a380f6018c7a28f1f25163d5c06f84b1017a1d2c3a7875310de217c40f87f90fca211c0d1947107ea10047a6844f0882144428b858f1ea90aa603d806324523d149458f5701be12c405e874b0e9e1d4c437885f103e1ccc3fc87e5108e068ca38802f07ea10047a6803d089e4fea0d1c07b1eae12c47a280df0dd61bb425a84bb1ea61a347aa941d034500360d0807b001a06bc25d858f0a4e2742006c0ad0342025403d800d1f663d3c7c680df245223e2006c0ad034209ec37480950d5a1a84355800d245206dc1c8802f091a1c7425a84bb1e6e3e447ff8ffd0a560ddc37f85171989003613d807b00c63d5c7a28f41255e12c406f82a928e210047a6844f274a4a4c0068278855301ec25a84bb05523d4a13dc6e900f6018c25e93ef28e200bc20092111e9a3d147a78f4125163d0c01e844f01be01dc399886f0e961e2c05e8fe9094617946e08f52834301ec18881a104f64da43f092291b0a0c547f781a104f64da43f08091036e043405689cf2452018c046830325e202f2181c07b06224da439180630e9621bc39983030c36276478443038e9621bc399806313b23c7213dc3151cca48a413d81f51e6509ee05683151cca02440db810d139e48a45f681a1015a0c5473280912452) (q (ReplayFast.packedGroup 6 0x438c75990f68b0701b432992490b05194e045823707260abc3cc885f0f1e1cdc38d806702020fc40dd901701be00e47f4801700ee10cc8894583811608dc1c982af0f2e21c43d1874d0f32217c3c781f100ce01b4806908901be0f4405e8fe9271a127c2f286770ca642e433980c30b0605aa2c0c06d203a439c87e80df03e20e4c1e885812492424a2c0c17d037616041054719811602ac22e913b046e1c640ba81870e46217c3cc82af0e4f0e4c87747238e6e409c851871d81be3cc238cc23700da05ac00e80fd02161a1484090130072037c11b80eb0116023c96386ab846e019c045879910be1c6c39b878f002e01dc7f4843321e91a16075808f0d0a0fc22c1c0fd003a0e4c045808f055e0fc43cb81b910e202a43d18582815702ac8ad460f80da06340b540ab88ba44ec8a5808b046e02ac30786ab2092437c161871585561e5c43887a30c011aae11b90692212036416181bd0d551bb607e810b07e21bb40de81bb20791bb682881c121111aae0458393055e1e7440f874707e2001404d460fa1de08dc0458393055e183c1f880fd020201b4851818902d5183e07481b925fe0afc3cb88710f464424300c0e307a20c3a055c237011601b4078818d02d603f408580ab0c02412484080d9058600fc174c2ab0f2e1e74438881f0f461d1c187809b079e0ba2300c23707e241a40e090a28b270b0c1609056815701b40c6816b003a03f40148237015606e487783f1811607c41c983f1035502ae07880aa8b03022c3bf877b108a21c43cd876f284914569548796891b4d14156445da2d244ec8a590ef046e022c0338393055e1e6442f878f08ba4332244c04b01d249b2242c08f01d602aa240c5e1085511e62aa820c88ef023c96244758b4e13c2239c59f044d0fc615783e9a6961dca1c8c06703e24e8c1c8922a87830f041c8c78f10be1f1a18fc3f10dea0fa2188d13b05530ddc86641af8f9a1fda056c86f0ed901ee7e68fc1072201ec92681cb24d202340ce86ad0d4248a41c583110dd60aa437783eb035e0c7c23b8475015a4da4796806503ea11cc14692bf1eea3c3c77a804501b202e2239c2a91f590e467e0807b055209e4046819d0d5a1a84914838b06221bac37783eb063e11dc0569369051a0e447d68f6103ea019407183d12506489a1c8c08d24524a3c1c840ad80f6067435686a124520e2c18886eb05521bbc1f580ac888b021c06c82c70082026a21ec01724f21e4a1c8d2291e423ca479181eb01c60f4491382bf05824ce479341af811a49340e581b924d248a40068ed11d8a4b5c7608ec300ca07d401f839101361d04438874d035e02f476e84ab236a3b7a1c8c00d057e0b0c99c8ece864703fc0bb815c85530a7413c40ad815a0c7a13dc06b23a102b623a8f2d015a0ddc7c440ad815a320203dc07b052a09e60068ed484df4c3c157407b80f63d22103c051236501ee7e0807b1f9902b605683b3195901ee03d85510901080e0338278836f038c9c641a980d606a20d9c5a7044d06c63a880bc835f128498541a98a6214b404241a3809603a494341a180ce4e12056c6e918ee06c4637407b9e9200340d0807b0dd2024c17782bd004a4d949ba82b9057e02b404481f1053a4bc4969800d1db6068c0d480fb096e03420d4c6a10d5217dc0068ecd1dc23b648db86011dbd02b603d86e901260bbc15e9375001a1ab435086ab0e4e06bc25f80ad1eaa3d3c7a58f511d8e3d047a98ee70352124c1c88f1f0a560ddc28b8c9c815b01ec0d784bf0e4e1ba404982ef057a0a8400686a10d5602b476b8fdf1fc24b847f18fdd0352124c2a98f2f0a56145c6f441af8dd2024c17782bd004a49d433840ad811202b439386e900f6024c17782b9057e0af49ba936505424b4ca169435035e06a40d98f8f1e6a3fbc7fb8efb1ff20ddc083851701b61c520d9d42d0d421ab41c892d301124dd439386e901260bbc15e822d05720afc9b281b3020e06dc2a98325063d06de7fe8ff31efe3bfc1fe80410926036c04f801727c21d0a0d9d3e31e6e3b942498d031c060ef464f41af801a068c76d41a9805a009435686a1071206440b541a3801a3b747658ec10082124c06d80b9a5f6027a03dc6a90d421ba403d80ad279e07c47ef8f8b1f3a3f6430d85f71fba14542f481a91a7902b60568f4b285a06ba056d42d064501ee00681a10d4202b435485f701724f3c356807b07220e4c0d18f8f1e6a3fec973837718e9068e05c80ad279e1ab4350807b07220e4c14e800d0dd23b3476294651dc102e605693cf0d5a1a8403d83911f3a3e8c7c18f2706ee1aa43508fa10bee164c2a88cc6815b1ab4350807b072202b47a58f511e823c7c1bb86a10d5650b47a7852b1eaa145c2a48cbe815b01ec05686ad0d420e449458fc10d561a84a16852b27ce1c9c1c980b903464f8c0d98f8f1fde3fe41bb851718d9068e18f8c6f1a3e068c1108a5d02b63cb20d9c6e927c6154c7c9837718ee06c623a8c6881731aac350852b093e4b4c37585ad03464f8c05c81071f1e3fbc7fc81b11291068e63787eb1f260ddc79c40b9893e154c9f18f931ed61224083837701ca31c405e874d0e9e21c442f876f0ec606ac101815c815b1ab435083911f3a3e8c7c18f2706ee3c9c35086ab285a3e842958fa70a2e154c65f407b9f3601ec05693ce816f0c8406840ad853a) (ReplayFast.packedGroup 6 0x19c04582c1108a01145ae82ab0f321e14984871b04ae095413b85b906761b3c1ea87d109ce21541fd85d285cf44ec14d80eb02ea012c042846505ce0b0489142e781d605d411b806701160aac08f8799079e08940ea90a3224645ec8b98101008a250a0c9c19305ce1f6e06c906885cf064c88482e7204d0fa606783c485cf066402580e701a602140e1c46b2305064e89d87db221208dc033808b032640141618b5d05561e649c192a326121d1c13b837503861d3c80881ef020e057c8ef843f2069070e80283e905ce40320c9c1c30536064c8ed80f1046e0b8c4a48593079e2d7415582250f3206e498482770d9e183430a9069144228944289332838741a41618237038525260458845023e0b0c82b41c385564e0c3a390a320d2070c173c03f01350b8e17386fb05c51f6e89d87db221208dc04580eb2646075415f811f079e08940c990268fb71f6c8844945a56a0aaa4a1c3f70e3523e604583cf023e0afc98e83a303bd1f6e3ed902691eb1fe426c487780aa03ac16f885f83b202a23edc85f0fb521ce075928690e312bc8ef486f805a04541b6827090cf1d64923875490bf012c07584768fb744ec11b806701162d74155879927061d6c3c2930904ee1b3c0e190a302021f6c14d91228fb70114390825504ae04dc2dc835b082a174c27c91e28387070c851476d8fb61db2265c21109960c5a42ed2912735216e948807290b3079c0dd8039055911e603987330e7202b43b984790359215e118803b10a70aaca08807290a30104118884781364d0c155484581160b04118811e908303e4113483fa82201da0e2c04104620aac9c18747038920e63eb83d4906b101420186b4906707cc3f0482f85c24a1a414c07324861d52413c301079520863c28798871f07041c7481781b201041638816903f03e427541c5838a026a22ec05308b91f161578ad90f8920760b6881b8db60e221c7c10107e10e1e1c386a7071d02ae055914a903311dc1894727a5aa110a055d13b01560dd411b87590f1a2b64157872722d1205e04392ac8173021c05c481580ce48ba23fc06708fd0c56073831482cb12a40b2480d80d24a4a403c08b26b111c60708470900b15ac4e34803810e4d7a191c1e906451fde0f493d48fe707a49ca47f1894650223f7c087282d01de031807680e7018c039407980c601e203ac06300e906ae04481aa84ef019c13b409f810e027a051c08701450aae04582aa835b02240d6444380d2110a04dc087013511f6046847c888301a4220444980d21122223c069088d09f6033827c82bf01940af416180ca05820b1c06502c50576032815c88f7023423d409d810e0272050c08701410abe04582ae8fdb219c42b47eb90ce20ca3f2c867104d1e7e439879e8e37217c38d478590be1e123adc85f0eb51f8643793b68e2721bc38947df90de21023ecc86f0fe11f5e3ec87d68f871f643e147b58fb21ed23edc82110291f36410880c8f8f20843f743ff90a20ffa3d2c851107d1e7642888348f2f21443f6479590a220a23b1c8770ec51e4e43b88388f2321dc41745018f9a14023c7c7cd10051e2e3e687de8f13207c4234783903e1e22392c8450e491dfe422881c8ee721143bf475f90e21d7a38bc8710e2d1dbe43887828d2f217434b476d90b61a5a3b2c8590d2d1d8e42986968ad3205c2b4475f903215a2280c8070a011c96402850087ff1f6c1ff40178e4a005a390c721002d1c7e38f80168e371c6c00b47178e2e005a389c713002d0ab606e806305591d761c981f1077d1d66033922a8eab041c032926a8ea7024c8f642d381260b4a243c095090d0dbe35d836e86e31aec1b8448b812a122a319c6e90c650a260378288857b024c15e42b581260ad215bc093056d0ae604982b88ea3024c8d742bb81260aea31bc6e90c6d05c6036817082e701b40b9408580d60212054c08f015102be04780ae82df01b40b7416d80da05b22f1c6b90bc518d637486348c731ba431c46318dd218c21b6c6bb06d90dce35d837286d71aec1b541b5812206d23a6c05123911cde037919c8e47003476f4715801a3b6a376c00d1da11aae0068ece8b0700347614581801a3b02246c00d1dad11760ea848482d70c043dc40ab815645a208fccc9055502f607181e7020205f40dd80391e621cd439b887110be1d643be81370aba0832055c45d015616048ad80bd023e439c82490e921be021c16182370e29047e08f816b22950ab69b1807282d701b411b85830dda05aa08fc0892262407487e905b0726037c0de80370586123205ed14b0e9e022c05e908121ce404c8248039046e037c16182ab0f321e7442f881f0e6e1d1c38e809b023e1aaa05ec08b0e9e01b40f88393055a08dc157879910be02f40b581750e4502f60458393046e0abc3cb88710e9a1e6442f878f0e36019c0f880fd07e20fa406f80bd1fd21d440e08039002e10ec83a4751a07a00dc00b843b21650fa680681c120090ab6045905b21260b0c08081c1055a0fa40d5474f80da061c9244581a2b616048a547418b9600ca38cc10b0ca701b40b545818156117438c8581227643bc2c1c6530316428a2c0c06d0b02160c80990df0e824924840474b80a649b23a0c3d103d6037c11b80670116023c0be8f310e661cdc437885f0e961e543be87a5017a0aac108820b271a0afc16084cb0372))) (q (ReplayFast.packedGroup 6 0x11b4042431187261f1418844f981164962277c14b08f30e9c1b5426f81160e4c13744378f061c820cfd14b033e43ba174c37701fe1d64923815c833f067c64380d520d2067c64380dd05d2117488442e9833e321c89d80a1086e037488490a305e60f841748733007201e4225800d10ce43347e5917b078a113c1c2838122e6015c21dc835085110de0cf8c87016244ec8518101007210dc8b443e587ce0f9437e4437846e019c1c982af0f324a44984871b00f20a9c219917a88270b74943419f833e452a0e2c34d06d5067e89d80a1190e067c877841303ce0bcc0e2843720a200dc039873324ca507c3ac4437886e071620981c503ce0bcc9cb873305d20f848844413882610ec23c44c5894a1f8223cc5930e721dcc39a92e520d2442401b81bd13b110ee209843785e60f8417487330b25104e21b84130e6608dc98282ab057e442421d8479214510ee0768053250d10de17983e11286104e9cb81c5908e448a0cfd0ef190e44ec050819f01da03dc0e29168872b00dc229849b00ea0e3e9ae809c838b291411b8393086e0aba0d3c38f20d1067e643913b046e022c03380a10ece05540e281f1148a0e54839803700e61ccc39a9265260a4b9491e8759055e0aac1ba819f034e0b143a7809d0e2644ac85583f5026e104c8c7805d0bc210ba1cac1f1148a08dc045806710ae4c8c8558101007201cc399873524ca4c14389923d0eb20a9c15785b90d9e0e540cf813709f21a5c397837a838b028489d8c870ece08dc0458067087610dc1578393072a41cc01b80730e661cd439c92650fc24b9491e87730eb20a9c24f83750d9e0714855874f222206f404e820d0b2213148cb868b09dd071605681c4886f022c033879915b24a44984936f00e64e6c1538037086e41d221dc0a12276321c21d916888f3040401c81bb08f110ee11b808b00ce0e4c4e482af03721e6456c8b7125224c249b7939727360a9c21b912c838b04040e08713035a027409b85b9087613fc20981c4871f0e3c8514767846e1d9c86a839313920abc0dc879925224e5c03990bf006e32fa3b3ca550ece0ddc8b44cbf96e2410242bc2bf05b2215c8954c8781420a748134bf1803249b2433c3e105e60f141ba886697df48cc3ac43f187e204048514bed80da034252ac1f103de4352522c1f103ce44424fac5b10bad1d7606a803700e50c461e7875d06ea1d3c18849c993921ccc0398005000e0fc24e4c393015a4c144178011055d211e076805505b24a1a417c39303e206aa410c2310556208412b477b8296054c087836a8ecb0fdc22040a18142456a3a3c10b02e505ae036816a8997083404e92e50ef50286050914a899320d4216445f897e1f6a1ffc38507021ad20e2c3ff0ec9047e18091cc817b16fc31b40ab813604d43ad8742814343bc05e8175227608dc05582c305564e0c3a380d90116019c08f81e7037a27248ef88470142010c8139173040e460c2638944817b43bc89d823701560b0c15593830e8e1e6c3b980d90116019c08f81e7037a272410691df108e02840218591093e13148b99027230603d422f84ea815743bc834811f03ce038c045913b00ce02ac0e29027017a05d40be817b21464334085865326fe0dd48c281c38eb2070c8bd4477a53e083205ec1e701c602f406180ef230611dc9cd845122f511de071808b00ce132a05ec0bd00a6079c23b84c8817b02f485141c5838a03a408f913b032e20ba0e2c0e9038923e647c8134908f00dc06a884693b302744e9c55f0419274619e8396939f126c04e49c981c606f41618846938f057c8eb871e929b252c07584ec92971a2434386fc9293030c1e442df85c20b7c37e447788ee038c077823700ce022c15589450f322b6433b929126de4e6c24f844b09d9132e39987390e761f84174877325320f3c265494385d21cca264c47703ce038c11b806701160aac5ae84c90f322b64948936f273610dc8cc44c981160aac4a2879915b24a449b784c9273523e6940875690e31f8492848538fc25002417c04b010a079c11b806708d6012c23b882e90a304fc12e8032905f038c04582ab15b220bc9b741c58096047c07181fb227608dc05588f908ee0712207c40f026d071611b82ab0f324c240e2482fa306128c8bd47db860219ca330c7890cc11e16293817085cf04dc178871e83270f3c413411fa27608dc0c980df023e0b9c82882c3006e0aac9c187470f090b9e08f819322760b9c07c80df046e460c83482c3006e0aac4a2879927064a443a38077099e1fba3c2c7ef0ace026a2c9c073006e41a2174c23724ca09dc1ba83c485cf047c0c980df227608dc173817520d20b0c01b885285cf08dc83480df01160b0c01b82e8838748cc438411fa212064c06f913b046e022c05580eb038605d4173932303aa0afc11283cf023d0b9e0ba80eb01be003411b83ad214604047e587852246015443b859305ce08aa2c9c05501d6022c1e78477023d1216948807685cf16a441786fc8387164c02a82e7046e019c045845d090a428c0dc81c28b27448c173c0df0582215a0e2d26f04ed070e080871d00721ccc39a9265260a1c4c91e8277054e0abc2dc8135026e1b3c1ca933f09f21d8c3d6419383261f6c813829b0b2641a40e29122832744240c982e7204e03ac0ba804b010a039c0e142e783260b9c8134785846e) (q (ReplayFast.packedGroup 6 0x3ed62ae89289f6303340608027003218442788fb11f67182c2164fb180d640a48be9175089e2594305898c8a331b343b68518935f033406089ae9f5f1ce43f384510882002403a480d901a080a7d6c1ef03e247e2242c4d9090a1ff27d4c04b01d202127d2c2fd28d53e8606280c30ce93e7e20084869f3b03dc1f08f9b8b3e08a27cbc04104620b1438d879905553e5606c92e89df30e4c1618f95035600140088ef89f2b1dd493d93830e8a201c003809a8813102435a4187830e05b27c9c05b085d3e4666686e49f1f07440a94dff95da15642ab8de295db38ec2b18dfe946f28dc5768a0b025e2d22576c12702622a5251bca3715da04a4622488d911a228409888929f1b3e3445b812f11993e36094812712193e2e43184e70ba5203e2d985b71c21202e36d86b48d231c3c8ee436188360d8428786910d2a175c7ac835e86c3202c40787950f6a0d827c2c41b1f0716cc2e94f818832174a7bfc5b310461e4c30e44258c9616dc30e4423884610940194f7da2f240b422791809ef7406c89b844f22713de6897913b0c364502426c7e510993dde2d98f758baa3a46748882c9ee3023c049864504da0baa7b7c26306e53db632b90d29ed70b1c82e4f69899e19ea7b3c3fd24ad26be34084f0931308841f948c99ece262446489af0ace25fa4d7cf671312159446448d1a34e1c0a464c8d10ac623224c4c9d7135e158c4c44f678aba15544d44f658c6e18e431d86729ec719243814f61a10641f40de90369ebb218c3d787ce9eb704bc9024f598f2a1eca7aac08f0122078a4ebc3a3011e02444eb4663895a198c3c491de9ea70ef48d44f49858a0b048304f3f90c61ebc99f4f3da0aa0b0c88d49db818e02541e6807a93af08740f04989931215744bf48db8da247c22f8c5f10d6922fe1d289da8a6b00a40b98653117e275c79f855b0a691f063d287c08a6b14d446d49d78a6a275a79dc5b30ba9276e13182ea925b3cec79e48bf917e00a4329892d031e062c79f8f531e9124b645f8155125a0d0c4ed8f4d8d8a3d3279dcf3b210a07048264f3d9e7a436a7a9c1a5011e024486c9043038e41f27a6c37b0dc61cbc4364f4b846e1c4a7a4c55711a1276e1de89da9e7f00a479f86529e8b023c048821703c1251e3628343075e47e245fc0290ca6251c45f8f3f811e02440c5818f03b9251e014865302e614c44a347ed8fda21ea765c3a11d953cf683f81c720893cee0dd81bd2071251e2b089469e73091412386b49e6f022c8ef4f358af20ea49364f338b3e1632798c067045e1c4a797c08d09561f82794c1f925d13c960a283729e47186415b4f218d8e1c0a166c2ef059a3c7e11e82b49e3b441c8ac91671e370bcc1f083c49e33013c042487590ea218278bc5b323593c562ec8825904a1b824c6cf1512be106c4c64f15883a105c4b74f118ab23782785c5631c013c2633e8f078e5621a2782cccd23451a5e34b84409e0700dc249809c9e03154c23d4ef985863be277fc059029d3bf639f809a9df3026c9a193549def0bcc1e24ef581be01ca08cc11924213bc622584ea9ddb1c5c39a47ab80ca1eaa775c05d00653ba6078819901093b9e2e386d90d691456187851526a93b9611882c105553b8e95583129dc319e418b4edf822605ca76ec1e9254a058a76dc34d074e0db276cc52d08513b5e16e87d381da4a1a19ac3350fa53b561de920e9da316c42ea4ecf8bda3b363c888229d970c941f94ec982860db2763c26306d53b1638486fc82a704340da414d82a600740a64ec38c9a1c0a760c63b0df910c63f2883c86c30d8434985d6884f109c01084309d6f015c759c40108513a463da835c9d1f1ac42f14e8d87660e6a165c08701160b2a73dc6db0a5539de36d838a9ccb1c2c37e4dc1869a0dba6c2c39f06d935fe3df83350f9d350e36d81670715188632686209a5b16fc3184d27843a0fb2691c70d06660fca68fc5c30b8200ca67dc6e3199b4cec1ea49b984360342165c3090595264e4c985631371332619e839c998f08f415b4cbf811a022c5224c8790ca20f252ac32507d529162d9862293930be41e64945811a12b43f04943811e03ac068486781de215e02b926c908f4b943f147c988861f1647f80768f37071c04d47678b8a18c23a0c03d089e110c34bc8ff00e91a1608981b48b7304640da43bf83ea0ddc0ae43118a4e05ca157c10d039606d2137c0db0086126c04f40bd8c7a02f20e1c2c104622512050c0a12295069e3998076833f015c94340a1833e028489d81c301a6321c06e80e101aa44248c190ef02ea069c137906885530f84115426fa646075402982db0551069e0ba925522d2069c93141c3a1de09bc643913b00ce022c0cf8175055e0efca1e83110216194c8c2910906ea07b40e14593807601da1f8c5cd0e810efe1578067011605d41df8311021605b48c29109230614440f684a50b2e06c43bf854b0afd0efe157817527020c46884817b21990abe851817d221109be87780a1033e44ec1578311077e09ba188c23707c20c42137c0a1227649548b4823700ce07c41374311862245a2154c2d90ef5069e11b82a9034d0efe07b817524c50abe92a823722d2069c0ba9169055208dc07b822503720fc2154c23707260abc3cd87c903e20f3c1df83750552428c3298101003a1a12137d169230645ec251826e89ff) (ReplayFast.packedGroup 6 0x1bf481d9051074a3e3c26a847721da06f48335051804600640a8503b80da432c06e81b908ed3bc60668ff901823bc27fcc88908a60eac8be4fdb86ee1fca23bc17b08ee01ca2fcc88908a6160c22580cd018217e47ce4f138e6601ca04fc2c7013d277e2d38fda91130eac2c191708d1321a437243ab88a2113c2c1844b019a03040368f9d21920eac275817b0b4e44121d5c3ab08a2113c2c1816308960334060806d1f3a432427688890d16455a1d5c451089e160c0b1844b019a03042888689075614c42758f9c8d1312bc00680cd018201b40308f13215e41e47ed84ed0d1207dc2d3868b1f82421c84d903b02f6021c7fc43ab88a2113c0068583089645d44ef80cd01820eaa827c22f04ed41360e6926ca0930a948cf50478ca217aa822c651076e3c8281ac6a70a554016065870f07952226257806103ee145c4448ff981be1f843d58733000a01ca7acc2371029176612783631eb217627f8c1f5286d21d643a91fe8f471dbc3d14fc18182006479a857913cb190c37e44d58182006426a44d78d8a4c1c8f944cd804e006435c842c82c7058c03584cd09ae244e2cd902a89af133426b844b1226113403589e1804e0064214902293bf008c00c86bb029d2776035827892271334035902891ab26344bd84191365222e035902489af01ac81284cd82c6135c26645f98d0e13b226bc44f08a610347ce859b22fd13360b184cd0b36112c013801908523fdc8ba44cd889641048bb43ab9fca412212cd1750b3645da0b1c25902c6112c3e489e3075613344ef86c10dbe218c3d7880909ae113c2a389ab0a1e159434a88d506be050c48944d782c61f244f184cd13be1b0436f8861234e0eac037806b203617a438089e4899b0eac0b187c913c6222c12c844b019a0304037806d00d601840138019099a277480e900f0a7a47142a3842d0a221b5c80a81750bf2176c27889e10bee40a426b864909463b748d489e493bb0eac266844b019a03040359023089a401481444cd8896009c00c904708a2112c06680c10c0613c47ce43ab8b06112c03590251fee133212cc259075642d47fc8583889641021d5c259216e166c0b182590986112c06680c109e2182430189dd13be1f244f186c10dbe21a43cb8455083626aa12cd035089609647ed8451214909662259035089e3c4c228806b0b06058c037806d004e0064822859b20f64254857859f0b3a422c06e81e91f8212047f8842d211e1bf42e8803b045e4e5c39a87390ede1dcc12c8257041a08441ac82bf03720f3c1d55049929613b2823c5fd085941168589041804e0064214503d8a5e1f2281cc6df0ec6218281ac06b200d002e3f392df23ae4ba4005815e82c716440b1501d80de01ac80d416388960334060816309d64072813c7c710d5407603583572051401630184f09e27009c00c86b9085a3c4a0b1c35708960334060816309d642920b1c163032a40720b1c44b0f92058c0ba85469ffb43240bd910482c7058c8134f9da2fa1c8e227917482c70d5c225872300de01b401380230032009428884cd089e20647e79187227a433c88591750a4a148406e81e9085a12042e885db224a058c35a481988963f6a240c0270032120226ac1db0151133606680c109d645f21abc44b0e461f24037806d00d6009c0118019004a13548028fc7204a44e4865917f1fee133485085470a7a471421681750a22149429091070ba2176c2f081e90d6a44840b1c03b272e08bc399873525021dbc0b1825906ea0d641ab44cda00a01ac812917f00da432c0379139099a1354269844b0f9204740bc80ff206a1ccc39a873b25024b9494c83bf22ce40e483388191ffa066c7ce81cd21da07bc0af85110a793ff6802806b204a01b486581791ff9206606080191032456281cc06b204a00e4012809d0fde06e40e382bf220e1d4c7ce91490586456281ac06b204a00e403690cb02f201ca5f8c0c117e1409e22587c90a79266e4cd90dd0382413a4cdc1c70376411a2a2c7c90a89190635c86fd0c82266a80ec44b0f92151a80bc5b320273e2c37250118d7e1c0276ec3771db940361178814a00b134c80284cd1335402e1d99208a00b1134228806b200a408a804c3fd08f540160138019089618242164723819a01ac2c5872293db23ec48c824f13d93ffe3d7835c9f6716c42e94f5d9eba1b927d8c0c102ea08ac7f347c99f621f24225806b004e00647ff90251f663fda7ffc44b00d6009c00c8451089a3ffa800cff720491f2630a896c802b005400387c88a3316dc28c4fff9f66408a7fec4cd11393fee03590229ff33fe4228845321593fe6035900b089a40227f3c06d00d63f9a7fbc45108a645c27fac73324ba11027f9c84701393fc601380190bbe10b27f7c6450df93fb636a8fba8e830fdc3a04e919d223b427f5d3a106253f9e7f18fe7200e01b40358fe982ee403a7f3c06d1fc601ac80a4fe5804600640a583a7029d3f8e7f1817b02fa41da7f1d08302f242ea7f0c179219d3f7e0bd910c9fbb08ac1d182269fb7033406084ea9fb303041158227074603344a584f09fab0f4c7e6c7d711013f263d7835e9f8305ec0be907a9f1b4a24039488d9f1a22327d8c6151f613ef6036806b219640940bd91069d1f19141368e8f06d53eee037806d069a0e324b6c9650aba25b27dcc06d00d6433c814817b2215)))) (q (q (ReplayFast.packedGroup 6 0x415636386510e0141068208e5aa08f42a433c90a4a08319447294dcd8c9a195c6e64e958c9a195c74a503b8c9a195c72a4a13826204bc50950278a0a1ad2218c5b308623e1280ec3ad10e939ee28281691cf5400e32b91a890a7039c4294ffb8e1616b2762c6b71d89188e66491f5267d10c621886229fc3192c72c4fd9887217aa7d7c64d089125764ae8dd09f3b19348d446218c4219343d2887d0e05219643291fe9f2f19447904903801a240a7cac41b1e293e3e85290830b2e429a595c00d12c90bde21c8b2a8487090c17b82bc9f1719347a94c5d98ba195c6314f5785f619c2242c0e109093d460438f969dab1b2c76a485184d2214227cc1f109f121be085886e8903038c24043ab81ae0eaa7a7c6c7208d3d260708fae8c8327743204f3d9e923cf27a1c0871f293b860738ee09e53019c79442e983ea0ba218ac4a706290596070816493cb1b0c4f24913811e244a154c0f70551027e020809e939f036c4e74f4185e651da3cdc03f0f350e5606d839490b305f442c480582aa2012401c03710053bc601f8ef09d930e9c7644f35876e47ea767c0ef1e69104e07784128647019419147ef81aa1fba350c089011a3d447a7808b1e864da47a093ef1eae1aa43508ece9a5b18f46964f7185f20b4a79bc3a51ee13cce0a18eda8ea30bdc3a84f138c560b5c7899287003e008415b8f23819e51ba00ac5e900293c76044808b19913c4e06180c5056e00c4a374ef5897e0bec0684ecf8bd217dc4c94e8f920e158c487485f81d6217a6e7cc870dc52fc606f801496671acc1c64ad781de02ba406c4bd05f618bc3374015802a20324f1c55713c5279627a851c93c715942b18b3293c31b3436186c91d71277e4ef85570ac62a024efca930ab628124d7c95d1b9e192c6e9495d8ca219346e5492f916646a4458491380d603a408f488b832211a47d44883809a042c0c4814a8fbf2b4456b841d15a517262e4803288931afc224427b81ea09ea2c5c4bb0b151f261d28e8e8e630ea438589e48cdb00e477a466b8cd6033c336469d8b623b443288ece8bf3014423280848b07089c34882248a8b1b042d88f8b0dc113362f482028903071c5f844778d3a1a6429544498e621c021d5c03f07550f660e4820c84b307a407187aa82bb4d549c18f36801b003408e82591fce01ac0ae844b00da0f64807845113be3f821ecc00d04b205e42c1806b1da6003408e82591fce05d413c815d08963fec22690290b4e3f6212cc06b04b2112c1ec902902ba11344f043d980d601b412c806f20360574006811d0b06408c1fb83d90ed2475c9bb84490336405444184770b3617e4815447780d601b480781e902ba112c06680c100c213c44d7868b1efa407c25880e3036111260ae806b20460fdc036900f00de406c22580cd0b4e26bc7be84b10bd2112428885171e6640aa1ecc44b019a03049f5806b04b20034036900f01fe0474225819b202a07a40af85110a8a01ac0368259201e0574006811d0336228c28b891284b3096406e80df01aa0574228844f00d609e422583d922ba455c82f84cd22010f6622580cd01820f6434584ec87b3112c0ae845120823e7212cc00d007201cc2c1825886af07dc28b815e84b31ccc940815d08a2113c006806d22ea432407f83570b4e096488285170fed0d5e0ae844f00de44dc22891750e764a6439987df24ca112c06680cb018201ac01284f1135e19dc3458f7d22ae12c42f48313054e197c15f8f23228d057622580cd0182222c23b815d1fee4fac8be415d801a01b4865888b02f211dc01c844b13be45f40708f131116003403690cb02f203fc225847713be45f407083570b3e45fc0fb84a507b20eb40fd928102ba0dd478e806f00d6018401283050fc2022c043914920ce0a7c16a875286af222c006806d219605e407f844b06ae45fc0fb848102be14440138019085a182c29e44819116112c006847700da432c0bc89df22fa03848eb8739272e120489043d980da432c037913900c20e1c8b38377110a4a721abc44b08ee01b486589df22fa01bc89c856b0f920d5c4f18f8f07b20eb41bb8387125d0f668ac81fb22ce0f844ae83d91ff34cec3724f8f889601bc035830509020a7a4a6c54b0359133626680cd0182006479a894c97e30b1c04d499b86120f6a40cc1d90df911de883899b11160374006803900da20645f8847721952fc62c88f8e855b07a41564819903245f24cdc00d0372008c4cd447783d211da42dc1e901ba11da40cc85b03d201b40f690d70b36206242dc44b019a0304275888b001a05f406e803917e2216c3be4bf18b22222c006817d01ba008c10681b913372fc40da899a9f83169437e4bf183722fc27c7c59706ad3bc60e380d70139235609b84d58eb61dc21d5c1c70995058e36f902708ad003622580cd0182058c275800d0b0601ac8129023089a40a20b1c163001a160c03590252046405422685a72051058e1d5800d0b06058c225806b03da09e47699007204a408c257844d07ee40a42fc8ef12006235426a81db074a4142778c061010e035c9e145f980d64094036900f0a2e12bc06680cb26ee11242f285e90bf240b246ac5a50dfa1bcc06680c11f8213b2444c44b11a917e6340867287574074006c889007a0eac006816300da17e47fc8ef10b22169c2d2910701ba07b485090cb1f8e) (q (ReplayFast.packedGroup 6 0x306296ac2c113a1409e36b9026a5a702440195145929208aa7b5d1451ed6445a95dc09525754b461db83b317114b2e1d98398896f12dc2c652c98aba157c6a852c785de0bd431952c585de0ad2961d15520c60b1c88e47a9a45a1ea416186aa939f010c4e752c1847a0aea95fc1130ca54af69a981e0a5771004019448b8916170420085e2a57303fc0af52b785f20af295ac407090d35260b6838c8d0716fc34147cb87261f2a33ac3010ce9338e6a483af19c542be1d983d490170d34405481d903a0e1a648d0af259d31ee63d8c9098cf0ecc6334d45875e3512959c03900e94ac61c692af822e1ad294fd29f230d4ab636d9026a55304fc01952a5869e0d4401952a186a64a82944c06f01964a22341c6830c654a861aa803299eb12dc27541a1a1e645448a0916f0342434a648ccf5077a324294fd1890dfe45aa282c6db0a0a0d5435a529b9a3a4cfc627529782860dca636c3b3076e31b28cdc4cf233520a60bc8828955b0ecc1cb4a63875e298a551d021213a05f48814aa195422ab42bb8aa2955f2abc2b68aaaa52b33a41de8c8298f70edc1d98c7aa5271b54946528f821e044435a528d86aa0e22638c33d067631c2941c3bd22d93cfe79f91fe8d0716fc31f8637097a0ea413382e50d064a0a945c3b31f2d4a2603683c9070d39be3608e6ea5070ea417285fd237149f63269279876e46a28adc02922b52ec65d78559176149de2d98f809ce71afc3618e72a4eb1afc3628ce0a4e73b7c0ef526f81de067a935c647210d499e2d9861ca4c747b436f4c9f8aae158c64f5259849e416e82d86930d114526924836a98930edc1e94c399872158c624512ba25645228adc01b029e3d527ecc64b1fb13c4671c85571e2138e66fe85631c7144b6896915aa17f0a3c1c64fcda25a38fa785c3091fa91c0e7e68702907320e483d4e3d818a163a719ce3d0aae38ca71ecf0b1c7932ce2b590be994332cc2b18ca08f9704043e55251a8a246ca927c55d0abe326a925c6d70d6a17262e385c890ff21fc28d46898d121752924c25d04d200ca906c6db24193b9e2818ee6a48f4d1c26c46898f2a1a22922c26906e140e63629038a48712b423d4e678d961b447334e9f883a106c6d148d191a2212274bc1b10efe15fa1b0c12f06c13a5674a8e971d3d48de19d9235825e0d7a919c55d1cb920ae0ce81de8f8f1f1c415522f84920daa5e3c7d1133515562aa855d178d47de79a91f721992a862b78571154136fe2d9861e9b5f36fc2ab8dae9eef0cec1278f76866b0cd41af522b803e00b40a74ddd8abe37727bac33b049e3dd2911c6470df946be0ef81e100a6053a722d1af1c891f5639587d4a44312fc2c3521d8a061ad290dc64d236d4866326907aa42f0c2433e52158ac6382a74bc64b1d2d2a0e0978a82988715742af8c2c9867310c2b18c32a38b19348e2520f90d21e742f6487386760dea0f1c1df10e6078a8fdc64d0cf537de00f80310851376e6fb8dda9b5b36642af8daca3f30cec3628378a3eb003444c51f18aaa38ea51aca350aae28c28f6c6bf0d8a1b0466e51e182da0e1a12fc5c304be178a4b6c00d12d947762db864b0c3d47460628586a39b1b143618c84a3930bbc15b51c78c9a40427eacfd50e05471618491b6a38315dc80851b79e1247fa5eac6510cf52eee5ea855917753ffe12786bf1ffd46d6200848a9fff47fc8d688630d263ffa8d9c6530a5539e673c91af8abe15546fe4e799cf21564704519d8abe15546fc4e7d9cfa15542af8e029cfb383c2ac8e7c9ceb38142ac8e74a1db016c2154e0d8b6e43b25b3ce0d167e157c5b34e0d8ace1584706519981c640322cac3b72346422c4308595234e47ea8cbd1970abe158459b51979c0a159c5b04e939d26157c70b4aeba32e30cc2b38aeaa32f157c2b08ae4a30b15645984cb19936156465847298e521b828bfc5591aa145ee71b85591bbd456e71f85591bcd38d671a85591bb9452e4128f829c6715646f24ddb9c6615642aa8dda9c6737642af8e32a29331042ac8c2ca28f155c2b18df8a263155c2b18dfca257155c895512d8aae158c7015039867640e2895c563186137de2ab85630aba37da891c129147d446e2b38bb4a22730b42b38ae6a223158c59f4b3b8ac62cea568c56515a144362b18bbca213158c2b28ae4a20315c438050fd8ac630d287bc563186d43d62b18c3ca1db10e487686e2a1df1e4443050ed90d21e742f550e98b621b048d650e78b6e195c7ec50e38db20e3286fc12f1401437612790aba156468a86dc5671bb9435e2b18b36a1ab093c866c33b06b910262038408a17f07ec7fd4921801a248259acb3521722cc42af8b46a17315842b38dda966b158c2ae8565166942de5a885671bc942d62599224a1670c1417250b181de49b2857c4b5097a1a32856c6571e4120e641c8880a1570cec9a4509b86021a32369c6d30bed42563e7835f067631ca849c6d70bed3b1643287be907b0e8476247e5907a1f947c1508f875e3c124bbc00d12ed422e1db8f049e4700b40178f23057942260178021029d421e35b87070df942162818032a1034d9c371507f86520bb283dc6cb076e1c0a83cc5b70d8240e283ac3b323fe20444e847cd8f9a20aa667cccf0f9d373e3608dcf084941ce82a886510f5418632891a8a0bb03e4278505ba6921b9282bc8630dc9) (ReplayFast.packedGroup 6 0x155c5044cf19ad20ecc68a4ce399e235041d78cdc98eb33646c783af1a752eb65d68c89077a33ba5d6c3b7076631ca5c9ccf1076e0ecc63a4a7194e22e2c5c983bd175929c69688b91075e2e8a531ca4114c629c2520ca4114a131ee63d8ce29593468c66c4a1594262a7a4fdc9fb142a2b4c0978ac8942b049c0948b8293f728744fd813114293ff67fe90228387038c0e1540f950a4df60978c348f0f0bc43c35123891e4df257ac7ab00162bbe0098440941b28345a5812f15dd29065208a429427284c8918af48da71714369540d81ea4c1a633c3b718cd35ee65e8d1d075e35ca690cd21198a0ebc6bd540b9b52158c6cd4a7794ea155c53b48d591aa06b24afc00d1656158c4af54098aca159c6ef4811a34620448cf48bf811e024c45f49a9a14a423484c9097130b039c28a497f930a26a42ac897ea80b440c0bd90c6a80705e484e4335867a0cd27b3c4a91ecd3d9606480c7012a024c7b25401837a083252ac3a114a94ffe1319230a7fb4ff42ad8557161d4ff658985651a214fee049809501794fe617593f781da49b29fac3a504c60b92381c3b30e0642ba091c34102460d7a9f9c41d1f054fc635c869b0d321adc30b93ef852617da630c4bd0fb528ce35b86bb18c228cc72f53ed81e23c629f5ced10bda0924139829e945328a4524813113f94fa62fb8616a7cf06e47f94fb781c2037c7db416181fe058211cc22f04720d7213ec22f04f94f96349835c91ff23fc9a247dd87f61c4c00b87dd0a02156421051e3a3c6174a9f1c6b927c3109c7e14ff381b64d142498ff2a7bf0a2414f53dd83ea4ae2195c0e106554f6e24984849a47088469153d996be155c5a853d78d72109a6eeca3d049e2ae2579cb51025e2bca558c55f1bbd2abe6ee8e40946704bc5614a079466281c0988a9095432a845578ab0a7ab18fc2e28632a7a70ebc8cf83d321670a8485953d1860a1e92203c40728dd4e5e06f9396a79f1b742a353cd81e2089a956d2ad00654bc625f92f08f47037c118803b05820c3c3d18254841f165c10753cb80c6037c0d853c987a2205a43fc6fb03c11c16364887f0e094f1e4128f84a7730ef41a18396a1b3193430f5043897e4ee26c9cd9321b2410a9e2c567013d364e0e39042958f48e45634cf19b2633c41de8c8a802b12c400a53bf81aa01da9dec2fb05791eee8cf83af0f75410e82581bb208543660e090d89e0f3c1c33f53bb807601d29dcc3010ce11e9e3b987a6a76f00dc04d415f820e057a9dac3a303c14ece79c82b4a76312ec7cf53af9e721d4a9d0d3a1061d4eb61fe84a908854eae01b8074a74f00749d353a986860e6228ac231058214529d3c02f0855489e04582c1244d4e9689c837722cd4e8e1d4863f210d4e7e30a8fa8a72b044c0b65393809a053a9c8c0f104554ce631e9338a71b0194033837ca7173ea414f5389a5461c6c27d92b8a70b042c0b74fc9825e3f227f5c0df1fd601da396c4f5025e143c39691a4a70308541d18d22a6fb128426d537b80ba09c29bac12f17694dce9528033027a0db23f6c7ed0e094dc625d8486a6d719447a95369899e1064426c67b109a174a94bd1a9252e46da9b3d2971d854d96326914b24ce123c33d536387860faa94bc3ad252d4d863ce887ca6bf0e7c0e2535b873e09ac0e2535983f226aa91ccf9724723b429a9c215063d26ae07384a5244d1e962d987950f4a26ac2ea534f80ba4aea9a6c3e504490c0e0738302a697018c9ef5349807204040dd80dd268f06b49738074a68b12a41fe844087c704040f381ac87bf0f8c1ef86fca68711a407a93418b3633d27abc62f1ead4cf607784b524da008424353398b7e18ca868c0df00ed40ae07f84fd0a35256e4ad83b712553f7e8688fdf20551336258822f09994cce006896aa65f18bca37532d8dba1502995c55d0ac22332979c33b25e54ca619e8398a64f261c2ae855f12f54c862ae890ca63f15744c34f079e0e1b8298dd1392633145c89f531780de01b4989c6b10d460e32987c33d0ec53cc680d85e92049069e01d8f31034d3bb67768076a61b0d0c1d78378935736fc12482a105c9261e4c3856313554a7636c8fbaa52f0c141f5443d845e10f4827469d8d8e1a72240c03f09013d262518f488d2f05dc34b5231874e4a5a85cc70f24613eb62b290b8813f036404f479b81ae1e6a0c3c10b030d3b760338edc8cc7023433147f780ca4a72393c1e71f59002e032800a899b17a439384cc8d2f07a495c432b88a600f403a400582f63d2422891d70fee004c0028696863b0cac18e80d0a617016c8f4814aa60f01340424ec7874a3b1a653ccb90ac6329a981c3a50df94bfe1a8836c87af0c241eb52f5867a4bce0939204960f2c1c2b38ca6a5e30bd4a3b4335866a42ba977c0c3018a19c27eac3b31fa94bb60b4838ca5d712ac2a99008a55b4a849564d658746087469147a98f5235542b18d64930b155c2b189849df3036477c438b8d621a8c1c552e7a4c21cd2969c3a3043a0792520c3b3148136b66d6855d0ac6367a90ec3c90715365e02d814e99c7338c6cb517fa59e01ea80ac503081539be36d921c93c327847374fe9874e07940f0813f25a53f8e2b18c4e8f53155c8bf46ed9fc640547f490068b031bb43d485809923324403d52e3972e4b862b18b94a5bb158c60452db85820f4a96bcc1b0ac6))) (q (ReplayFast.packedGroup 6 0x14bc579832d034a2b9c9ec8d4127fa1afc37188630f5e1f3c7628c750a9651d20d2c32d15e614bc1d283a9034a28d4100833525ba08042ad94d518ad0cd662694d5181506960d28201024e0cd49fe41a59626284409894ed1d8a06945494b138aca2a746678a58865b0cb4574c5650ab638fa196c3a9074a0cb4573cae90aae2b9a196c3a50a5e0ea41968a09a30a2d12196c55716be2824589832d28e6481a579c52f07520e8458d8af316312c6e1d083a507522d0458ccb1b0aae2c625a0c56514d2306c67492f51ae12bce2b28d72947b2d4c2b18b40942328445798129024e3132508ca9d142204c451e54f18aba2d4a5b2c55f0ace2d92a77c3af27512c2e1d983af161545568b591550cf245ba5bccb790aca3972762cec529c153b6a768b0f025e27faa76c131024e2962a75d09d220605dc86354e98526090c17154e7845e4f14a1952f58d7e4bd2a72c73705120bfc99c54e3837642ba63ac3b310e92eb65d68c74a9c30ecc99454df8d4e1a7c35686b32851537608a8172998b1b1435f8cc4a803079ca0054c98d8e5322a4bc20929a94d260f39348a2031b2488053cb81164f2a181c4a7060525360f9894c9df307c477c500989524022a15c48f284920f6374883ca4bf128ca1543838706525a2c0d25f0b014e8e37493a2a75703549d553bf806e4efaa44c18d27213d5e25e8f5687c706ec1f149e18dba2782958c4692911370e3748d289b7b0d54958486f803a21ba405c6bb1015278635f89e09b6f36dc6e185711b79536e0758856a09b03ac82651fd80b247f2a00c0d72801057e0f7815ea4ff019c93f54d985864edaa6bc057080210aa771c2fb0c5e331a599c0d91dc6026a352c6a516654006800917ca9ab42bc99dd33b23fd534e261867ea9a30ebc46d54cf82b652028a8c3a3066208641f94397a6220e5a46dc34311b53c2629d816c9d773c24370482b823a20aa468c44d1d75056632888d082af05640ab92569fdf1ae47f74ebda61a2d748cf4ebb8b6217aa748c24f1d213ad68a8906f05864582758ceb11d6a195c75d4eb18c9a19447584eb99d723afc3258ebca80b501481054cda21e434c0bd902ca78b1e3497293c50889532e40e8652a99316dc32b85eca98f07b40f58874a6c315042728542a0ab16c482a93611e9d531631b863129870bec33948d191a219ea426c65110994c460459310903f169c40f54c181ee08aaa5fc05b23d2053aa5ed0fb218205ec80d42fd853e0bf414454bb82b6431aa5cc651236d50ee31e943aa7d70d0c42a47eb8b6221e443d84e70fd64faaa5bc4a309b54f9612784e70f5e4f942ea4f638b5e1a3c7b18632a96b445488e8377217952ce2939394a963118c21354af9c26158c7264e9f9d3e36cc20c8de2a95b0cc41f954ab88ce13a233ac4bf08be524433a400589460012a54c1e904190ab60bd82aca69305f49a4534d81ee4d32a53c709073e0fb2844c05b211210b2a52c09705863daaa51c01f005a052aa50c0c3044930ae615949f984e1074614549d80b61322506ca0d293a04a40988a38a93b2a5c0938c46a93703ac05754998c9a36faa4bc2fd0789353e1d783bd1a9d525625a84869e0312ac7804ff5a88a128c7fa549383c2014c0ef4f67811a3d9a842c2a523b9044608890848f83187c3e08396907b18fc41e50b180a642c2a48c70b1d8132166368c84a91f18dca46c4bd1f3d522e31d863f066d52260cb940ca0ff190c132907ea90f0ebc1008f049d831ba47605485883a174aa41c39f06e551fe1cf935f00b24802809c34d028a0dba6a1c34d1a853e461008f909d070ea40ef432d8d7e1b0474486070d7e51fc741868f1b860cb480954818dca05fc3b5886aa41b0d34906547f8d7e1b042fe8e88a8fb0e9413181c49a670e7c1a6935f1a660faaa3dc5631b390f5e18483d70faa19f2a3cc5631b5537ee2b18dfaa8ef00bc010814895e351dc094812f15e151de5a78127189551d6a398b45024e3102a39c129025e2ba2a36c09509760342a35c6f30df60faaa34d0cf214a05e48145465805e121a693c70f0746349aa31c64309d921362d8884ca6071aec98154618c9619eaa2fc6450bc551763249338a8b7038c9125459854a4ee2939d2730335515e2d99038a8ab0cec7e488632349514e25281f90fc1298e0ba814d0dd9294e07192e89483290453183b7077a294a9e4c1c727910fbe1d183ee8013129406d84930aa606b43bb927b035e1d1423d80090139131607284c4a89f0e7c900544d8cd619cc25e8636a897167c2c35449807a114ca0c54478c262032a22c451283151060ba8652a87f034c03b543b8b7e178a23ac0f90d0212e423a5439831e05b2a1bc1ed1e5d1ee607d87b88b0f12ec2c354358b221362a19c37704ed4db60f6936ca863129c974542f8bd2110a3dcc2f50f71002e0058440a85b1e3c26c542b889a1d92a14cf39057911d62338474a84f03849a5542589420fe423e48538cf2214a957c115255d4db6252936ca84706e40da542183d61f82a0fc08b25d1507625c859b0b19490613b924127353bae41a8eeaa8370074774541981c201daa0bc2c10625081e0c88206880f12ec2034f5981163d62a0ac0e708a20052a09c2d924dd50462cf852a8be317cc2f852d186d6480402c814a9bf32cdc2ad8df89ec3190c19493f49b27364c7b04d41940a) (q (ReplayFast.packedGroup 6 0x37040aa906b007e070411481350eae0bc4056926505d23dc41c181ab22990ba60e08101011245ac0f8882f229a0b343a88f1f05f6457489e8389019e462406c80670db606c42c784b3230d08a634290f1038205d4114910b02fa0a6c81442298d0a43c48e794a1044a40a478f80d301ee45348ae8ef929b245ac3a18383261206ae3ac913c815710d41cf83a500f20b4c34290f106b24294114802d005e04541b7815520d602ac1e3868521e2070401f810122d607c40d5877124f61d6c3a2813905d2453477c915d052e40a406a856301390ba60ba868521e2022416687511e3e0bec8ae913d2312036403381b109661e148c341ab8d0a43c48b581f1066a06aa055c1c1007e040409a8757015a02ac38e915c81570704080803f026a1d6c06c80ab058645343a88f1f0ea60bec89e916b2312019c0f88f43096612b48c39371230508a621a839f00f20b4c34290f1214a0ba40dd81c1221641ac07582290ca614c40b942e9886a0e7c16980790ca605d41748067118222ec45c913d075e0e0c8b542e9886a0e7c1d290a500f20b4c34290f102020d641b2836f02aa41ac01f860f026a02ac3ab875b015a1c748ae82c3229a08f478f875305f645ac8c481f105d23d0a38ec2cd0ea90d9621a839f074a429403c82d30d0a43c4080835906ca0d3c8928045026a1d5c17880ad0e721c74835931d20524e5c8ae92c50eab453441787a28e3b42941ac807905a61a148788101224a011409a875b0e8610d41d2860f0e3a02aa21ad0a500f20b4c34290f100da0d64900837306da14d41a8843522ba2dc4166828b20d6453489e803f038208dc033875507ea49223aac10101121c7c17894410269183e06b80d52216183c814443586e6098c21a40ab820207040554435a4020db41a882d3086a45ac32981750d4e1acc1b990a500f21a14878810106b23f3c7e88155275e41ac8a6803f0382036416180aa886b0db41a883732402429403c82d30d0a43c4080808906b207c47b7815520d600fc0e080d91df245343a88f1f227a0bec0338653231205d409a87570fc20ba6258917c85a710d4169837304c60552169c2e922ba10d416990cf00f20e941cf887710be4c748928dc1003a40a4a3481b521e21d541e3916a8eab4e5c399930501be3fc489e8751229a08c4160880685d310d48678079214a2dc41b9836f1b820e941cf834f263a4b14a34914d1dee45ac1748293227910d603c90a520d610d4892837306de37041d2839f06a20d3c0da90f103821d548ae92c5229a0b145658acd159e0ebc3d1cef722d51d56852906b05a601e421a836f06a206d487881c10d4e1acc1b9839f074a433c1ac87a3163510d613190a505a6433c21a915d059a0a2c8a6913d0eaa4954174916a8eab0a5ca344435a14a41ac01f82d3219e01e41ac8305086a08f43a88f1f0ea644f4061916b06ee276487881c10eaa05d43d18227073e1c3c1f5475581fe23e43aa49d980f2493221ad06b00f20b4c8528359229a10d40e0924d21e117762ee842a8f4705d498a9468886b0b0c06c90a5007e433c07f809b0e861d6c09a817528d211b49f642d3a14a433c07f8359221605dc0f4843505a641aa38ed12506de1114162834f22ba4b148a64435886a0e7c1d2910b00f20d6498e902902aa44941b78dc1069e1c7406180ed056a0f148ae914d22d60f443d1471d886a0e9403c80ae82ab01e402a8155015110d685290cf221601e41ac8373086a41ac02a815504c602a221ac1e902ee03fc169c03f038e035c09a875b0e861df44ec415580f203ac88590a501d240a40be803901da4574069835902aa433c34290f1020206ec0f38135247e0bc41e783d10e7245ac38e838322790556075910b214a03a4814817d007203b48ae80d3018605540cd8435073e0b4c22580750e664a041918375078a29048b5466d8c2a1502169c0c301a603b48ae80eb221642940749029007205f421a839f02aa066c1698a6507a20f248b5443583d2429407f835924020db42dc90f1037648fc1e783d1078a45aa169c0eb01d2442c852902901a6030c169914d0116018c21a8733016110d60f492810fc21a5c21a917c816300e406e817d00e501e60dc90a506b201e48858b1f205200e406e817d00e61cd491e813501fe0404867922921e101e658f83a706da0d441b981b9214a0d64814806300722d04867946901fe04d43ab82f10e7201cc03c866d01620354006915d20d60b34145808f229a44f45a8924896833b6c5a0818f257d2d061d3836d06a23b6ca208edb0a6a01b485290f10202022401c8063074e0db41a88373047e06e41ac81350eae2d0406a80df20d6457402a828b059a00cc89e914d16a30fd47a54b41a14a0d6401c81b921e204047c68134963f0e9c14d8372963703fc06c803f1f9e3f4409a87570eb64a043a1809b058645343a893af227a0efc8b54b1981f613c2589ceb11d712c2e8049399268912ee25d9211005e51c257bc3a9167e0ea42b18b5095e716c47c04ae9813e4aac9804ae798ce33f251ec3f71fe906960d283a9166928ae1e482f32135285699d83d494272ba451e47a7942628545a98127189d1d9e58c855b0ace3552132c6690ecd069629881a484b7096c13280328423038c18787a704210cd65858b1f077a2bda196c32d29da28aa196c1270252302a0d2c3a9074a) (ReplayFast.packedGroup 6 0x41443208b2a901347fc36f86c3139919062b188631012190428784f513011906434872b0ac6103403083a305321c3c18288890bfa1904a1d89910cfa192c4ca4221873e1c3c11083ec836703040d949378e1e169c1f94915926e253c48a426d84da0bb24a7c0610e1e0e7c06583eb02a2513c1e646bd8d7a3eec48b4937929e01ac4a3806f263e1834303829f136626dc12490e8922f1b143608607126d24564a3894f12a201bc035829f0c1a181c124891521d2245a4a8c947129e2544037806d00d625ac1c3829f0c260eb430686070492416c4f489ef20c2279a4b5c06f00d60a7c30686070492256e49990e9126d25564aa89b292a325444a34955a46a22924a8c6c50dc6218c3d7833b06ba0924037806b053d0546030802300321c3c459815102960e7c4c4494f92da01844598903801a2594462c565118923c6030806d00d608840cd48b38e1e0e8c47848ad825e481a43ec8b1115a22cc83088a8855305d4595800d12d60184060806d004600640a78903264e21f4097821d08e60aa24a0c19d29dd24ee32592169253499439990d09243128c220491b875e4b6c8cf49118d82192c75d489d87521914843412d816a01d2030c061025a2284365c6cb264d221e299895e8d9714e44af467581ba037c840417f83da0832096c06112be15742b189870a722272030c95f0d962554036806b004600640ba806102fe053c3768fb1250a167c296812d1232272c09782a9a0ee428428b90a6825b01b4035801902ea008c0a7852d0dda167c037812d0cea04bc8488563055119d6035806d003205d4011814f0dda07ec0378674825b01b4035801902ea008c0a794690a5a164422586c52346218c43087af0f6248dc48884f502b6146c865900f20ee12bc096894082ff01840ba895f08962554037806d00d6008c00c817f121a053c44386ed1f6207ec942852d28d226948d2886310da1ebc3eb83d5075a0e1c49491f302b60ed409590cb201e221625194268ceb24044888387234a0eb4666417f8d9626fa030c955019601bc036806b02fe52f47de894f00c2270c33a89290796248233ac06f00da0e1c94e83ad12e226da030c17f00d601b40308fdf129e05d47f38fe51f7a01bca5e86bb0d9625544ee80cb110a501443a83cb0d4a4c5c94e880b13e615042f4867529992216037806d075a0e1c4428c75076e246a030c95502ea05fc036806b0d9615ac4b9854112ea16b49449005280a0184442c93b075e2542030c06d00d605fc4aa897302ea1b2c2a0856b12ea4a242d69005280a3ee42c8895f0896256c1db88850ac601824bac46712bd25ce4af852d263d253e365894680c33ef4251806d00d6018428b857d201e42ec06e91ba82ff1b2c0bf8947937e158c4ce49418ac612120bfc947023a07ec4aa894f12e61b14371886b0ed605fc0ad908f128125ce0608175045614b44af494f83f62554037806d12e624a42b18924928f03040ba8225045607ec4af86cb12aa032c76d852d078a253c4a3891b29aa24ea4a3c9550d96032c1e2894f00d6251c38e815b076e34824a3c06d128e431c1db8950929f01b44e5894f127227e41d994ba92e70e1c7dd83ad0d7a33ea4b8c5e9235125be036806b1ff924861db940490fb01b4035819b0dda47d23f5c537264d1b2e94486ca8da716c427a86cd0836478a365c6110c16248430a895500d625dc365800d12ea25bc369907b10fa1cac33e83050c0a1fac4b846d380de1924328864d12e21b4c4b949778c2a25da490c615124122264c6888912c925662d8920e92ab25642b1895492571b0c362892a959b0a3c9f446378c6218dc17d93b285f30be4a6f4a65819e0f320c2c2052102037c0c242d38c960b4c33d4851805e008c76d88510389276624987ee91f33a0c0d148f587f23d42460c09101a122ee0de8ef8917322e483580e720bd22e606c80db22b921de37886f907e5217e0c8817090a70b04829400b95ea003c00543838b2e0e0a423c6c3198920ce20e8f14905f39bc9564819842e3a0a403c5671bc51e8e253867909bd09962df826529891d66360864b241608a48748ebb10d2145439580e70cf51d5e1f192e701611d5639b86328e3b500c810461d874a3dba2b9cb65167a158470544ad897a4cba21ad25f108e09ba19ac0931de90aa621a90a7214a1294033844b214211b480380e105524264a0a833521521794230909f07ee00f4a248ff5090a1ccc39e92910ae63cbc3c7941f2146136c84b867710190aa607084a500ce112c30e84d90b221c7425692df26ee1cf4154907703ee4f0c0018076855303dc0338f0f1e1a063c1548227045642741f381f91e52507c043808d212e40dc8518f1310311c762c880f700ce144428b85730ada41dca1c818f01fa044c113907d0372022492d461d80ce1ff43fc92df095a144428b90772872044c83e860f811220ca256c44b0eca118484f4435a14a3e3c85384a50896420c07284d90ff21ff496f81ed00ce0e0c3f090a3001e10d4854942f214110d60459097001e429c85284a50896428422185e5288d0e0e25080e5286e23d21b2cda11bbe106c708433588a22fc2174c56f0ada36ea169c48f0c3908a69058c8723b905560aa90b683572bc45078131147505562b291108157129c4294079a14a0d6403c82d30d0a43c40808435074a0e7c0558375069a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x385a58fccb5160715945814b1b86763d6a57cc19507d92bd61d48fee95cf068c0f245558aaa2eea43fc57910fd2b3e947814a956346a48964a738ac637ba51ec56516b528b62b18e26941f1c3c8d84a0b875a349a4dfc325116526e64df89b8930b26142ae921484db19141364a01874e3992282c6b90dd216fc28249cb939639624fcd1ff10da1f5c43187bd07663cfc96a935093e725d44f7d0db169127b65058565152927a62b18a8693cf35ac2b18d5a93bb15942b18b38939b50245a549cb8aca2dd24e1cc370ac6311a4dfc55d15611f362ae8d148baf1f342eb49b99c0e158c72149b7803a4a1a4d9d493250e4ed24d2c38d133b0d340b6810b06d9265636e854293234424889498da1ea313a4b7c96f1ca1262636e853c930f15945074985a3e2391a4c0cc4b12f7158c61d422384460cc418f497796ae159471449758aca435a4b9c563150925c62b18d5892df158c70b496da33a39d24b5c3b3235125966c58ec31b1d257e085838c92b736f46a4495584d2404a4a8c6bf1166349c18283ad0dbe21d4434856b0e56534c85c48b78a0622da4a7c2232959251e4c2867a928747cc61c456f9b6e15bc2bb8db8927307b425982050aae3a5a499d21b058252621f7c70f043a0fba497c70f131124ae5ae91f89233159457c4379877a0d0c35f92792346423c431886110da3b540f687bd0f6e1f5c25993b906f24d440718f5888bb193422e46678cce19a40684917922e246463f49258076216a48cc9171a9e339248bcae7075e319c64c49159e720aea486c5671b4910be2178b270ab22c82482c9050ace15846cf49059652157c5904903818a0892480c0cb0c7123ee47d89010926123c8324901a2e6126c83448fba0d6460c24b917491ef48449da48f181e60212476c29b24e5239635785f691c31f5486f48d9a9460dc205bc331016d234e07680ae866b0924768400d801a0cd2460c00d118120be006882e919b00348fe425b801a096a462c00d28d9044600681108b9300342e448b7801a492a458c00d254d22a60068eea914b00349a747b9801a1ee2451c00d1a3d02de00680b6863b003418e48a1801a4dca44cc00d25e1225e00692ba912b00347f44893801a4a92448c00d254122360069248884700342114887801a3d0243ec00d1285202600689b8823f003408f4261801a0982068c00d01a1138600684e08067003401947eb907620c23eac131025228b23e0c41d14e51cb62ab947a8d97158c6a546bd84923cea320c565164915a62b28a00837f0a943e0415182a236ca056c34329de0ebc7a6872707aa041c0df81ad015a15a2266c2a10c65117639593d10cf910be2b3855b1b390fc61f88d9d0aae36621f8c55928f10aa6425921682a3158c6d140cd8d6a032e00683f0818300348a4409993361f5490b406f85425172036c63f0df901ae0e5822480c3145c21a4025801a051c9544023821605b200cd2af02d900360128061004600347f6839f06e64c9c0a880190a7606cc3bd400da64e008c297800d264e008c3f5853b00d500960368025004640f4999406d8fd6008a012c0230fd61b2c036806f001a00944b28061043a2312037c5110a7d01b6365800d0a2201ae1548898804f16dc7ec402580c2008c384839f243d008e0138019004610bc306895e8047245401180cd01820a6403080990746245419283cf019601bc036806b004a0dcc85e911520320ad40bd911721f20f840e5911d296a0e4487040c192be008c306891505320302066c02300c202641d1824906e600940658915064a0ad432080cd08ba0f840fd86bd0a8214444c3806f00d6257c233860d018204749af844b1f6a20249d2872d06ee406c89e84cd226d202648a8061064a01b48619481207e0b1447d472da04245948b584cd807a28f2066c023049201bc035895f0c1a0304225806d12de0334a5e84cd1f7903364af806b0c0e033403694cc819b018448a8333019a46e235ec2490046018448a935f013206ce9c38d26818301844af860726be190445888a1114a22a444b88950d7a16c4905886309ce4fac2848fb28047257c48a8061064a1904306802311222294449824f0181008e4af84670c1a181c48a829900321904011814f01320184192806f00da01ac7f3946907c208741c38987036627b448b86df10c61ebc3969321122a018419283330c820cec4aa824f11ee1344472472d920224cc12788e0836701b40378061122a00643208023029e3f9c1f08387296a256c49c40c18c8222c444990ab10fa225204cc0992656261c29689028133245403083250c8201bc0368023003220240a4888711463f9c1f083871256026447088d911d90266443806d00de018448a801900461904404814911463f9c1f0838700d606cca3480c1064a02a4446903711e2026424d88b711a61cb446648f193022414492945512f5228e44386411012228c43ed31700c201bc0368387075a2454199864110fa1b642fb8649125d228e45186c3112a224c19d888d2409236646c88b728aa233246cd2f30aca2432443c019004619044048149018224540308325015222c447d88d91232049c443903690132454030839f1012222614c8372910f02644ce48098c82008c00c814a899b0fdc2664641a64e245403082990c824d7c110d387044119064a3888710122454478811d0a72) (ReplayFast.packedGroup 6 0x83a341c63f0d05009e366802694db35b47e48a6c963f49dc9e38c2c963b246c69c4b15808a1edc19d938d1ae1104620885b50ba52c1e62d8c0118b249f460f4adb987630645fd927d18792b2e14c88b293ab016c3bd4947a70a05bc1a88d84850b0a1418d829e8617180c185894727fe275468f8b3493ab0c2ca3e894727fe21ba4a3c30b0dba251c131861d064a262430383a50ef622cc2a3498980a60134a74829e92cb1b5c35885f685d70bb4175895186360af24a3c995061617f430384271d8e51f41a886b10d4e1acc301886f12fe0094928840a9267106c20c8a7c861717f4185486f9b0e2cf2185c603061516be20d841919fd152663a8ba4873b1aeca4e924509910c2e2a4839d1e660c2c59e4549873a15242d7839f128d16be1858984873b1b7449986d9069a0a1c1c6839d073e4d7c437860725a2151c4eb8c5c873b24cc1a686d9050e0e241c683ad06161aec99a839d133a05b44ad83a7021616bc6e082491ce646b46c68ab71f222dba1cec60707391d8e2d9914b0a121d8a499c30b24ea1b742a489650dbe218c3de89510aca06cc49949658c0e151a2a4c30b0a9124c62b28931076e39822a4d2750dc2218c3de89510aae15224a8cd41197524ce58b8b7716122b6ca2c8b7a8b7b01242de49318aca3e4454d45c99ade32ec72d8bcf1672346a2a4ce8b1b06332c6958b3917b90c2e18586d9069a0a1c1c483ad0a923ccc5098f9d1675171e06383c88a930c2c1a686d9050e0e241c683ad0c0e44b42e3839f26be21bc96091a91f3a21d432492110b9202544ea854901411726a3f82870db217242fb45c7a25a0d3436c828707120e341d686bb266a0e7400c939502da1abc2d785c7021624541e48dc1019e09248ff8f9d10ea218c273946f0baa02842a48e7e873b0d3436c828707124cd49ab894907920e740638711869a1b64143838d0d7605a4773888c873b3704983829e8617181c2f283f1073a24c4185839f0a2b251c4c4430b8e22211c1858515108e25946dd841b1f2a15941249231162a0de458e4711908e24cc1cf86df10c6139c3888947844224ba388ce93166a1c4435ec6bd246124ce4238b411a8a32f49e38cde92630e744ca451f8dfe147a388d2331d350e763888531073914565838cb919aa48c41248f94861747fc431883b0d7e3e74326921b175a29c46df830b1e2e0c241528514873b1c4430383f10bca24c41cf839d23fe254443184e71076251c5838acb163e24cc79d494792a21c3c1e78b27128e2cea593d2970c9a2db21ceccc30d8a1b7c43184e70f7a20ec4b7839d16f206ce0d988b2873b3e1468e8bd106860a94522839d0aa238fa498c5111b2a47fc431886d09ce1f5c59389311b7231dc6468b8e9b733e146d0cda1171924c65d68930964f36548ff886312ca36e46dd85571b020de46944965a3fe21848d386bf175a25947ce8b269b2b2d046a28cbd19be106c80b4d458d8a1b7c431886d1b721f5c5f98d451b2936e63de84e71f0a36e2388c6d70c0e1b7435d8e0b166a0e9c764814324621ab435882690e2208540f2928725de2b32388c6dd0e2138d67998b349c17181c9e749958c0e2652388c711244532366468e0786124d426a2c30907a631246a24dbb9cba34641bc8d6c9b73317c93e8c7e9b4b0ecc7ce4da19906471465e49478d8a1b7c434872b10c620ec78b85b31f3a193490d90d9077a251a6cfc64d109621e49b3867c9b33193490b4b1da2962c726c3cc6716761d9c93e8a1295972e342b28aca963b2c742b28d6c92cb2eb44b240c1912603026b9c21d25a604349da4d71824216f26a7cab514d6486455d478d8746085493945bd8f6e056c1be822f04061e3438b85bd09f61d8a541c55d0ac62a0a62fce5d1a3a35cc8248bd0963730e4610921918bd22862b18b1b150d0306450802d01812d465a88cba9a83396c7308bcf28b2346a4fbcea71d46315c75649eb93ee32fc4f54c5d874e08744598025064a0cc40178021250e48440f047d398ba30e216cc2d90fa534d61348145290531fe63f8d729413278c5048d2f8ace2d362ad8dd8967734bc59d8b4c9a5f15942b38de09413278c5044b3d967a201a5b2cb651869347e1d08325125d2db6725856516d933f63268ea480c345ac8b390c722ca418c030916c8eaf43ac8b4902122da440c84e85530ead338e1d480a720fd2e4e5c98ce299cb451c71a4cd99a2a33462b18d04999b331468a49dd93ba2732662ccb51c962f248248d6897e31b045f84b4196823362621c5b902a60db2619cc431865330e6568563197932666bd8563195a32266b083af1a19321e64185631901051e9278ca0804b051c134825d0049051e1d3847906e6051c4494025874e0094449836c93fb29242b289fc98ff2e9c67494591ad931d667394591ab923661a788d898cf319c64d856715f9319e2b2856315f5315e32b9278989b0d0c0df4bf18d861b146614be39c3232945df8d5b1672341a5ddce3d0b592eae135923096eb2eac6c5945919dd2d962ac8c508f9b1f346974807900e2d3a5afce991b0e33445f18b391a692d462b18ca8967b15942b18b3c8f5b1eb43db91ea9683363c7548be91a762ce61528810965724d465a4b1b8d8a2c6a49cc9711ad124d62b18ca2926332245268935126232d46398c75292e535449c91a8964f0de469c4b21882e)) (q (ReplayFast.packedGroup 6 0x3e0c79d8275170641246054275a1aa0d1a119cd69174e435460d4121802e08cc13a8ce50a221b1436f886309ce3cec7c182bf10c21edc41d87bd0f5e04841a3c049197e16cc362833b23e6093481c938d07f60414390871f27061c942a6854f148a53bc9aa427584ea46742968e4084eb112c36286df10c21edc431883b0f5e139c28885b3197e3e0c79d82750a5a30ca13ac0490d8a0cec8f9824d20724e3408287dc84671b1436f886309ce35a46a892771a9a14b42af8d66830b0ca43218b04802f061400b8ca6830b061436e81fd8c1a150a0c2c01704660c2c5f886df04ea06140fe85631be107f600b823306162fc436f8275030a07f400b823306162fc436f8275030a21843db94d105e3158c684418597e21b7c43087b7030909d64318bf11ada36446bb8d8b0b6213d49f58cf28467005c65380170dca21843db886318720cec53681850f5e48dc0fec5631511061654c8e2d29a234620c0c6dd0c26150a0abd277193504e619d91f31142142c83c412b8faa238457140178dba005c2a14121963e30a200bc0170c2604ac1dd830b0242112c3068bf10dbe21a4395879d10c60d6409c84f50aba158c4938ca9101e328c652822928c221548a58415083e10fc11d84850a1a291c43687d710d61dac2798157030104e65f886df10d21cac3ce886304ea3302095c0170616048465b85b717e21b7c434872b10c620ec3098cbb0c1a32d464d82d32295005e0908017195e158c64e401782720484095860d0272184c1dd81210896181c27a86c30dca21ac3b588690e561e74431883b19963c5c2d9914b197e158c20a841f10aa2fec6548923194a0d6c11983410aba10fca308185285a005a09cc6c30242184c65d81390c1a32d209cc6e510c620ec8a58c9b092a499c3268cbc8257158c523412182720484548856314fd04861dd91a310c6139c41d88690e5604e4090830b0c2607f4225860d06b2468c434872b0f3a218c362812b04eb20ec78b85b32296158c20f8df31bde24ec114864b084a08c42f59345040b09543c187e883fb38bc71585b7127608a44888bc505420c149fa8dd70c8a0b4c7c18e288257158c6f641218272468c43187af03fa04e48d188630f5e30fc86691f302560484102860d1c5108164d389a30d8a16cc8a5824d20720fec00b8dd70ab214020fed2370ac630ba09cc3bb234621a439588631076139c0fe830b0272184c10284f50c1a27a41ac91a310c61b142db907927d60d1c1a28a5f234621a4395886310761b1478b914b197e158c20a841f04ea298449d8a1884eb0afc12a889b086d081654b8a9b0b6e24ec1148911143a0a8418293f514fa19141698f831529060e2b18565140504e6309813903fa112c30683bb234621843db830b0306264c1028cc283070eec8d1830b10c620ec0c189eb13ee0816362815b234621843d884f50a362794257886b0ed6452c20f850d040904e61dd81fd0616112c309860d234621a439588610f6e5344178813904e90bc61d28b971a3624ec68b4275a34621843db94d11a2e1b140ad91a310c21ec428d851d095e21ac3b5818320f226f472683391e2e452c124804906e20474102413986b2468c43087b70d8a1a5427e938d0272264c7248f170b7a452a09cc6c502b6468c43087b70d2a0df427d84fd10d61dac0c18275027226f47268cb91e2e00ec33a8b8e8273060c72686c502b6468c43087b70d2a0df413a88690f3a10fc9c684fb09fa21ac3b5886310763c5c8a58cbf0092081438f82f1027107f60fe84f512f6265430688db1472515c55948db8b6e236a4f3cabd14760cec83c497b8c2607f41dd89952346218c3d79237089625ec0c190f691b740e42b18a2e83fb26541dd91a310d21e74431883b0f5e1b14225861303fa2a5c54d8a310b6e192c2128911067643348f990390bda17ac186822f008a13f42898b79076a3d320fed1a310c21edc36288db0306264c58a8c468307056c8d188610f6e5344435876b10d21cac3ce86c50b6e10fc49d82290c962444a3085ed061a019c13a815d26aa07f43cc94cf03064a4401c941891b7534468d43bb8dba0eec2a146599ad635bc0138d4c8777321c4ca844b239a1b7c434872b0f3a218c41d8613265a16441dd8d631aea35e42db864b084a2444a3085eb09424d1407392df0ffa158c26c43bb8c26473430689e70dbe218c2db865914d20eec6b484f527d633ba1ddc6df10d21e742db864b0bda019c39594611222039c114843f10c21edc78b8759244e0eec46d4a699ade158c6af46598b6e29a45378a6b09ea1962500c6bb1401334e6b185631aa5332e36f88690e56218c41d8cd31946335c5f3c64b084a124433d4b1d963a2f9a32cd3eb0eb108160ad94cf030207f4102934a887f16dc32c843f0bd52c5643187af10c2433458a91f299872acc73494d11a6d2c1617282ed0e6e4e2a57fcb0915fe009c5824beb9d5e0c245f54cb984023e441bb8182991b16dc114864b12220a842f6830505c609cc9c548d18c962344a304851874e21423d1c0e70f45083e072820e800b03740024c778e12295263ac38129b93176257927e82af01940ab410982124e2262cd48f0c6510f6033843c971f018c7764b7980d23d9a5bbc34d25a12dbe2288ff496db0c14a524b4181c65082262c1ed098900260f98008964f48b49d7420f83da) (q (ReplayFast.packedGroup 6 0x2ce48868cc485cf0b9c57582e706fa005c0ba91971f5a09d2173c96d03720df400b8175186609d63628f17229601243708863107632fc2d988610f6e1ef43d7833b23e6093481c83fb271a09d427d84fd05cd14063e68b3917c110de05f80c7066d04861d286430c3a098c1948ec7028a0bb4090926c883f16cc27388551e760ed619c922e86fb1d9c00b837d17560a9400b837d086e1b1436f8863076a14043de8563083d14063de8819033a158c6b0932519cd0ed636286e1023a0ed221bcd630d8a14e430486df10d21e742fe865886fb0df400b82a50a721b1436f886309ce24e47c286ca876b218c3d791f325ad0df600b82a50d8a14e4412837d1ad10cbe5d58016854b4b246b385631aad061636286df10c6139c35e4157876a21c2090c64301860cbca6f82e4802f0484653812118ce048400b830b02ae0614931886310d2218441d872b234e10dc152854d0a02421418485088a032e445388f9c854b0a9463c44379716323c645843718c906160ab8017061604840c242a599b633841d990ac830b0afc93188690e5621848d38185054a158c6548c69194a4a2c65642a5997632dc635928b1979061648e891f191e125464941578c12048400b850102ae0c2c64f8b8d196e32d463586e5054a218c41d8dbf0cae32f20abc70b0d761cc41948643078e324200bc121002e055c28d8185180a300c6d28bf6830b1b94434872b0a9236842a68185142e27e4528454d9712366463e4549949e31e40c28cba8a372fe45218c83025e3d746324185825e3d720abc60902ad005e0908017034a1b94434879d030a055c13386450bfa1834582830516a247b46468509a43633720abc501002e048437288630f5e055c65a8c01149a04bc84a41578dca218c273852d07e23e140ab45018242051a0c2c6e510c6139c0d28609030a092479d8b2a892b193490d8f9d238e4d6433d42f18aba3822090c1211e2108ce1fb8b6e840b0bc468c41858c06061209ccd5d0ac635b2090c6c50a0204e418582050dbe21a439581210a1208cc93e84951396159449d8adc846724c411945098a021d9a090c5010242005c13385fd034a061443741ab83562bc454d450182421b1410286df10d21cac3d4813906161404284927d092a155c5ef893b1d11142609082050f5204e418585010a12315c1bc8d3e8a13351c59c8bf48a0309ac1d386c50dbe21b43eb8861234e21a439588630f7a191430693d30a0249f421f85631a19140615f8d4709ef3cd493c8c572116312432d81ed132627c4a2d443f9cb236d43258f691bcd04e63d48205024204e42fe86c50dbe21848d388690e56218c3d7843f24fa125427b8b1b12762e1a27bc33b23e648dc2859079158112565e8893b1cb110fe24a91f3084a48dc28589e6884b398462b8e5482731ea436282050dbe21b43eb8861234e21a43ce88630f5e048400b82670c8a17f40d2860d160a0c1421f81390d8a109424ac7d320f6318a21fc6c5189239646468e60884b323458d4415974e35bc6b5908519d10b4e2699460840b1824090c205082a048436282d30dbe218c3de843f084a0c2c27b89f7209249f469d44258d8a1b7c43187af160e109491b927d156d10fe36286df10c61ef424a42d3840a105409086c5002e0b4c9e383f1234621a439588630d8a452c2d9843f061614b42ae8b5f0a124fac698893b173510fe8d188630d8a452c1fd85b30aba142429693eb181d10de1528228882b081409086c5082a0c2c21f86df10c61ef421b849489ef2f9462b8be8892b2dd46c7443f802e0484102841506161b1436f886309ce3e141f8852d0d8a158c36f88630f7a107c5f18c570aba383a20fc5491ac1105609086c5002e144436f886310c221b43d791a70fae107c20a855d0aae158c2128f3524f2196c8458c49298e038c2bf877f1316263c0d8442598b648dc55d441f8d8a1b7c43184e71f0a184c1f84205884a0c2c102841f024210de2b18e1718ae3842212c205234621848d388630f5e005c0d28121086e1094a5744378c06061412490ab21f9109658392371a9d081620f80170242109418583fb0d8a452c78b8563278e16cc8d18869034a0afc28882050652190c30987a51b4e195c1b24205840a387c93e8e1a840b468c434872b0f3a1b1462b8e270092192c11494610bd608c4102925e884b0fec3628563278e309c3098ada87f7468c43086c507f5107e09082d3083e0c2c6c486c50dbe21848d38d8f0cae2eb4790441f8d8a1b7c43187af082b29ac91b8c1e85a70b4c185801702421b1428884150ac64f1c6a544158896184c2d986c50dbe158c43188690f3a357c6ad87590c96373c2f593eb09ee2c2a169c2d302410616309818487f70cec3b142d38d8a158c60c8a67025e481c673412182420c2c16983fb2346218c3de841518ae317a20acbcb2092345a1fdc6c50dbe218c3de8c7e877714b459a437d9a9a49dc6a842d382420c2c169837d07760fec7248c571ca10fee8d1886d0fae21a4395879d10c61ef42738263074a1b148a592771bbe23446f1864327a616ba1ddcdb118ae36d21bec01706e314b46ed42d38d8a35a46b585b30dbe218c43484e710761cac7c18d5124ee353430982d31add08ce5bd8c5716e5048636280170dbe218c3d787bd024208cc66686c50dbe21843db886310761ef43d784e70a22) (ReplayFast.packedGroup 6 0x5161b981450d7609b4172926d018650a21d7c30107990ba62b78db705d237121cecf7f1e750df61b68c7503350cbe01c8037206d06864d781a085fb14ec27442f185fa0faa166c58107d50aae1cf829b032e0dca114c70f129d087e97c840a837f400421287232051056e11793c5040501e6358840a804f01e42a18605004e0b3411489470cd626bc86981bf0ad224640ad8640837f29d464b815b1b51009e16686050cd6182c1148947073e0aac0138139037e107c4bb41bf8c1606fc1ce8b02837f13d4305815b0da23cb486986e70c9619341978ea4827304e455583af14960ef452d413989ea04e41ce86d106f9009e15586050452251c178821f004e32bc7188d0f077a0d0c0df402782b6009a10fc66b043e3f8486942f1953e292452c83bd06860bc220fcf8510461e4c2b28b5915aa421458843af954e287c5258a5b0b6e192c626439d9f0a208c2b2879115fd0cbe2d9841b2192478c19c839c827304e45108ab3065e297a1bec5b30836478c2b2834313fd06fe30282ab1c5606fc5e24027996e31ac5c68027065f1fac84242f18c0a0aac54b8a1d037f16dc32581be859b08a41668a3d04520b344a3898705e22c240ad860516f619ac7b68b7285e308a42b282cd9c5e398454d89471976056c302821f8cd640ec86941a19b9a375203cc0790a76055203ccb670e120e7c03c935f043e513a03cc709073e01e40d085fb0ae60b345808b4716aa2da45b08e6709ea107c6cf42cd920a134ca78864d0cf621248d391010aba2d0a0d0c0790cd606845948b6316aa3a5421c9180834319ac03c870902ea0e7c1978af9294e0fac1b9818f059a0a2c62182f106fa0682197c66b00f21c241cf83af14ca0bc4197837d231646242698b250ae22cba1bec64b25f90cbe58c905d07e50bc65ad837d0ae22dea03cc6050e120e7c33585611d2a01e457c83eb06e642a45b88c4320de070487940798ac219ac03c421f832a487a03cce9514ca46044828709073e01e41f9832f1632065c8c48451205901e60ca8199043e0bc4816845100f110967fb844d20450ebe384839f075e2be444483ea875f29942c6437d96122cb45ad8b73162e2d3c1a184f50a310cbe384839f065e0fca1a3c36b06da01648e1432f86e6310c5b88d9285e3299427842d380b643b4017814a859727541b942ab873e0c9430e826313121dea152c95d1ba509d686990cf0cf24312114c39f26be513c1a686d516ee042c85f4205a1de1b820d2c2d3004e37aa0c2cb4d1661055e88d8ad282732adc0138ab282471b0c7064109a9c2538c3e74017802e02b664f8cb0802f04240ab80ad0d8a005c09c86e110c61ef459d821702860e9c102894103bd04260568c390212174409c82050d8a1b8443187af219a21b43eb87bd12360692084c0ad1676055c08486c502461b8443187bd015a005c10b8143074e077c0ce94ef1a72048c36286e110c61ef408480170286055c10b83a703be0674a7784e7015a0c2c91883351a79042600b8175015a06140918c3921561b14370886d0fae218c3de8b1d0d8a1b8443187bd10c21edc19d9205215601149c69259049a23cc5cf83af29de467c986837b0e4e0aac5ae87990b62042498741a58d8a1b8443187bd21560cec90280451042467a0c2c185015a2cea0c2c0ad034a005c0ab81230d8a1b8443187af030a20643de819d29de34220d2c1230d8a1b84431801702ae02b43d7818510321b1437088630f7a0674a7780ad0ac634620c2c11d0286250a0abc157015a0bc42b18157815a3912091c139015b02b40918531002d02b659a8157054a005c0568bab030902b600b81b9054a05d40568609130a49f473e4157966a005c9ff8c33024606940ab860921560924322822882af005c0dc82a502ea02b60ab85630aba30cc0568e0482af30cc13a8aae8247055c091837d0616277462b8a1282af048c1d382cb002e085c0a181df1dbe07940ab81a303350b9e1d38b3485972cd4165832f02450b2e091837d002e0b2c59a8185830a1402165cb3502af005c9ff812382460d1c437412386fa048c0ab860915b60b2c93e8fe28597158c625415789f6005c0dc8591024617441be81750c12109421f927d02ae0b9c2b18bc282af1b1437088610f6e0cec9c6886d0fae21a439588630f3e0b2c4cd921706124684072864f02ae1ca2173c1b905cd10fe2e4856317822ce468544258d8a1b8443187af23e614e48558249067621b43eb8861234e21a439587bd057e19141d493d30bfa109493e843f0a16158c83c8d06884b109427b8a2c89f71b7427e853c845317f44c289b909f642cc114450981c201d227ec60d024513ee4dc891113090fee5a18b4b08722c8a173c2e7172d0d1e304812285cf42ac36286e110c61ebc8f98045067621843db87bd16720ebca77881106f6041c11882570f0e04da091c37d002e0b9c27e899102ea16444f980ad8d8a1b8443187af23e642ac02288610f6e0cec9c6886d0fae20ec3de85b3229632fc13a8f77049a0fec81c85670246156c1a384fb015a1c6c3cc87f526aa36fc9218a4489fb13f45b284fd05ce005c29c85088a37158c5c145098d8a1b8443184e722962c7c61544fd802e0b9c362837d0dc2218c3d791f3023a05d40dc8275002e1b141be86e110c61ef427e88191282336227ec6c506fa1b8443187bd19b2)))) (q (q (ReplayFast.packedGroup 6 0x7ec1ea87668aff19ac35e4327864e277a299c56b142621d40aa43bb877601f2193c08300fa236427e808105120dcc1e38b350a5a4e14178c5c928090a26a5091bf053e181c1444261a80a0d1c1b38aa280fb0984179807d053613f2130c083078e098400d8029017e08940a5853284c3020c1e38b350d76098476382630c3a1acc35686a70ef60b2c01080530afe240ca5085a70b3e16a416c86fd064e522ca37801702aa14bc17883c70b9213da2bfc61d01060f1c59a857f0a5e4e14320457f84c60b2c76386ad01062cd435d857f0dfa18fc343457f8b4a0882130c0830cea09842bf82d3878e17241f689de84c319d4130860b05a6020c59a85a90c0a240c29786bb0b4e0f1c2d986fd0b3e1844041860b120606fca5194a105120f1c99185b30d7646fc323829f04d21b9c567862905e323ec17842618cea2cd42a186eb04d609841b586a70b791bae59a86750b4e109c11046758cea0db41a886530dda277a365c66b002e1b0e63d86bd962645ba343c01702a919d638c8083078e19062e485fba80a277a2e4cc6719320ef49fe456f843e16b4a28840a8a6714d404780910dda2904496888e873f0a544b2426d866e4f7a041c26d010614e40134083810638d4136408384da009c0418b35028614cc3c6428b856a153a136c0270c2609b46ed944f0add09b66ed85fb159617ec1358ddb004e17241b38249073e1c3c296834704da1904145455b91f62cfc2ad8e0085170fac14583868cb309243134641875a189e4f98b3d13ba48e450945fb873e07142e4cddb0adf06cc50441e3a422078a2a4cf65105d13262e5854d23aa19ca1e6c64b19f90b3620e8e5e82232a342b18a9c804f0b340888027073e08a429882f39e320214026837285b30b8c176863f28510b3608882cd05364d7a166cb3502220e7c166821502864ffc57342cd919200940108111073e0a5c04280c306620f3418f4111873e0444179935f28fe0b3410e88b305b24af2166c2f302223ccca27935f0992151c14c86eb073e0b340ea85488993044417984c91e6613c6308854689930bcca3e82f326b60bcc01386db069a51fc35d84c90ade02fc06484f1037e258c2b189688adf0bcc1a680270db6044435d935f1e66009473785cb0a8e1c246998299054a1522281cdc71b96374491c8dd285e704446ed88b31a4e0bcc013853113ae0e7c01282290ade00bc28180d12426194c2c290348adf04446ed88b31a4e0bcc013853113ae0e7c0128229005e140c06886530b0a42e429588b10d46109c80a4515812a023c47d8962884b1aec30b88b700490fb638e90c68343106420d8bb482230e7c08886ad06d6098c1cf8b350e1e0444356836b06da06841668111073e1ab414c836a822304449af80270db60d3459a83ed217e0e7c497842487db044459a80270a621b6c1a6935f073e0d1c145838c82230e7c59a856f125e1c3c1f981110d760fb41b68515073e2cd449783f1261606fa1f6c027166a15bc1cf870f07e624bc2bf83ec82232cd43878027073e15bc49783f30afe04441b683ed8d661a9ca084111966a15bc46483ed00b20e7c497870f07e615fc013852f04d6097408886170dae50422b7c29907db2cd401383ed23ce1a9c359839f06e61c3c2de83f287db0fb4190856e87db0e7c1b991e7166a1a9c359870f004e0fb42dec74f282116ce374917e8b57106c8b2458d8e3214aa2bfc74f25fe194a29ecab708362a6a28ccfc109d113de28c84f7089e114c8ca4519a32240bc228918c86fb1ba42e29027116e00ca155cf9f2989009e1cf837d004e0aac14b829d0a910a5e9f68518804f0df4013853d11660a5c91885428adf4d7c1e6437d804e0df4459856f05324d7a2b7c02703660df6013856f0e120df429f456f804e14f4387854306fb08540a1837c89ef40c4226903287bf102c31385f685fb15bc80d426d850e09b2152c64707bd08860df83f083432dc499840a983420a92013c39f0d76009c37480a90442479c1b986a70d6201340cb8ace84430a6c054c027073e1aec2bf84f70152009c1cf82fd0b1a4d7c46c82cb044250ec30b458d84d6109c21781bf0b1a0e7c27b89368b1b02a429f42fd81520bf227bc0a9004e0e7c199832105324d7c165943b05fa185c29f84f70b0306fc2174571a84e4d2c06a906a89ef169c1e694a685fb18142a142f1992a369c67b928305d3369c6ce85771b3502a61cf857126be479c1a780a90e1a0ccc30182f0815315c49af91e7069e0e7c05484f704431c2430282f0815315c4054935f044214f2054c571290606541928d35066202a48f3834f258a232444986b10d66009c17e86050c1614eca5382e9084e102c24187da85d318e421384830b1a06fc5d882e920da449c162914e8aff1c34760457389da12e445880c9120115c61cf8299125e2cd22b7d13908a244f22b4c63f1eae4fe22a7d44d0c6515363198635012a032a2a4c39f0e120fca28cd1db06e5145634385ab1081009e28a80270c22150a1bec39f06fa0fb228ac027073e1844691853c8a17035406e904a887f445482c82c5225d009e0138b3a828b19140a24027804e1b7421f85428a0300bc010814a89fb1dec1b944fb909e13b227bc39f125e14f221fc027073e10fc0e28514887f09ac01386dd0616185a212c34d068d107e36c838884db0e7c1a686d91349) (q (ReplayFast.packedGroup 6 0x50c1788616830b1d9c633881127f9050e0418025074e17f42e483c7084e45941d385fd07e227cc049c41908360612040c18313e624cc20c85af083602046a894871661020657d8cab148e3e44640407d80fa0ef41db8ce680fb31a41d98c8080f30b9c012406181960ac4049854c805717f4a1d94e501020a2c02892c7053d00966ed80250c22020c35d9491002e38ca012c0791bb6020c1e3802b002e19ac01285370d85009603e8ddb00c200947aa811d0036276c7a280c9017e00ac0418017078e01e417981e30c1614bc843842d0286191ca3184f70a29078e63d83c70afd0186041802b002e376c030853718f60f1c03c857e8287078c1da821e80c3050c6ed853b1bb6050c305802b00c218741b686ad24d501866ed81430e0e14bc305802b01060f1c03c807d023a0a140308ec708f209240f1848d24d5087e1bc8bad17260484369891680c3376c0a1870700fa1ab484386b10d6614bc017816f0c1600ac04184270ade0bd4323821f03aa167c15f842701060f1c030414380f200ac063c66b0106005c1e386c28057020c1e380791bb601f406384791d920db4124826b023a04fc015852f0a6e05bc21381e304da009404a80bf02860bcc13d426d81060f1c03e80c706da376c015853708f209ac37490870a5e01e47638ec9049204740f182690d7604fc0b7826c850b0bcc14b940d177509b629b84270a5e0a6c136827b14ee13dc908833884f750140ea859f0b4e45b427b88fb05d109b637486e70811078e1bc8bad122e106c16c402b80fa031c23c8ec9010600ac2a1829908ce0bd40f18649078e45546ff41e385fe38ca015c07d018e0db403c8ddb00560094048808f1eca078435786a30b79050e45788b5115648e4453402b9bb614b403e80c708f209a41b6813f00561ba41358424818f376c03e81e3018e01f403c86b11eca0094010814303c601f403c86b11eca009401083510dd2376c041826d0c16421c3838537084e0a1424182f506f609ec179829717750dee3838537084e4e8c01083c72422163c19c84f70b5a2ec40fd872d1bfe1ea48968db10ca20f5a1b9d15322520b1483843398b4e21fa136c1e303fa09b217fc2f51561098e165826284db01f46ed80790672020c2c881b91c66185c17a846d23da0f1c9318861015a1ea43db8f0506f64474492902084c7098413682ff053d078e03e80790d623d940128021028648c46ed86b30d4e14bc03c83510dd21aec29686170c7a1bf42ce91b282870d9c131835103c501e603c807d1bb618143038543018f050c918821711d901e603e807906da04fc23c826904ba17f436b8ddb0a5e020c303829b06e6024c015808f017e031c0648895085a14bc1f8829b0b7a1abc56686710ae606fa1b9c3c70d760df4212801718f6123203ccddb0a6201e46ed852f0bfa181c35886b30dae0e7c566837307e2109c0df859b0b1901e630385fd0dae376c03e85f507be14c435d807887bf0d3c35980250036023c29a9411112901e621383f10d621ab435986d7005601e425e92cf0cd20f7c4048fc10dfa167429592bf03c23ea40df44c98b6217ac76685d4881745bc060c0c1207641021b5d193231a454c8c791632286186c2f48beb1b2101e63598078864f17f421342f586f2158c2ab8d551a060ecc70142f184d650ea16ccbad06f22e4c09084f50b62175c28742cb8186031433942b18cd6032c3168625018e1322142c6b30d620a12153c1a303320792142c40b1eca0092130c2f5066d04860908d20828b49c42044121990a0ef46368cea818339847f08e5c80fb01f4165808305e23b1c131861d0d62048430485fd0c8a3cdc3e48261018210041508145298a03143a582ed060a1d9c63387bb27f9051616582630c8a0984763834f0d4e1ab435989510289048603e812104ab14ec59a412185e23b1c1a7826300fa095419481210c863d8417682b10c0612249ef4255966a01f429c82f100fa020c1e3842707e2172419380170306185c763834f0d4e1ab4359861d04c60b2c0ba86bb06b21794142825522510a16142836b05b10a160cb828484ab0afc18d93f7057a41c48a98041046209543c0876f24ca1cd4153875d22860a448174327810601f417882630c3a3b1c165863f117e030430b863f07e2172421383c7064e0bb41b5c489216213da193c6b10d4e1acc9f784270ad2102a130d3f905c9060e0c182611c9d0bc603e8b350a760bc459a80830d760c9c0aa42f180fa020c16586bb05e2182c135837306d604f435986ad0d4e1ac41a780810d0d0bc64f9807d166a020c29d82f102aa2cf42e48a1320c227721bccd7b252a0ecc1db8c6a85e3179459a8083078e01f429c853b07e2109c0aa87670b92284c63383790b5e4592165c2691e49098620b841b1c29060e20c841b1bc90206a1d863d112e18da03ec07d166a14dc04186130102055452089fd167a284c0c1876720c20de452c408180fa2cd429b826104c60b2c30e84fd00a602042808083078e0bc463d852d270a501448185a7090e156a178c07d166a14dc130861d1d8e098c27e80810106005c31f852d270a1ab41e382f10b524c0a193d491002d09860418687166a098435d949084c3020c03e832704d6098452082490c0e189a1ddcac3157e2b1c55c4261864e020c1e383bb0b92055404188470dc621b43eb829b04c2) (ReplayFast.packedGroup 6 0x9942fe827b27a630949b58c2084cb308c4088c14836734440978a5c832b065450481b3002d071648d8820832b182431e943b0b7e18342fe81c523d237dc14580cf258e09940ca889684f7305c6099045180d09b66f393b919fd09ae61685571861098e24884d8842300944c841c58c7a16fc39b94e504fe153a0cac051053d0606304863d0b7e1834a1d8df70bfa09720b9c3d10421055672a8e2f087236ca09fcbb708722eba066c2b30d05032e23390b8818f2f0c6b08e1f1276388a049cce7172a519c90b40838dca21848d388690e56218c41d80c7012605ca030d3391a5a0ad40678f9e80631ba4066402580c200c436b8083004a0d3414383890b8e01841a680830dae0a1c1c493350e220652018c0610c0a00940188f33030100c603080250db20d3414380311a9200a4428815480c300941a680611e660e9c0e28edb04c604fc06582698a5e376a131c0311c65095605f808481971b541478d4880c301840c0852f1669018603080250302032c12a86d50c160d3435d94a30a02141c2e786b50dde09a40e240cb804a020c6e0824904d60604308827a80c3018430a818080c3098c012806106d20604134828f0daa0d3406542698daa0d341a390be80c30094131834d0106018480985430daa065414180232439018601281c50df6098c1a6947d0106060430886d5032a0a0c10f806102164872131c0251b82020c018834d240209a40aa86fb0daa0a3c1c48f710792033c180854d28ca18d212ec28b019e0aaa10fc28105060a2a0c2c2cd1c4906060aa8031806251f40124031806209ac012834d08f22822040c03b288900c60408603006104f699a807a806300c409e8249043e339209ec025069a11e4018808327fa1d9c50983b314262cec80181828197062c1c64031804a00c409e80cb04d20974374834d01061aec36d8549071a0e242e581690b8e2232065c0810196060209ec28f0061032e01280311e66092450991ff10c6139c13189f28063009409e86db0062071437a834d08f237040408083294614040c2819501961a0431d8a2b1cee220c30985011f261602065c63b0c6a52540654195869a11e4136413d8062060404040cb8dea0a4c3464031804a370409e803112aa1ba41a680830d76350c90685c70502032c4174031810200941a68dc108f218ec14280310b9a0654a4a86810c61065631d82890c620654332858e85134dc40ca4285810200941a68dc108f2255409e863b030a0a142a64195832a2cd2142c6490d022cd40ca856b050906560ca8ffa850b112450941858ea21d4c9628185070d09b61a68389010637049ab826c84f74ff43b38a130766189a136c38d030b220c14f4081804a0d3404180811e660e9c23c81850db20a1c871830b0712267437485c70e21098e7688182830b00941a6808108f209240c2421f843e1a3c344421f8dbe3c5c43184e71da23a142ab8e52830b060c8748ce4830745ec2ab8dfa810300941a680830d76020436c8287083e0c2c37485c50d6a171c4a4866711c90206041808082e73984060896b1a35031e20a8d6c8127030490b8b9717964a2c5e840818dca21848d388690e56284c3b38b3d13ba19449459217172e15942b18b0c80f32c846e4402b9cae158c70e4025804a024c04040258056182421380c7053a0a6c0408025074a0e9c03c853b010617241f8819706de0d440da931d078e06644969165078e1f7c79e8182818f020c01283a7010201e429d8687004a0e9c04183c70056020403c85c90df60fc40638427043e13dc2d3859b09c61a04345826306d2066c3428173005e52543ab4183830a060a131c29f0e6e18cc31a85cb090d087e040853100f102060158613010200ac0f1c609084d0206015861300561824308808082df29d43e08a788103020c01280c7074e0fc40b783c722ca0fc4040816f86f22eb420d8b9318f62eb47d991ed1049050e0288084818f180c01540938a7201e2015c0250056024c1d385371669024e0a180c7010600941d3802b0c1a050c04982490b92189a049c143005605bc236809282df00ac236802500f200ac1d283a70dea020c29c94a30512119c2e485330b59050e303802a812700941d286fb0106024a030c5cd00c104e69638336805700ac01283a7085d024e1b786b1069e0a2c963821e8057020c012802b02860e9c2e4826b0cb100ae0158093017b182c213409380f200ac297860b0286020c01283c7074a0e9c37786bb04c619ac0f1836f0d661a9c2e489150a7609b414a829d017a3ba4481802128de0dac0498df9082e09ea05ed31d06de0d440b785c9078e0a1405e827b29d604e455a40bda9d602f2142c5c9078e16ac13dc66b081509b60f1836f06a201e4015852f004a14ec0b78083074e0b4a131c0790056182c0a18083004a0e941d386fb03c60dbc358834f051614ec96385b9043e4c742e483c701860894496916525861f7a10fc2630eaa0a7a0f1c079005614bc0418025074e1bd40f192b123b601342d6853b1c7a02120f1c3c70a5e172427b85a70a761d1c2fd40bd944614f41b9402b8286020c1e381e30d9600941d286ef0df61aec21385bf017a0dbc35986a7069e0d4401540bd884e16fc0a18079004a0e9437a86fb0106087c69680bd298a0b2c1308751097212fc14f91db0b59087e02d8eb283c7020c01283a70d0e))) (q (ReplayFast.packedGroup 6 0x20f43a98031273e0a7414a805f059a153c98993951b26055c51b8b5716d60bdc850405f907a109c0a685a702ae28dc852909f214211346d740318a7e20f430882b1015e0f0c36a826b0ea600c4302805f043e234c14c80b70662109c30c924d085e06fc03387b9096a4c4c31c40679ef6019c0df814d1e1200bc07e816b292a3df40508223213e425c81b88f52119088e0d587a70ca2283210fc6d504d61844302829f059a09c42a7801d02da4c4a02fc4270b4e1602018c0af107a0dfc7d2828f05260ac4213814d0c0a1b5435b924d085e06fc56b85a700be0b3410f811b006102be158822318ee109c05782b3052a31dc30c814d0c2218141e78283051e0a4c3a8831f28d6167c2d3854f037e22e41c582ff272a0bd409587a71b5615dc6d442ffa2be453c422912685eb427484b907d072626a211bc2372621096e12d82e285a71b6c16942f38536178a178c6e90c7a283a176c12f1c990bae914802303bd0ba63288ea885cf1b1c3648e2a85b3148c1ff42d386aa4bb200cc01923de05b2166c6f30df60fca159d29323c10ac6387829791664544192813a82af14bc36a86110c0a00942e8828913ba284c59e899102ae093c313869d075a09cc14b421f8c221ba4357821f0daa1adc35786b312b50aae20d8c2c854f1b347c28ecd21cd0a263879151027509861658260833717441b2841d033509fe1a684ef1b8109ee02c827084db1e9c0d59239141901b6374806c81a30e84068831d26c509ae016835305023522132c7af0f7a032a12fc0d70995051e9ae93be8127009404940cd821646ba065c7cf10564ca2049c0931cfa0334065832504ba024c50483a3028e08541f9831f0de6282412e83a3075a46a432491ff10c2469c434898508ba3e5c73c89b913924f520a3d1ff10c21edc43187bd057e0f3c12f8985028e157c2ae826d19fe0ef47c5936b1255097e8ff88610f6e469c434872b10c61ef43d786bf194231c49c6898523e62a0c4d68d13092a0ef49b5892b277103360498c328197024c61992590aa9024e12e80cd019615ac3038092819703340658a08819b2824066832507de09741d68a0904be15ac43a912c819b0334504826b04c90336504825d04f615ac1358a0907de4074066427b84be349a135c3310275099650483ef075a033443a856b0195097e53284fb21710976309825d1aca282212eca0927024f3a121d259172d0336066898c8213218c43687af0f7a1f5c084421b983649645d341fd85422ab20d2c565118d066e20c8db0832b2a1454a841714f105be499816e82af055c2b18ad083030cc419088c901a1059e0fb8c5c82c703949b64141851e53a209ec1b9065904e67ff899082474f9443140cda4b2031e5e1856317a102ce2fe8082814f193470c40838106376a049d12d030641cc6ff40838c1a1b7405385431412085c0ba80cd0c12020c15f866b0b2237fc0c1912d0ca2443c8d48449236e07e40b940838166182405389e10dc221848d388690e561e7406680250106158c09c80c70126066c94586511aa635740918d4a827337cc7138e211b46439c70d40a7832a18240668a090166009409c8645075204f4a2f86a90b86170429882eb15ea456c05380330b3a39ea09ec645091647a42988d9724223a0c2d4813d15e904e604185630aae37fc3d4912d2262369468140cd9412033409c86e90b522bd209cd43b1412033410d80b30b7e182431e8139028217e40ca821f053d03360128195141250ec0a086dd0c1207f42df863d0a0a365c066852d04b903369fd80cd084609ea0a0c0b3141250ec3048195004a069423081b902ea085c2988683054237fc06686e510c2469c43187bd13c210348f4816702c6060413d811d0282225c696864904d644b490391c11a0506060c08df482c7354c6a58ce71832356c21c92071992058c42c910682cf1b9443091a710d21e5c43187bd0f5e158c2ac824302ce097c13289c32516313a12fccf92336345a0b3c1671a1d090e6b18d6b233635320d2c5bf287618f43068df723d2087c14580cf258e531414f807f112d066e5df8d07186e27e46ad41819bde4a2c68041679c6241d461f413b8276066a059c60d016504ee90889b704fd02ce05983250bfa2824304818101660c140ca802506620c8409d89d701a2066c0ce81670b0a39ec90841679a4e0eb430489e10dbe218c43487bd0e56059c896419b843a0e8c4d9416790ea46a42b580c12172158c26194670cfe4ca461d413b930a39e490d8e7c816717f40c0819505120e8c059864505ca0bb409d93531f52090c14f413b8786097a059c2850302182405986e510c621a441d879d0e56261473c8dad13722f9c0d240b38dba0a140ca8181051218242a386db07461ae49a9821502ce19ac05983f30de60a9c0cd829f028204ec1bf843b2422178c9da808f11450a9e0cb82a6852f4a348f04289966a0a164598a0884ff08746b988f68303376c31e86e90d72283c387943b03020c941d082ed29b60fca12ecdf704b909967ae933f19922744022810103e223520cac1950159097e15e860d1bee097a0cacddb0d7206543228265002e122c348807b075e0c940594265832a191435c8a0907521824374943b0b7e31645078af50542183413284d7023a16a413dce8323d24842132c6450d8a1b7c43687d710c2469c43187bd004a) (q (ReplayFast.packedGroup 6 0x410c2c8867709b903e6079913301e243ec0749059010e2d0489a8f871f12100416c912f059a03e217cc191218102e607890fb03da02e216cc62f05f2101c2f88fa0859b4c140628ee50c3251ba123c0ef227a0314249913b04171004256946f085644bc30c85e11dca44520dec0510282064e24981699d6644ea0a0c09f01f30a6c88a40b980a203a482c808701e243ec079913301de44f4251806901a602e489d840101f205d40cb8191212243040e381410e861cfc3a292a316821dcc191913504160dd40c94141885612042f0911481f303a482c808701e243ec07991330536445416380f90e7e1e6c222909103724c2a07cc0d30fc102e6074905901e644cc077913d094601a406984930536445402082c7017103be07780f520b2406c123875d01ea03e487d80ef20b203ec899873525ca05042258f7b059a445422281b9037a47a40da90e482a706e40de815321c905061238169228203e487d80ef20b2034c16c832102824242190c7390ee61cd497281c713a63bc216cc1ed03d244fc86085272839050689c824702d2450407a901b00c603bc82c80fb2266050425480312276166c2c541418e6649749488141225e0b64288941d227e034486083018316008a16cc441268a0fd4256913a848f03d480d806301de416401b808701f243ec07d9133017e3e1c7c48175297a05f417f90910046042c2888527227200c489f81ed060250fc399929124ba2d040a08765088244d4897913707ea0b64123805b00650c0607a901b01f243eca5e817502fa42440858f7b004a365a0b4c0f5203603bc82c803701f243ec0698169064244fc7bd830100ea0c2e0ba94bd02fa149c1854301a27212c407a901b00c603bc82c808701f243ec069873306021f840f390e4864305a407d91330c9203d480d806301de416407c90fb096607b47a192df25223dec144d01b21f64eac0ba94bd02fa42440118511051244e2180c73301ea406c03180ef20b2021c07c90fb01a60c043f081e92452430218ed42301390c06258913882d344e425880fb226603d480d806301de416401b808701f243ec069816906023d0c948938f016205d4a5e830b80464242180c0f921f607b4a21913e82d303e487d816903da07a489f82518a4e43020b4d139096203ec89980f52036018c0779059006e021c07c90fb01a602fc7c38f891e864dbc3f0929125ca1e849c780b102ea52f417f82512122148c2948169222a090445483671b2d0bfe87d901b297a05f438c9090842b085404242f790f207ec132412b825629d459181271851046e48194a111822fb408d42f5921a2bda178c89110350bae35c82f085c3037443842cd8bc2109a159c02518710ac60cb8d9685531b044ac920a85131d9422391790bd244da142c285064a0a24504426784ce02ca152c3b329aa49648d488750e52038c0f6865121690a5e9f282a884ff092405942558036095213ac32f00e909c62f484b1102909b6034808d09524ba2128c0e3058e1114100830e844709fc6cb41e583ca07840869392843f024c00b41fd847a009413841bf8d2607f47b1416b83f642ba0abc24f13e9015602a8ecf10860b842d0414181b2507a09cc4a1091e11c2091c44d296d0346940925d0a2e12bc5778356816f00f403a832b01ba43fa057d047213102a653d8ac108722aaa050d477029222444af406783ea4d2a00ac0150c1a00543058542802b02dc3878123002900669e2904e802b00542368018802b034405b80190c2a019c1d683c309c20054192833307c20f7450490b905d615ac37686070152278443a86df0142289a00ac019016e034403383c309c20eb42c8860711660a7c1248613015e401c852909901be4244309844b08c2427c850803d002a128c854848518c2123c85140678e1e18541e78d27070e29549ca80670282055c5088a370f4e04e44fd415786ea424484e907d0722425a0a0c70f14aa4b1401683531039019e3878a5500ce0e1a068c0b70e1e00640688123852e0532068c2950506034427082870c2a05041498591079e22cc30983ad02461e9c11191a88247401c84c8123214905067d283ad02820c9419983e10dda02a20a0c4e10b220f3c4598a11214a184c5089099200e048e225828f08c2423484f90a10076512425184850e76123c94c90a31dc2318485440d19a4e2822054c0a9077502de33680188153377451240a19576048c51f4067853e05b402fc02d003a09c2018d139095e44fa00cc5430daa1c24302826b0a7e0ac4018805f256e019c1d083251d9608a42cf85a701a200649cf829b05c5006621386d50d6e00641d68611029a028414f8249015102be1368a36815319ac0df84c10152140c6d7846f073902863358375028249b40df801d006a02a40da90d3205a42a48b090f301be20a2033c0310daa1adc302805f04d64adc308866b0a7e0ac40a683cf00ce4e7c14e829b249a028484c907d211a40dc1529083037a205a050c9fb04463ad2033c0310daa1adc302805f003214fc158814d00ce1bb40ab89ec80cf184435b82a480bf017c14a82b280bf1b540188c770a7e184430282b10d6e0acc13582bb0cd605341e7837504e60a3c149831f0b3e169c00c924d05ea28dc0d589fb0f4e2834111869d04ea4a7c81690f304a2038441440318c2214fc158814d0daa09ac30280af0786) (ReplayFast.packedGroup 6 0x424406180c510fa4164078901b000a44fc00181bd25be4a449d5817921820454a1c85112272003c9a28144828f001489f82af21ca07cc06180c510fa416404380f1203600dc077913d000a44fc25281bd0ae105160b2913a81d7126c92389ce801703bc89e8005227e03ac87d859701d2034c86094bd29521df4948800a800b001471e409ba5f6026a0a0c4012275043e0f581e9226a31d486040b9857e0b1c1619115225e08fc15a4005821e44e4002913701d2416402180ef227a126c288925f0fc64b9405c410f8a22001489b80ef227a406c89c803d04650016077913d000a019e25191388017406c0de939c800b144400180ef227a019c29391392182043c005901b000a3d2487d91d70b3e057c87285b9042608648a2400b821e44e40de80d301e243ec0f4800a821f000c08780f1028e43ea087c1750006030c80d80ab02f24244087805b0296053c10c834d0789019e89a814521f6050482c80f1203600dc04381bd01a6149c03390c0828b44d42888003037a034c0f581452036149c89c90c10016051e0bb9091004a043c158414581de001489e414181de44f407480eb203643ec002c005227103ce077849d227902e6074905901e2051c87d4003800644e40a29059041602e489b80ef227a126c0799133037a064c8a083030ff64b940a0419381de44f4251849b037a034c18c8e3d0b22144426c91bd24bd02e6105814520b203bc89e805108c6064c105846301e644cc0a2905901de44f489c81bd0446445404f87490f1e0c0c05c91408447082c0018f871f1238f423180510a4a148441a85dd0d69082e0a290592272406c10580ef227a128c0de80d304464efa120c51124bd088e01b87350e7a4b943c7809d0ac21362105c003028a4164077913d092644ec24d93b1226d07fe9d8913a828f034c77882470139051600181bd01d203ac80d90fb01564e74077913d000644e407480eb0156051489b84a3037a034c399873b0e7a4a643c7814703fe137a002c5110a4e001486041ff8b224974982805701d643ec076913301de44f40de80d308c20544105914103fe44ec30494d683ff01a44a281ff1dc1082e0de80c5041644ec8e885112689051e92e800301d203ac0558145226e43ec0769133203603bc89e9139094601a40de86770cf245042308147226a117c2f294071d6e44ea0a3c3ad07a22d0418f8952828b03ac87d80ed226603a480d80ef227a44e42518069037a034c06280c3007a1d0403a85e50e661cf494887d90f1e051433b86792282117c33791350c3207aca0f942b225e18bc89d414581de44f492e925f0a22128c0de80d32246137c89d85910b0d02ae87d830b2035000e0019139001f030c06280ef227a44fc2cb90fb10fa4164078901b006e03dc89981bd001e13447f5913d093644dc89982bf058e0b0c88a912f00ba0512007c00f2276030c06280ef227a165c87d887d20b2021c078901b00c603dc89984a5037a051c15f82c7058644548978ee3198e450430c867901560c542ba86611001051e06180c501de44f42cb90fb10fa4164078901b037a051c3f7400f81de44f42cb90fb01ee44cc06180c510fa4164078901b094a06f41fe8493001e27643a1873f25be1f649a2856d08f5003e077913d092606f406182bf058e0b0c88a912f198e186423e82d90fe9000e89f91390006416400790fb01e20594166913a82cb03c480d803701de44f425281bd090a03bc89e80c509363e7c89b400f801e021c03480ef227a12940de80d3018a07b426292e926de1fe40b28ad909b2406c249849b01e644ec89b913300a21194105416580e207ec0de80ef227a02fc7c38f8925be4a449d58175297a05f417f90910216008c28886db0a46497c490913707ea016c4668222801f01a4077913d037a4504007913301ee43ec0b2913b09260e0a0b2d141001e44cc07980f700d2406c87d81ed010e03bc89e84a5037a034c26292e90e664b7c9d5817d21220a2402d840126f1003e043806901de44f425281bd01a603147c38f890cf21e8c0b187fd0ff61fe487d929125ca1f84a29860f01e202040fb913521ca406c16690c1006e4eac89d8113063a05d424d8653226e0e1495a82411149000e89c8069227e06f4077913d01da03ac89990fb000644ec046800f228219e40b1400fa27e44ec04680eb21f607b4074901b00d203bc89e81bd02ca003c0b141fd85aa05162f081fc8103406c0409114801f179433b82ca800703ac87d81ed01da44cc03480ef227a12940de80d3018a3e1c00184df0f4619dc8a08145225e507c00792df06410516256880d0be60512007c0ed226601a406980c5001e0fdc9b7913715b2015c230820a864306f4077913d01da44cc3d19141094a034c26f867701d2406c3f885e50595000e07590fb01d2406c03480ef227a12940de80d30ffa1fe496f84c50006183c0078175297a4394220851127290b6694893be8007018c3fe87f9252213140018074859b406c01b80ef227a12940de93da848f054c84841bd889603bc89e80d305fa44e407980e901e201a4251844d2266416487d9137010e06f439f92e526de13140f381e9227e03e687290c1032252ca05cc0f3226601a4077913d094603c487d80e920b2021c0de873f168244d43a4878f0fb24c1402880d3048e02e489f80f922760ff423e86190632))))) (q (q (q (ReplayFast.packedGroup 6 0x376c2c88001000a430405092b100d644f489c844b094603aa050c40d03721644001901b072a44f42d390fb014252a2002c40d1bb606e42c880030216062c9bf913f000a406c1ca913d0b4e43ec0f6820d01431df49488f7b2755026e9d580d5071d0256072800327561cd49728f0303fd0016085804d03120012040d01b00062172035c197260d017619d87ad23e5010e0cb85f8802b000c2c48aa1227d003e012801502e1000e00790fb000644f40ba84670085013e23480438b4e13c4274400b929613a2001c00b0006003c87d949b02ea0004005800f21f6010c112804f016a1c3c1e78f891f0e000c2449139057e160c16f82dd22664e84040404f8016000c00790fb29363e247c3800102ea003c87d80030016010c244901b01c21c3c1e79139094601a416f8583222a0b5c16e804e8087002c00790fb02ea0004113400ba272128c00184c3001e43ec0ea81cd21224394005901b05fa05e401c90c1008601740f9913f0a4e162202ed01b0112509a027d133244e44ba021c003001e43ec0e690e503aa4244005901b0b3e44fc0f9803909860bf40448885227100b676b83e48017000c0ba800988da3ea2001c003226e010c005802d2182019482c80db001e43ec0ba80011f0e3e242fc901b02f2424478d9135009e0894a60806b0372075c2cf85a921ca1bf489f81070011013e0008175001e43ec00191370086002c01690c10bf2406c0bc90911e36013c693809a809f010c00790fb07ce002c8608f87000205d40019137005a17e480d817921223c6c89a81f500ca416406d8f89044e06e40e591b121ca041c027913f0013129400484f9227644bc31582ef05a20ae2027c0db010e000489c84a309f244bc17788c522764bec781402d870e003c92a90fa8017000c89b81751f0e3e24005802d0a8605b4017801d02e21b9c6de85db085900b60018461226d002e82c800f21f605d402780430ca600a405080db227201a400790fb02ea1c64848803f257e43940e0865301fa00b402e913503e213e489782ef00150176329802907c20fa4443404fa0b2000c89b8043009e02940dc9091007e144406d8087098605d40008f871f1217e480d80630a46149c230913905fa44fc0188ff32276025420080bf01a644d417881f900ba1f8421f8efc81a70ffc2ed8426817f06e482c9091007e1b6c00790fb1f0e3e241778f3924a644d40fc800a814b42441698375001e43ec0ba80011f0e3e2411283cf07c244d4a6581b506a643940e087cb225e0bbc15e92c50c7e4d3204fd01b006e016c28884c31f12100c2028401101644ec89c82fd27ce4792027c003226e05d4012810b1b2d010e0019137001e43ec3a68003226e0a7c2f0805d2036010c82c800f21f605d400084612272128c0278493028210aa027c03728321cd497280db013a12140dc8591044d010e2618175000217e417e40038006006e22691388007416424d8043009e027c00180a5012a44ec1fc8421004a00a400d81751212053c0979090814b406c24d8043001e43ec0509449090a1cd49728561139d000e027901b20b21e2c001409f809e406c899905905b2126c3a187f50ffa1fbc04f8303057e0b0c88a9141225e08f477182fb056e44ec30c9424809f4164052804f017e4452062d439218102fe24d80db02ea11b414e9133013e1d0c3a492df0f1e44e4251925f09b214442c8853e814b05d405240a1894e12948a08899227d003e05090c102ea05dc848800f20360134052c00109fd0286007901b02ea0284052913d017300042fc9137272a1444236829b053a44e47d49115226641641638434814b0284007901b02ea11ac14d940d1f520a7488a909120b244cc04380d7038e111439f94b3227244fc018806903da1f82050c00f203605d400080a1014a02de00e84fe81570004052801d010a44e4234913d0946039422585f9226e439484881bb03f644fc2cb80eb20b223e424440a588da4dfc89f9091000243940dd8f191f52445482c80d7053a44cc222873f227200c4034860e8143003c80d8175021600949c9409b804a0532007c07103f602ac018913902fa4244a5e810b01ba05d40b68511004a365c89b8f7b007a1f143b2400b810e0ad415f809a800b00940a740038e7a4efa000c0bf00061a9c00790fb00024164074901b001606e4002817502fa0bfc848834d00a60282002c00120b203a480d8063000a44fc00790fb01de44f42528003037a034c9ce87330232183c872400b80024164076913301d2406c002913f001e43ec0f680ef227a12940de80d301721df43b99291279644bc00580b7277601d489b9115006a07f2005c00300024164074901b01da44cc077913d000a44fc252800f21f607b405c8773279644bc122800b022a030c0ba817d05fe42441a68053056a02940a440b98002416400580ed226603a4002913f001e43ec0f680ef227a165c00180d3041e08341e88175226a0e0417f4001800a44fc00790fb01de44f42cb84a5037a034c04380f309b21fec3fc92e50172027400084c4817302e4848800f02a643ea05cc0ef227a001489f800f21f6165c25281bd01a600fc0e380eb226e02e4923809c817303bc89e80c509260512007c003018a030c43e80f720b244cc05c800f0e86030c062887d20b203c480d80ef227a09bc4ec9137028b3e7c89d400f828e) (q (ReplayFast.packedGroup 6 0x110c3668069011a00047c38f8901d6079c08781eb21ca44d40898edf023e0e148a088350bce00cc1168713020604143b6902a81d7004c89d84a900d202343f0400d810600c401780bf0019036e0029091038e018205fc001005e4d02041c0310106162205dc1e703d203e2041d137005e004c89d91390952001484880030b22166c89e80e5091e010c26c901b0ff61ffc97287731de241642448fa903720644a5490c0806344e4009913b000a020c848402fa272004c89d80052122112c2308031005e020e2888527268a02ec860403188c244dc009913b000616442cd913d008611b480d402f88ce44dc009913b22720ff42548003227a0394247846d20360cac3a087330e7a1f643c7847d0246006e32592212281004e0029091006243ec0099059038e020c0304013810644f401890fb002644dc0029091003600bc288852722724304251844d0eca02ee8ec8696805f44e400d8f87005e406c24481a3075202ec2ce806d28a102ee2c3801a805f020c89e803121f616640018083227a128c034801b006243ec0029091017643949b8802f242102ee04481e703760b8200dc03121f6020c89e80e5000a4244001913f03da165c1ec91390ef2006c0018013226e1df4948832b20364b7c89f803121f6001492f806b00b60344055c0ab2181006e009801b226d020e018808321f500c605f913d2272000c00991370062406c195929101c2018c05d80db218203bc872808901d607cc07940eb89464ba206dc0bb018a000c00991370062406c195873325020d5c07940c5800a424407e80ff018902ee0099137000602ec399832b203600c60cc803081771444009913724ba497c89c40318062002482c40978a4e44fa018c013226e03ac2888031033244e404b913d00c2036c24d925f094611340dc92df0ffa50d49e64097833212d42d3846909e24172018c0eb012e406c06a901b0a22004c89b80052122000c89c8f7b04ea1ccc92e92810eca02ec01892b904a103ae00280132122041c87281c100c203ac027c199009d041e04380052122000c07790c101fe512c89f81f7227200c428b87ab01aa0364069d01b053a44ca02ac3570a2e1da49bb876480270014848800301a64164009913900aa44f403080db038e070487d90e50e9a406c17e82750e6603bc86080d101e7512c89f40ef822650e202ac4b508b60152069c4611d6d026e0dc8856812b23fc03a4061812a406c89e8005212200fc00182fd00c1025604a913d000a4244001800100a2118c3a685f921f60644860816903d2124c2cc83aa812b44f40029091007e000c89b8395139e406c3a192df0eb602542868136812b001484880ff020243048728191272a090489c4061893a026a009c461002644f425a80558106207c87d40138026015480d401381b603bc89c84a3000a424401f84010a22000c03a873324ba110400980f32182149c89f809521f6034c87281c110060afc8da8df7084e52340304095800a42440e385970129034e2888401227203bc06d8003000a424401f807509461ccc92e8441002603cc8608527227e148c0c792bf2272000c0029091007e036c03a873300d2021c06994532269034e7c38f8901a503ce0018f4923ae0d5c9b8913e80ab100402a40ef8802130c225805505f903b60fb87aa81d7001484890e50382406c0019137072a44f405fc4b508ce207a050d0c1014202c6860913926864c62052c00119ea4c6a050c00521221a5c3b092e509323bc204fc6972181020e89c84b500023e1c7c4809f203611a49a184ed09d644fc041905900964a1c3988488813f001484880dd013e1ce43b980a10372071c99e9058814312d400080a108ce13aa050c0030b22166c10681ed227d027e00280b12121020e2c880830b4e43ea041c087095e01a40029091000607b406b81c710e101ae288851700b64e548604067800a42440018001279205cc82c82bf033d003614e80010536014404291392816016c89f8067064e00040069133222a44bc16084270106182c2ef8bb305ea0b92033d133227a450433c81e302a1016e28b82f880ab0144214404386564f0409c40059412376c2c88003000206e4002905903aa073c87d90e503ce010c89b8055227a0394106877d25220cac80d846d00d501560219137000a41640ea90fb039e43940f38ddb0372164400192b1203600f406e820d0efa4a447bd80748087001482c81d521f6073c87281e703b6014c0dc8ddb0002016c021859100063e1c7c480dd041a1df43b9929100aa44549cb913308263f0202ad26f1f0e3e24a0982d500aa44cc89780312795016e002905903aa43ec0e790e503ce06e46ed8591000644f4072820d0efa4a44050901b05fa4e72021c043203500166ed81b90b22001489b80a52036016c87d8067227a0bf404ac0d500064eac04a8739227e1dcc0bf406780ce43940e88005226e376c7c38f8908b63f042ef842680cf016c87d80a52036001489b80971bb61644001819d280207843be83a725224a8c9d5844b05fa376c001859b297e44fc0c590c12272041c1ab405b814a001489b805b1bb6072c872806721821d3c0c385a7227a027c76c40678b4e406c06a8063010e44f405f8067016902fe80d80030e660bf49d540b583de1f82052c005226e02860008042800b001406d80d5227a4ac480d40058372) (ReplayFast.packedGroup 6 0x2c000818f044d006e00690fb002644ec0029091000600e4070804300ea44dc39e878f09b2124ca6d9058802b0054288800d21f6002c00280011f1250e40c78029022e0454007811a802b144400690fb0016004c89d80052122000c0dc801b203600e40c780c501de439400a859f0b4e44fc89e82fd03e6154c07093468037144400690fb001600040c680b702d9002e89c800d21f60004860801b0016145c89f819908e606e4004800d21f6416402780608017006c00580052122430407f8013227644e41fe84a900d2003487d808d00624d14017876125ee4b94804847d0c3200cc89f855321ca011c0dc81cd20b200fc04e80d901461c5c89982bf045a0a8c8e4912e808f003487d844b283606d2019d139002644ec860800b006200bc3b092f720124d1400d829b222a00cc2a890e4806701a4009913b011a001484880ff07fa011438b800d21f6112c00080331f3600148488045247a4b9400690fb000606e40e6813520b2092c0514033a422493400e8214805f004c89d91392182002c1fe84a90036001484880ff00d20234001816106ae057c9ee8375227e439489a829b222a0114017847d0fea1c6c11889c9225d00be0008091023e004c0174031800a424407f801322760ff4254800300021f8c3f392f723ae11f40b0835702be4f741ba913f21ca44d4048811f005f27247bc401ba18244e4009913b000a4244001901b0072006c0178033268900be00d80052122406c01c800b218203fc009913b22720ff42548069001a43ec046800308960bf423a802f227e07dc1ab89c70ec208b497b847d0c323de43d580df01aa44cc82c82cf239100be00690fb0002012a00dd01b0016430489c800d21f6144428b913f0b3e006c25b82fc8037003487d859f000a424401c8013227644e41fe84a9000600bc89e80e100ea1ccc39e925d0fb21e3c9d6847d0036136a017c00d21f60004233804a8017001484890c101fe004c89d91390952003487d8003005e44f40059137092e4164018901b1ef6015489f85a3008e144425b4047808e1d94019c7e726ee475c39e812d257100c6006923b21f5002e860802f227a44e400690fb0016416401980308097168c67a403381aa001484880ff002644ec254800d21f60234001800108b6169c67a80a501da44fa005d0c1005e44f400690fb1f0e3e2443381d908b6169c005402f802644ec00690fb0926123c82c913700ae4134872802f01c200c63a6901a805f130c0029091002644ec89c84a900d2003487d808d00061d3480d82fd007201d405a8732801b00bc06d9059006200340328063218200cc80d400d801a00bc89e859701ca004c89d84ab03da0234002909100060724438403383223ea2018d139089600c401991368063004c89d83fd001a00bc89e859701ca12ac001848f0086136480d87fd00624b7c4904033889600bc06d9059001a44f42cb80e503da000c000846301021df404d820c805f00340f68013227600148488003005e44dc0238033089611a480d913901ba01d4948826c806700bc89b801322760014848803320b2125c77892e5009644e2019c033005e00340f68013227600148489139010609b402892a300d63dea028c005212200bc89b8047001a07b4009913b0006020c13692df252201d49a280312035012e009913b001a12ac0f6808d00d2020c9b740338066004c89d802f226e0fe400680052122000c872855307c61dc43bb92a3035e3c0424b841720b24d2480d888b1f5212240d190c1103202940af4033800a42440179137008e0034009913b000600cc87281010376154c0288136806700bc89b800d03da004c89d80052122000c7c38f8900b61644050905900660374071901b2266012c2098fc105b6019a019c003000a4244009913b001a07b4017913700b61644050905900664304445809e8143125c1d5409f8b22004c89d800d095607b404680032036018c17081b90d0900ce0029091002644ec00684ab03da023400180ff00661eaa02dc05b09d101ae445806b013d020e06e80e301a5019e0e9931c80b7016c0029091005e44dc02380132276003425581ed011a000c80d80dd271d016e0179137002644ec001805b20b2125c050819114f9016e7c38f8900963b3c4a5405189aa0f8a018c00d0ad60014035851700b602aa017c00d006243040198005212203fc017844b002644ec25581ed011a000c7c38f890f56096406b80dd2266416480d804b24de3b3c20983290a3100ce28b91388063081c80d80dd000a424401c80132276003425581ed011a000c9c7402f805e00c4103901a8063004c89d800d000a424400180630072037403a94370e6500be00680052122000c860802f203600e406e80750e66034489c402f88b6000402880b1281606a4a58860909d1003689f8013227602340029091000644e403484a907fa00bc0068031227a036c17e80e5089a416405d91371f520a7414d819122664454860804501fe00cc89a8913228219e43fb825924ae1b4421c8513068a08d43f686628067004c89d808d00ce134c0db8b410f4100c605f913e801b44fc01780012682000c0029091227e003480d803901ba01d43999139006243040f480ea806344fc04180db20b2015c047802f0062502c89c8013227612a41fe8003000a4244006901b0072037403a873324ba))) (q (ReplayFast.packedGroup 6 0x3f5c7ab8fcb285603f62308fc281f71a6c37b82bf051503de35b86b91d561aec9bd81851f85038635b814481933b4c05b80c8819b00ec35d867913021ae47f590d1049e1cf4726878f0aba1e8a064c60702460fc205bced308ce0fc49f1844f1f8d008e07d8fc700460fc42288fcf004625fc34587b927e1008e0968a09004603dc064829d019a0a4c14c8ed300023dcc115803b0896119c230859f02823f1c7e78fc31fa6145c07083f71e5602dc07e9438819b032435b81388047282422580c90d6e181c149829d05323d7c0008ed31ee60374117803b0b261ccc93280cd00460442066ced31ebe06e406483050df21bc437b89e102960184066814682973d7c0dc80c9060a1be408e81df272a051e79582ad28661ca207dc29d1da5033637c86bb272a0332011cf5f0df21bc437b8ed301f605f40118060827308742a0412d8a72376a07dc1391e550326149829d025a181c1f880fb0192051c09440fb830203ea0a4c6f90de21bdc0be817b00c21c6479540fb825a180c096869b01f610dc14981490f72424a0a4c12d0c0e05241f840fb829603ec18d83ca829703ec7df86b9175a0de46ed852d07e2109c20d8fc281f703ec301812c81f704b4143860707e203ec0a4c29d025103ee07d8147019213b20a3c69b0d321ee42fb41458cd62c4c7eb414188ce11840a0412d825a1ae435b83710c2d05067e38fcf04663f0a09cced302f63d7a09ac1350cae192c75641379d420f34751413585d23a9a096c29d0d723b4c34586131f9e0fc422993e0825714c46ed41299da6048e7e784511f8d009e32886c7004d047e1848fd4804f0ecc013928a8237194414b4119937e376a065d4d503f60ecc0654105a08a041208ac24f2241044e0e2881080df3dac037885320bd043e31e82f2820f28d457281291859041683d8f3509660edc19d87d70f6a1cbc1e983d5219a47ac07181ed0169040e5398e2a81f3039c252809a815719442d883750dca002483994b921d246a4434904f0f3a1cac9848f4f17aa128c07380aa81e7009410d8d6881df3454076c243181503ae34d86b927d1003600682a481d3003413840df801a21c206dc00d2331035e006816681ab003452940d3801a1312068c00d286103160068162817f003421e40bb801a495a05cc00d135502de00681a6816b003480640b1801a3b72055c00d1e510296006871e8147003438b40a1801a06c204fc00d26dd027600687e0813700348ef4097801a1c8204ac00d0e3502460068814811f003423f408d801a1972045c00d24490226a4f8419055500de01b8fea810f182462840838c123392040cc5517ba4964740407b804a44aa03ac53b1bb501be7b58b6d058a4462013c2f70e05003600686e510c600943de8027127e3c7448740278f7a158c4838f1d1279003600680270ace2682013c00d004e2372006c027001a01bc013807500f622f203ac0810112022c74687c311024a2c4c9860500e90206013808111ae15944de40818c2201d203dc567127901be461856712ad009e013899f004e158c4e040279bb6009c9d1806f0a6e023a037c08d010e022c350806f1dde024477d406f8d424cdc934806f256e0af403d80cf259d01be3509229011a022c7938fa3100a12ec7d34027804a14ec747806f0112022c475893f0c46093c30589b4801b376c03a85370a76009c040808307460874006809511d6158c4734095811a022c9d1808f0d421aac38a80919e464842047d3a3113a023c4b389bb136a25f465f84190fc9023e046808b0ac625844c78431132d020e0478563034902060408083011f233c2b3897c810714dc01380810a5e269c487808d011627143648083136a0bac30489bb137a282c31040838112022c1278623127d020629b80271d1e14ec037c06f0ac6227a037c12f00de158c49e40759382158c4cf406f9afe3c72036c025185901ae1428dda80cf476c04280e903c101867868f0f0df9016e3e791f31711004e514801315fa04bc56f405783ea0ddc1e0943280ab00946234051875201b2027ca570ac62962025c6c510e5011e01d8929209d010e071823680671b3c32883b71e1500c6370886310d21e7c395802f859201bc90b402d8256283421c8a068053158c549401b816638ca00ac5c50999004e094812717f9003e28b8a1e801b3ea40f2400b8a6e376a004c6c1040a17b2002c0df1dca00ec41f40039e6240b2000cf891f0e003487d80030016063c00085a71fba169c4a594aa8007005489c8013227600148488003227a00a49a293770e7a002480d80390a11002600d81b900c2416400690fb0052003c10b80088053006c00690fb0372018482c81d9039a112c17e92d91dd1003e00d800d21f606e40309059039a076489e800b1f0e3e2400780e101ce406c89992d9005a5222007c0132276005489c934526ee1cf400d800d21f606e40309059011e44f400580052122000c0008f892566406c0c69489001e00a424785f9226d00a600690fb0016004c89d801522724d1400d81b900c241643f192f7039a43949758096803700540059139001a43ec009913b000a42440018029227a006c8e5901b05fa00e40708094803700a489e800d21f6002c00290910b22006c0c6848920b201840e080b921c9006e014913d002644ec89c84a920360bf400d4029801a43ec2d3800d21f6) (q (ReplayFast.packedGroup 6 0x1afc3728861234e3b0c434872b23f6471c0fc84a5057e218c41d905b049a4d94a4c898302b9011e7198fcd0d7e0114004802f0752006c37288690e56218c41d87bd0f5e032c6be8d8126ca3552017ce33008a006c017805f008e01645d48bdb1f9a19344b58b9880b338cc02292591afa016473f404780c23f3400d802f1c661b9443187af00be4cfc694921b1c661b9443187af00be4cfc1ac802f17320c24023406184fe38ca02fc02f1c66011400d8025183a30e45c280598612486c7e6402f805e009462a402f9c660d64040827f1c661b9443187af267e34aa00dc025003631540228d831c66186437288631a561ebc19e835d00563f3200dc0450f5238cc00d802f24b23f3430c8059049a017c4778b9923fe21b43eb8861234e218c3de94e120ea5354805935112d607cc07184b32621017e7198fcd005e47fc43187bd0f5e00241d480cb008100be7198fcd23fe21b43eb88630f7a00bc01280450012307402f83a90c7e01845ff93d31819018600d8fcd004a011460e8e330156303462983b30b8a0a1c36c91aa80bf01140128c1d1c6647fc43687d7170a0c249a88c0c80373f3400d802518a201146be86191c663494003c3b3000e41d202cce330036416c37288630f5e4cfc692402f8492006c0128e331f9a1afc0178c51188220cc618402fa0b6339200dc0450f522bb400d82491c6600bc7e686bf006238cc1338f3f173100be1338025170a1b9443188690f3e1cac13f802e808f011460e933f19d900568ff88630f7a3d4c00a93b8808b00241d18ddb137e08a409d40419a06158c688403d899e0fc201bc41b07e100ae43687d710c61ef4857935103862ab2011cd250c1234aa00ac649002900264f18dd90ace2d12003c6bf199e3cfc394804505822082002c02b000a008c37886f7000e0024346846b0536064414a8fd70002011c2f48fc68013001c00286b90d6e00f430b8295053617940c88046800f001c015800500461bc437b846d001250f434640098056001434c86b7006d001e00280590d721adc235805f0c2e002423b80068013001414d804100123dca020c19700090026002819900b20014235804127ae05d414a83f100c606e4004802b0df21bc437b8fd71e563f4c7e1806100023d7c03281f70966012407f822f01c6035404f80a30eb6103a031c4890009010635c8059000a11ac35b805f0c2e19dc0048ef3058e010457485671665017e2f2800500b20a6c235802b00460a54023807f1ee63f5c7958fd31f5600048e984b303ee036c7af40598056001401186b90de21adc37b868d08da185c14a829b0bca00ac0118f731fae3cac7e98fcf1f56000425981f701ce02d2023c00500463ea47b98fab0002056c7794037852a03aa015c03d07e2008c7d580371f9e039c01580050d721adc30b8295053617940008f731f8e056c11784a3089a3bcc0488fc31f521d340c88f5f03d23caa01ec46d000900de00284690972001407a84ed00571a047e3800508da0fc47e786b9089a52c47e14005816e0012003c6b726c10016002861302520fc2002c007004602dc7698fb7019a0fc400480050d721a6434f86bb053e181c0648fcf0cf23f5c01e80470e661cd494092e5005600dc7e9845f071228240dc80591dfe075402f8ef3057e4eda02cc6f90de21bdc030878500b100de252803680b3000434c869f1e560e3407f8179077e209c7df402b808e1cec94c8733016e001400480cd1da6001c011829f07e2181c7e786791fae00047db80630d721a6434f86bb00563d7c18780d3057e3f4c02f845f1f7e0e241888fdb1e55011e05b80cd1da60fc47e7944901f900f61f880230df21bc437b83cf07d621dc22f8fd3094a00dc39987a1277e01dc1878ef300720afc9918060806f018c37c86f10dee183c04e8f4703ee0abc7958061272a00e4288814080570c2439d92990e663f3c7af867901a618047eb8fd308be3efa003c023016e3b4c7db8063019a0fc400480050d721adc35d8981006e0a7c12486071f9e00047af80c5007a05d49cd80070e663fac932802a807b1aec35b802310ee3f3c7af89810f5200f40a481112156293a01ec6bb13020dd4023806307e21ae406287f307a200f443a905b1d5900f635b8e5f0222082474e852d1ce213d43828ebe800f1aec4c0939b0e764a6418983170e66499435c8007007a00ec1019241219a47dc3d9879502ae3ab201bc6b70d76260401180b71da63edc06683f10012001435c829f0492181c000803702ea4e6c399873b24ca4a64189802b857e0164755802b01ee16c41168f752481016685582770dca480c11c40378d76260435c86f90de21bdc01b8061007228cc7f580e11ffe0bb455b40378d721aec02c814f029a017c0ea82bf006e3bca070cac5025e3982066ced3016e048a064c12d07e100260118faa800b02dc7e7828f004602dc7698fb701921ae435b86170896002439b8fab1ee63e6406680051fae186433540098d721adc30b844b04e6008c1418fab1ee6164c39e878f01c200241608f991bb616443d18fd729863d5c24f82631f9500262c987350ede1ccc92e803b00463eac7f5803b00463eac34d86f70cf23f5ca268f571f963f1ca038009055216ec12b40e18d721adc30b844b1ee6164c39987d90076008c7d5828105061a6c37b80e10c32153c07d8feb0cf2) (ReplayFast.packedGroup 6 0x379c1d987a902322822031c02b001201646f18cff1bce25e43728861234e21a439582bf12d646a4808867b236e01860fc80b880131564004405984ba1b9443180090aae1ea4012802b14120ea43de87af0ab230b46f380cb19fd00ae035805924b200ac034405980fe00ac03486e510da1f5c434872b005601645fa8061061a0f6c072867e80c300ac01286e510c61ef443687d700b22e8c19e807b0f5e1f3c03084e700ee416c129824d11fa2fd404a88690e5602ec04080630cf6131c5e140638056009450486e510c61ebc5d187cf00c223f482d8253049a139c03b80972706029493d8bf50f7a06e43278ee5199206b42ab8062810319f4068867e80f70ec41ea81e7073101de2da85d30a1a018a030c12500c50166015805920b6093412986e510da1f5c43091a710c61ef43d784e71bb6164450481b90d7e016c5d088e301562e7403b872907b646dc78383b90caa039403040778056282402c86e510c61ef443091a710da1f5c82d805b174202ac5ce82870d7e0dd4186807b24121c041dc865500ed01ee0158ddb0b22282402c86e510c61ebc3de8861234e21b43eb905b00b62e84186824d11c602ac5ce825309ce06e403d91a907aa19540f6806181be181c03083f106be10441a080ba80f700ac50480590dca218c3de8861234e21b43eb905b00b62e8418680ab173a0a1c434872b06ea0ee437f867b094a01de047800080c304bc5cb405b83720ecca6a8ccf20ea4ca4805935101c604044a6877527064a647728da5282d0166030802b00d2087c30c8a7120b609343708cfb0e52218c430886d01c61ebc3de91a700b60d6c0638875235207b425980591712237c1cb4059820a01645d040618d7e1b145c8402b941201ec971905700f602046ed80250f521ebc273802b010601843e78bf317a214347c1402ba0ae1b9403d80250f52139c27283f100ee06847c1802a81072df40418b8680f7415c6ed93e500f502060408dda810701845bf40818dd218ec50086190dca415c03b93e500fe00ac97080ec80571ebc33b833d267e00ac063407f974a17442b180f280f7009403bc0771832302461e807b0112151430189c280ef3f8c3d48ff900ee146a03dc4e500c30ecc03040778cee1b9443188610ac6139c8d380ed12160ecc805935112d6535403084b3060e07b4272809b07e21e2457992770cbd01a6372886d0fae00944c080690ac6313c3d480ed1c0e2e0a034cb81183230247038c3c80c72f4492c8c4e80c32854659887480bf0dd403e8c8880b321941db87bf10f64ea4904854b0011014620b83f0800b0014028404b800a1cc2023c005164d0116002928e8083001435a402f827a2c3c0978ae080530f541e980e30d8a012c9c681e9022634ec2ca927910ea12cc06f4023804a2d9200dc973152900468ff8ac8801b155c004c0450f520094895800900ea0032004c023001200a4006824f1bb60044020801b06c214dc1f8401b80123f3471d811b1c6d004600685ff001a00241278029002214dc1f883611da238da008c82d0f6a4cfc0d983628013376c017800917ae00347e6804117b200445ee801b0ca216c49b48bb8808318140064009801a0104302800d0a5e00147e68023008e0034383800900a218441f88e8b1d0e398c1538e3a808f0014006870700120144297818307e216c432893691bfa37641538de880831854006402f8c160032014c0291501008e006860b19c9006e30a83f080231844006cfcd003601147198011002e1864006860900b247fa006c005003638cc0228011002e18ec37486bf0012376c3988a0100462ea44778b99170a00343018bd88047008c004801b1c66011400880170dd218ec6ed8a01005e2ffc1a18c1d0c3219dc3018c53241600ac874402fa4b238ca011ce33008a004400b801b0012376c374863b140231bc86e8c0c802338cc00880231ffe01ea011c0830035004600d86770022008c0088009005e0ea471986e510c61ef43d7804500824cfc12480b3019635f2020c011004a021c00d4011804a002401783a9002238cc372886309ce01040238c3127e63102023ce330dca218c3de87af008e0022017cb99008a2ea471994d50dca21b43eb935101c623bc43091a7201607b400d867712d6004432d808a802338cc372886d0fae21848d388690f3a218c3de83750d7e006c33b8045001206e40178061175223bc5cc94d526a225ac80581ed01c612cc02f809f26224984008823b035a4b2a030ce330dca002400d80610c12016431d86e91bb63ffc500912a80c300bc71986e510da1f5c43091a710d21e7443187bd0f5e0dd435f801b0cee011400481b91b0234a45ed94d526a225ac80581ed060e12cc012805f18720b0499f405990c61ebc00d8677008a35f40128d2518a24cfc19e802a805f0014004801b005e370c3988dda805f0164012802e80bf0ecc556839b0d260d2c1a481ad0eea49ec3c4808d0142197c03485ee80b300241d48e330dca218c3de87af008f011406587a8805f00bc00d86431c661b9443091a710c61ef4273804518a2307461c8c41076606fca428c30805f099c719401b9c6600bc133804700360094628401b9c663f3435f80470dca21a439588631076006c0128c5526ca30c200dc04700360aca023cdff003638e40228e331f9a011c676921b061a33940178e331f9a)))) (q (q (ReplayFast.packedGroup 6 0x2340418fa9004202b49f6801c8043018c0468083012601048b2401d811a020c7d48255015a3ba400f801d0042017c671825b000e4ef415e80cf001a51bc01d88fb0156029202fc00b00c602340418fa9004a017c8b29063213a4b0c24d808fa6ea2e0202fc08f0ac6017a056c06300f6022c2d694eb259a23ec02f40ab80c6017c8aa40a59c42389c32b8e1a814745c40a1902480fb01ec6ed405f80be01f46564095811e00dc04a406b806e0144033405f80d6017a050c06b044902760358260813701ac090407d80d601f204bc06b26ad02560358bac812701ac520409180d629c2047c06b06f1001e9d18006811b14ec003408b8e0e001a043c6d5000d01d60358cd280e701ac3d4406780d63562031c06b078d00d60358c1e8017001c005803480b301d40034035800e01d401a404d802200dc0604035800e02f401a8006808301040034045817a001a01ad175006a01063058016806b00940ba8fd1006a01cc020946900c6010e6cb9089000e1b9c2ed80448083001c134817502da05c408b80070daa3f441aa804100e600d403185db274d00d6003800b00d6009401a804300b24294026910b02ea4c1c7d488f1018641ac8ae93932456053408690f100ce0ea41e482b522d622ec8a64043800e09a4003800b000e00940ba8065214a4e548788101006a3ea40b8906b03ba0dd401f8605052a0a6c5068001224a45f402180be80cb042c9c9403580d605d49c88007006a0dd40ba853727da3ea414a829d224a41ac000801922b900d600380f102ea021c297853702e24fb49838fa9010a050c8679125214a00d48ba806501fe167c8c381f722fa0fdc2578295053a000445c822f0175021e03581752721020e29b8006810308440358007004a376c29d814d0ace1ea430286110c2a378c6ed89df00ff01ac10081272106528448185a70ce64294057829d005501ee29780068063448488f8031203101de36386c9020501ce30a800680db182c003402ba00e00ac850406989d2088201dd179231200ec8c0400d8c0a001a004c611000f003400480068097008c02540298052408c0159170805300ec0149024809f013c84f4063a2ea40a4018917c80c340b48bc80312301005e00b819480b700c4883885b2195013e8038031214100be1de802f009d016686781772215012e22a83f0808710cc1f8403b889a0fc2018c44f07e100ae22883f08053114c1f8402388720fc200dc5bf021d005e2e8816e802b10641f84007800e3792008c135026d001e00382670061001e0038015003600544b780230d7e005c4568010802f005c0188023002a1ea401483a91a2a33c4372886310da09943eb816a8053005c01280590dc9005e6ed8031002a26fc4f940078062099c6ed86e510c61ebc0118007267e004600a8cd8800f00ac0088007002e00c413c804b0a72085c1ba81750dba109c01491052046185c06e803b00e6179414387330002499413e40298dca218c3d7853907e200c41d489bf0f7a008c00a8028802f00ac00386e510c61ebc29c83f100620ea410b89bf10d21e5c3de8023002a064421380170053105c70b8d590196341200bc07107e21b747e28457220a1164864804b0946185c14e829503d217948ab80db000100460038023002200548558934802300c401583a91bb6085c02180170c3206e4003817500460054008886310c221b43d787bd0f6e1f5c5d6909504ca04cc1ad8c73005233ba015c007002a25d2003c03104ce005472889b1008635a4003867719e21afc01882bf235221d467d8729096607b401540438062347c6ed4007802a39346b48e5119e21b9443091a7002a394435f80231d86001c68a40319bb60034021802500621b9443187af04fe4a6a018c031050a1ea2018c0430c1200c402185fd018225ac68d91a9077211248ff88690e561e74431883b079e005c1ba86bf242e3aec33d88e917962f3407c85b729922fbc30f40318086182402180b30492008c35f8f3f172e00c468d404380b600544f786e510da1f5c43091a710c61ef43d7805b002a01ac6b480231ca2009402180ee80b7376c142806300b60054668405b8046018402d86e510c61ebc43687d710c2469c3de804280c700544b84061802a27ca011c211004a26346ed802500c2099c0068b83004626040318c390c9a486c8d4830506120eb41f787a880c70094011898100c2099c0068b8305d61ea418494b90bfa0152030c025002a2d92011c0150c12008a02dc01512dd016600a8e510f5231145a481091a29010e02d933e8057038c045401580120164504802b043e376c374804b0c32024c15f801524ea32a471389991abe1b841db886310c221b48d488750f7a1edc3eb84b31a1653bc98690af233e4d440f38042802b002402c809300c232046b0802b043e18fc673936b002a356a030c00900b22824015821f0c7e0ea430c82bf00c232b436286e110c6218443684e70f7a1edc3eb8d0d1d7a0cd49e94061a3fe21b443087b7234e218c3de8059015a0164049800900fa418435f802b043e186415f81051d7a00946044059801a01643728861234e21a4395802b057e00246f189791bce1afc67f80631bc2486c7d791fb0c9a3b0c4b5806080c701a4324806280d3002402c8de31bce02ac6ef802b19fe1b9443187bd27aa0a8403489d100d901a6015800919fe) (q (ReplayFast.packedGroup 5 0xa7414d800f02aa393408a8bce801f04746978073001a01ec0468083003607ec0bb800f061243148ac939503ba0fea007c11d00f60234041802513f62f2c5e281dd00464e5400740039bb6003403d808300062f2c5e280232049000e6ed801f00e601b40068309203e0a64149809d2032000c1278e48803f003403d808302aa409200ec07b001a01dc039806d010605f40bc801b02aa39547268bcf1c5e093c9f287d11026132428f83d4803701cc036800d003619447248bcb27ca2f1a00dc07b00ee01cc04c8703172d00660028375213240dc00c908c8027001404386a5008e0e1a002c00900da001400d812b06e201ec0098653274e01a200dc05902e20012009c07d10be0012007d0cb220e05dc850400b80961f1c7d940059bb600340468025000a002c007807b01061644009801b003a28d4016902522ce00e442780a1220e216c0988d2e803b00940468005029a298c1f6884f0141006e009800b001e001403d808d0106009486590c7005a213c0508a628027023401280050016004c50687a7001e01ec041801f0002007400d85e9218e434c53280090fb50076002808d0106164400e90ca803f3ea40128737051a0a4403782e313f500767d4807122ce419c427803f0142028c8838177038e07a4502805104bd006e506802d004617a40bb883900e9002e0078025011a00140a68083213a41dc532884f0142428484181e900163ea414d829d052a40dc004908d2132000406c87db045e03a4854400b804a0234002814d001e427442780a1210601ec04190a120ee00ac02790070dda002c06e8a350152166c43390a7065e145c03a8a4b01ae0172007c025011a0014007814d010601ec83b801b200e4284027802b0016166c2d38867214e1bb4841850b0a2e12bc51a80a900ea292c058805c80373ea481b829b053a0a54846909929ce0002007c7a7005e004a002c083008a0024036801d001a020c007808d0036130c2cd80050dda005c00f4005801a003c00e806d0012006c2cd84c300f6020c0dc808d01161644012922b003e00847ef803b000a09ec018804900b64094807851700ea040c01980371c620b9c0aa8caf076e0562019c07517a639b47358033198100ee041866b009a5332010c08d0106005a00fc07b011a020c7fe90c922e245dc28b80a902062a944268aa8803b169c007801b81060882007c00f01060112007c29d00c602340418fa900e201ec012801d0b36169c95880f503ca021478c83a9003e003c04d809100de0aec00d8095011a020c86491770a2e028a007c07b011a431c96194eb22da003c8b3401d811a020c03d808b003a4c1c8ed8bba803b) (ReplayFast.packedGroup 4 0x45e2001cddb001a001c335800100da01ec0418011084e45e40288e111bda008c8c040019bb601b4006807b010600940008c451896313c02a8c3f0b62008c7a7883109ce02247d940019bb601cc036800d00f6023404185910002000c697801313de273440383fb119628145a185b10009004e6ed800d000601cc03680830752001c33580c1084e45e40098e4d1c92009c68a401380e600540cd8e9f004e33fa001cddb001a01ec0418e311cb2008c00180070cd603048c0400381022d4a000cddb00e601b4006807b010600047188e611ca22f4472c80230d9a0c242d893e51d221f4440988310d2a0cfc19e83d30bde015c28e40019bb601cc036800d011a000454b8a9b152a046c50e40019bb634bc039806d001a01ec0418591000600045e58bc9179e2f1447485b1004600167a79055106220dc2be85770af6139c3eb8fb309e600543af809e8003376c0368083001e00040028427009d001613c808d0106009402180530af20882000cddb001e0064002806d001a01ec0098293013a000400d8301012e0e1a00dd08d2152428412785e91c910066002808d00f6021c135806d0106009413d937b009d004e007829f0ea201ba007c025011a020c7d4829d05360a5403780010026019400c40039bb601b4006807b011a020c00e80031f52))) (q (ReplayFast.packedGroup 3 0x1b400080110006003403d812f011e30f461b8c3b00ee001a008c017006e01449be400780f6020c0128651000a00d408f8c10800b3ecc2d8882309ce1e4442585eb242e008c03a40039bb6003400980070cd6000c000806d0106004400285631c3e389c3258e228027000c0008ddb00da02340418025029a1e9c213909f002300dc03c4003800600946ed808d029a0004036800d0106004400b803700a201ac7098b3700fe30d2008cddb010601b42138025011a0534000800d00f6427c51b8a0d0356213401e9171020e04bc01640038002376c036800d0106001c3358003006e00142b180a50ca2029a002c083084e) (q (ReplayFast.packedGroup 2 0x1b4213800d00f6009400785d9005230bc0058c368023001c6ed800d010601ec002806d084e000c70b8e111bda019c7098bbd0ca2008c184800f00c202748ac40078ac60002002c0010ac600946ed8083011a01b400080110006003403d940f000e2a1c50d8a8b151e1b1c3288004800f00946ed8083011a) (ReplayFast.packedGroup 1 0x48ddb00f6020c006806d0002000c2138005000e004401b9171001604fc5df400b8106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39591 : (runProg 6 (evenMask 217) (s39591,get4 s39591 0) p39591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h79 h84 h92 h93 h99 h102 h106 h108 h109 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,Z6708,(R u1 Z3 1)⟩,⟨Z770,Z4739,Z770,Z770⟩,⟨(R u65 Z1692 65),Z5321,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2698 116),(R (R Z5730 u102 102) u109 109),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u84 Z183 84),Z3886,Z7062,(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R (R Z4851 u102 102) u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,(R Z5432 u102 102),Z1897,Z1897⟩,⟨(R u116 Z2910 116),(R Z5825 u109 109),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4254,(R (R Z7434 u28 28) u92 92),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z4959,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2105,(R (R Z5533 u93 93) u102 102),Z2105,Z2105⟩,⟨(R (R Z3232 u61 61) u64 64),Z6100,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4518 u102 102),(R (R (R Z7753 u28 28) u92 92) u99 99),(R (R Z570 u28 28) u44 44)⟩,⟨Z1379,(R Z5197 u102 102),Z1379,Z1379⟩,⟨Z2425,(R Z5628 u109 109),Z2425,Z2425⟩,⟨Z3488,Z6400,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z6839 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z803,Z4778,Z803,Z803⟩,⟨Z1734,Z5347,Z1734,Z1734⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5747 u102 102),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R Z4010 u106 106),(R (R (R Z7130 u28 28) u92 92) u99 99),Z271⟩,⟨Z1023,(R Z4868 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5457 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z5853,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z443,Z4322,(R (R (R Z7524 u28 28) u92 92) u99 99),Z443⟩,⟨(R u84 Z1213 84),(R Z4991 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2216 108),(R (R Z5558 u93 93) u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3325,Z6176,Z3325,Z3325⟩⟩,⟨⟨Z603,(R (R Z4551 u102 102) u127 127),Z603,Z603⟩,⟨(R u126 Z1541 126),(R Z5232 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2488,(R Z5658 u102 102),Z2488,Z2488⟩,⟨Z3545,(R Z6468 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z6911,(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z4799 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R (R Z5374 u106 106) u109 109),Z1787,Z1787⟩,⟨(R u126 Z2809 126),(R Z5768 u106 106),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4069,(R (R Z7217 u28 28) u92 92),(R u71 Z319 71)⟩,⟨Z1077,(R Z4897 u127 127),Z1077,Z1077⟩,⟨(R Z2024 u99 99),Z5475,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3020 57),Z5956,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z477,(R Z4386 u93 93),(R (R Z7596 u28 28) u92 92),Z477⟩,⟨(R u57 Z1245 57),(R (R Z5011 u102 102) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5580 u93 93) u127 127),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3373,Z6244,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4583 u106 106),Z657,Z657⟩,⟨(R Z1579 u23 23),(R Z5265 u102 102),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u121 Z2541 121),(R Z5685 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R (R Z6536 u28 28) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z6983,Z88⟩,⟨Z899,(R Z4823 u93 93),Z899,Z899⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5415,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2849 u23 23),(R (R Z5787 u106 106) u127 127),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u7 Z341 7),Z4194,(R (R Z7310 u28 28) u92 92),(R u7 Z341 7)⟩,⟨Z1121,(R Z4938 u93 93),Z1121,Z1121⟩,⟨Z2061,(R Z5507 u127 127),Z2061,Z2061⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6028,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z517,(R Z4471 u102 102),(R (R Z7696 u28 28) u92 92),Z517⟩,⟨(R (R Z1312 u28 28) u58 58),Z5036,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5607 u102 102) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3424,(R (R Z6312 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R Z702 u110 110),Z4662,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1640,Z5292,Z1640,Z1640⟩,⟨(R u116 Z2602 116),(R (R Z5713 u102 102) u106 106),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3642,Z6584,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z6740,(R u1 Z7 1)⟩,⟨Z777,(R Z4743 u109 109),Z777,Z777⟩,⟨(R u65 Z1704 65),(R (R Z5329 u93 93) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5734 u102 102),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3939,Z7076,(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R Z4855 u102 102),Z969,Z969⟩,⟨(R (R Z1921 u102 102) u109 109),Z5437,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u116 Z2921 116),(R (R Z5831 u109 109) u127 127),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4272 u102 102),(R (R Z7447 u28 28) u92 92),(R u1 Z402 1)⟩,⟨Z1197,Z4963,Z1197,Z1197⟩,⟨(R u46 Z2141 46),(R (R Z5538 u93 93) u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3303 126),Z6124,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z574,(R Z4528 u102 102),(R (R Z7762 u28 28) u92 92),Z574⟩,⟨(R Z1389 u92 92),(R Z5208 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5638,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3495,(R (R Z6412 u28 28) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R (R Z6843 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R Z808 u79 79),Z4784,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5353 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2751,(R Z5755 u106 106),Z2751,Z2751⟩⟩,⟨⟨Z294,Z4030,(R (R Z7136 u28 28) u92 92),Z294⟩,⟨(R Z1044 u23 23),Z4873,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1990 7),(R Z5461 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z5859 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z453,(R Z4330 u106 106),Z7531,Z453⟩,⟨(R u84 Z1221 84),Z4995,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2225 108),(R (R Z5562 u93 93) u109 109),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3333,Z6192,Z3333,Z3333⟩⟩,⟨⟨Z615,(R (R Z4560 u106 106) u109 109),Z615,Z615⟩,⟨(R u126 Z1546 126),(R Z5239 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2499 108),(R Z5663 u106 106),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3550,Z6492,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,Z6926,(R u1 Z45 1)⟩,⟨Z864,(R Z4803 u106 106),Z864,Z864⟩,⟨Z1791,(R Z5378 u106 106),Z1791,Z1791⟩,⟨Z2825,(R Z5774 u106 106),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R Z4080 u102 102),(R (R Z7249 u28 28) u92 92),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4921,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2036,(R Z5484 u109 109),Z2036,Z2036⟩,⟨(R u57 Z3030 57),Z5972,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z487,(R Z4402 u93 93),(R (R (R Z7645 u28 28) u92 92) u99 99),Z487⟩,⟨(R u57 Z1253 57),(R Z5015 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2297 46),(R (R Z5586 u93 93) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3380,(R (R Z6256 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u46 Z665 46),Z4603,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5271 u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R Z5697 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R (R (R Z6544 u28 28) u92 92) u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R (R Z6995 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R Z4828 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1862 108),(R (R Z5420 u93 93) u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2864,Z5802,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z361 71),(R Z4213 u106 106),Z7337,(R u71 Z361 71)⟩,⟨Z1126,(R Z4944 u109 109),Z1126,Z1126⟩,⟨(R Z2077 u102 102),(R (R Z5511 u93 93) u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6044,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z535,(R Z4476 u106 106),(R (R Z7735 u28 28) u92 92),Z535⟩,⟨Z1331,(R Z5041 u127 127),Z1331,Z1331⟩,⟨(R u46 Z2370 46),(R Z5611 u106 106),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3430,Z6332,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z4682,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u92 92),(R Z5302 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2632,(R (R Z5717 u102 102) u109 109),Z2632,Z2632⟩,⟨Z3649,Z6612,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z6758,(R u1 Z15 1)⟩,⟨Z783,Z4749,Z783,Z783⟩,⟨Z1715,(R Z5334 u93 93),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5738 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3982,(R (R Z7097 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4859 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1926 46),Z5441,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2945 57),(R (R Z5837 u109 109) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4278,Z7455,(R u65 Z422 65)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z4970 u93 93),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2189,(R (R (R Z5543 u93 93) u106 106) u109 109),Z2189,Z2189⟩,⟨(R Z3315 u127 127),Z6136,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4534 u102 102),Z7771,(R u108 Z581 108)⟩,⟨Z1393,(R Z5221 u127 127),Z1393,Z1393⟩,⟨Z2454,Z5643,Z2454,Z2454⟩,⟨Z3503,Z6432,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z6849 u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z4789 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5365 u102 102) u109 109),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2766,(R (R Z5760 u106 106) u127 127),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z302 7),Z4042,Z7149,(R u7 Z302 7)⟩,⟨Z1053,(R Z4888 u127 127),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R (R Z5465 u106 106) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z5864,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,Z4345,Z7572,Z459⟩,⟨(R u84 Z1225 84),(R (R Z5002 u102 102) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2275 108),(R Z5567 u93 93),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3341,Z6204,Z3341,Z3341⟩⟩,⟨⟨Z625,(R Z4565 u106 106),Z625,Z625⟩,⟨Z1556,(R Z5250 u109 109),Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R Z5667 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z6504,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z6940,(R u65 Z65 65)⟩,⟨Z883,(R Z4812 u127 127),Z883,Z883⟩,⟨Z1825,(R Z5391 u109 109),Z1825,Z1825⟩,⟨Z2830,(R (R Z5778 u106 106) u127 127),Z2830,Z2830⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4084 u106 106),(R (R Z7254 u28 28) u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨Z1106,(R Z4926 u102 102),Z1106,Z1106⟩,⟨Z2044,Z5491,Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z5988,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4418 u93 93) u127 127),(R (R Z7651 u28 28) u92 92),(R Z491 u106 106)⟩,⟨(R u121 Z1271 121),(R Z5019 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2304 46),(R (R Z5598 u102 102) u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,Z6272,Z3386,Z3386⟩⟩,⟨⟨Z684,(R Z4630 u109 109),Z684,Z684⟩,⟨Z1614,(R (R Z5276 u106 106) u127 127),Z1614,Z1614⟩,⟨Z2560,Z5702,Z2560,Z2560⟩,⟨Z3615,(R (R Z6552 u28 28) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7001,Z141⟩,⟨Z915,(R Z4837 u127 127),Z915,Z915⟩,⟨Z1873,(R Z5424 u93 93),Z1873,Z1873⟩,⟨(R Z2875 u127 127),Z5814,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4236,(R (R Z7357 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z4949,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2081,(R Z5516 u93 93),Z2081,Z2081⟩,⟨(R u126 Z3200 126),Z6060,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4494,(R (R (R Z7741 u28 28) u92 92) u99 99),(R Z544 u79 79)⟩,⟨Z1339,Z5047,Z1339,Z1339⟩,⟨Z2407,(R Z5615 u106 106),Z2407,Z2407⟩,⟨Z3445,Z6356,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),Z4697,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u92 92),Z5307,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u116 Z2640 116),(R Z5721 u102 102),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3661,(R Z6636 u99 99),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R (R Z6796 u28 28) u92 92),(R u65 Z19 65)⟩,⟨Z798,(R Z4770 u93 93),Z798,Z798⟩,⟨Z1724,(R Z5341 u102 102),Z1724,Z1724⟩,⟨Z2719,(R Z5743 u102 102),Z2719,Z2719⟩⟩,⟨⟨Z267,Z4002,(R (R Z7118 u28 28) u92 92),Z267⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4864 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u46 Z1933 46),(R Z5453 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2949 121),Z5847,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R (R Z7512 u28 28) u92 92),(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),(R Z4981 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2210 u44 44),(R (R Z5547 u93 93) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3320,Z6152,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z590 108),(R Z4541 u102 102),(R Z7818 u99 99),(R u108 Z590 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5227 u93 93) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R (R Z5653 u102 102) u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3521,(R (R Z6454 u28 28) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z6892,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),Z4794,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,(R Z5369 u102 102),Z1773,Z1773⟩,⟨Z2771,(R (R Z5764 u106 106) u109 109),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z311 7),Z4061,Z7162,(R u7 Z311 7)⟩,⟨(R Z1073 u93 93),Z4892,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2013 71),(R Z5469 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5868 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z465,Z4362,(R (R (R Z7590 u28 28) u92 92) u99 99),Z465⟩,⟨Z1235,(R Z5007 u102 102),Z1235,Z1235⟩,⟨(R u108 Z2286 108),(R Z5573 u93 93),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3355,Z6224,Z3355,Z3355⟩⟩,⟨⟨Z652,(R Z4571 u106 106),Z652,Z652⟩,⟨Z1563,(R (R Z5260 u102 102) u109 109),Z1563,Z1563⟩,⟨(R u57 Z2521 57),Z5673,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,Z6516,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R (R Z6961 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R Z888 u20 20),(R (R Z4816 u93 93) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5405,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2837,(R (R Z5782 u106 106) u127 127),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R (R Z7297 u28 28) u92 92),(R u7 Z337 7)⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨Z2052,(R Z5498 u127 127),Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R Z6004 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z500,(R Z4430 u106 106),(R (R (R Z7690 u28 28) u92 92) u99 99),Z500⟩,⟨Z1288,Z5024,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5602 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3413,Z6300,Z3413,Z3413⟩⟩,⟨⟨Z692,(R (R Z4646 u109 109) u127 127),Z692,Z692⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5287 u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z5709 u102 102) u106 106) u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3620,(R (R Z6568 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3882,Z7045,(R Z165 u20 20)⟩,⟨(R (R Z940 u20 20) u23 23),Z4843,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1888,(R Z5428 u93 93),Z1888,Z1888⟩,⟨Z2888,(R Z5819 u109 109),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z369 71),Z4244,(R (R Z7401 u28 28) u92 92),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z4954,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),(R (R Z5522 u93 93) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3206 126),(R Z6076 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z548,(R (R Z4513 u102 102) u106 106),(R (R Z7747 u28 28) u92 92),Z548⟩,⟨(R Z1363 u28 28),(R Z5053 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2417,Z5622,Z2417,Z2417⟩,⟨Z3469,(R Z6376 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z4730 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5314,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2693 116),(R (R Z5726 u102 102) u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3689,Z6664,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R (R Z6721 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z771,(R Z4740 u102 102),Z771,Z771⟩,⟨(R u65 Z1694 65),Z5324,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u84 Z187 84),Z3895,(R (R Z7072 u28 28) u92 92),(R u84 Z187 84)⟩,⟨(R u84 Z948 84),(R Z4852 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,(R Z5433 u106 106),Z1909,Z1909⟩,⟨(R u116 Z2911 116),(R (R Z5827 u109 109) u127 127),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4266,(R (R Z7444 u28 28) u92 92),(R u1 Z395 1)⟩,⟨Z1177,Z4960,Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6104,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4521 u102 102) u109 109),(R (R Z7754 u28 28) u92 92),(R (R Z571 u28 28) u44 44)⟩,⟨Z1384,(R Z5198 u106 106),Z1384,Z1384⟩,⟨Z2427,(R Z5629 u109 109),Z2427,Z2427⟩,⟨Z3489,Z6404,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R (R Z6840 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z804,Z4781,Z804,Z804⟩,⟨Z1741,Z5349,Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5749 u102 102) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4014,(R (R Z7131 u28 28) u92 92),Z272⟩,⟨Z1030,Z4869,Z1030,Z1030⟩,⟨(R u7 Z1984 7),(R Z5458 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z5854,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z446,(R Z4325 u102 102),(R (R Z7525 u28 28) u92 92),Z446⟩,⟨Z1217,(R Z4992 u106 106),Z1217,Z1217⟩,⟨(R u108 Z2219 108),(R (R Z5559 u93 93) u109 109),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3326,Z6180,Z3326,Z3326⟩⟩,⟨⟨Z606,(R Z4553 u106 106),Z606,Z606⟩,⟨(R u126 Z1542 126),(R (R Z5234 u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2489,(R Z5660 u102 102),Z2489,Z2489⟩,⟨Z3546,Z6472,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R (R Z6922 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4800,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5375 u106 106),Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R Z5769 u106 106),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4071,(R (R Z7228 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1079,Z4901,Z1079,Z1079⟩,⟨Z2030,Z5476,Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z5960,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z478,(R (R Z4390 u93 93) u109 109),Z7597,Z478⟩,⟨(R u57 Z1248 57),(R Z5012 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5581 u93 93),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3375,Z6248,Z3375,Z3375⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4586 u106 106) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1584,(R (R Z5267 u102 102) u127 127),Z1584,Z1584⟩,⟨(R u121 Z2542 121),(R (R Z5686 u109 109) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R (R Z6538 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R (R Z6992 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z4825 u93 93) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1859 108),(R Z5416 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2850 u23 23),(R Z5793 u109 109),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4197 u93 93),Z7314,(R u7 Z342 7)⟩,⟨Z1123,Z4940,Z1123,Z1123⟩,⟨Z2064,(R Z5508 u127 127),Z2064,Z2064⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6032,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z518,(R Z4472 u102 102),Z7697,Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5037,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5608 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3425,Z6316,Z3425,Z3425⟩⟩,⟨⟨(R Z703 u110 110),Z4666,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1642,Z5295,Z1642,Z1642⟩,⟨Z2611,(R (R Z5714 u102 102) u106 106),Z2611,Z2611⟩,⟨Z3644,Z6592,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R Z6741 u99 99),(R u1 Z12 1)⟩,⟨Z779,Z4745,Z779,Z779⟩,⟨(R Z1706 u99 99),(R (R Z5330 u93 93) u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5735 u102 102),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3947,Z7077,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R Z4856 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1922 u102 102) u109 109),Z5438,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u116 Z2923 116),(R Z5832 u109 109),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4273 u106 106),(R (R Z7448 u28 28) u92 92),(R u65 Z415 65)⟩,⟨Z1198,(R Z4965 u127 127),Z1198,Z1198⟩,⟨(R u46 Z2143 46),(R (R Z5539 u93 93) u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3304 126),Z6128,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4529 u102 102),(R (R Z7767 u28 28) u92 92),(R u108 Z576 108)⟩,⟨(R Z1390 u92 92),Z5209,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5639,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3498,Z6416,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R (R Z6845 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z809 u79 79),(R Z4785 u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1761 u102 102),Z5357,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2755,(R Z5756 u106 106),Z2755,Z2755⟩⟩,⟨⟨(R Z295 u102 102),Z4032,Z7139,(R Z295 u102 102)⟩,⟨(R Z1046 u23 23),(R Z4875 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1992 7),(R Z5462 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z5860,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z454,Z4334,Z7533,Z454⟩,⟨Z1222,Z4996,Z1222,Z1222⟩,⟨(R Z2241 u99 99),(R (R Z5563 u93 93) u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3335,(R (R Z6194 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z620,(R Z4562 u106 106),Z620,Z620⟩,⟨(R Z1547 u93 93),Z5241,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2500,(R (R Z5664 u106 106) u109 109),Z2500,Z2500⟩,⟨Z3551,(R (R Z6494 u28 28) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R (R Z6936 u28 28) u92 92),(R u65 Z62 65)⟩,⟨Z869,Z4804,Z869,Z869⟩,⟨Z1818,(R Z5379 u106 106),Z1818,Z1818⟩,⟨Z2826,(R Z5775 u106 106),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),(R Z4081 u106 106),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u71 Z328 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4922,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2038,(R Z5485 u109 109),Z2038,Z2038⟩,⟨(R u57 Z3031 57),Z5976,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4406 u93 93),(R (R Z7646 u28 28) u92 92),(R Z488 u106 106)⟩,⟨(R u57 Z1254 57),(R Z5016 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2299 46),(R Z5587 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3382,Z6260,Z3382,Z3382⟩⟩,⟨⟨Z679,Z4614,Z679,Z679⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5272 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2550 121),Z5698,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,(R (R Z6546 u28 28) u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R (R Z6996 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z4832,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1863 116),(R (R Z5421 u93 93) u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2872 u127 127),Z5804,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4215 u106 106),(R (R Z7353 u28 28) u92 92),(R u71 Z362 71)⟩,⟨Z1127,Z4945,Z1127,Z1127⟩,⟨(R Z2078 u102 102),(R Z5512 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3195 126),Z6048,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4478,(R (R Z7736 u28 28) u92 92),(R Z540 u79 79)⟩,⟨(R Z1336 u92 92),Z5042,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2401,(R Z5612 u106 106),Z2401,Z2401⟩,⟨Z3437,Z6340,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),Z4683,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u92 92),Z5303,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2634 u52 52),(R Z5718 u102 102),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,Z6620,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,Z6773,(R u1 Z16 1)⟩,⟨Z795,(R Z4750 u127 127),Z795,Z795⟩,⟨Z1717,(R Z5335 u93 93),Z1717,Z1717⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5740 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3986,Z7101,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4860 u106 106) u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1928,(R Z5442 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z5842 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R Z7468 u99 99),(R u65 Z424 65)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z4971 u93 93) u109 109),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2204,(R (R Z5544 u93 93) u106 106),Z2204,Z2204⟩,⟨Z3317,Z6138,Z3317,Z3317⟩⟩,⟨⟨Z583,(R Z4535 u102 102),Z7775,Z583⟩,⟨Z1461,(R Z5222 u93 93),Z1461,Z1461⟩,⟨(R u46 Z2456 46),(R Z5646 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3505,Z6440,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z6851,(R u65 Z34 65)⟩,⟨(R u1 Z819 1),Z4790,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1768,(R Z5366 u102 102),Z1768,Z1768⟩,⟨Z2767,(R (R Z5761 u106 106) u109 109),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z303 7),(R Z4046 u127 127),(R Z7152 u99 99),(R u7 Z303 7)⟩,⟨Z1056,Z4889,Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z5466 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z5865 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,Z4346,(R (R Z7578 u28 28) u92 92),Z460⟩,⟨(R u84 Z1226 84),(R (R Z5004 u102 102) u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2277 108),(R Z5568 u93 93),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3351,(R Z6208 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4566 u106 106),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1557,Z5256,Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z5669 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z6508 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R (R Z6949 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z884,(R Z4813 u93 93),Z884,Z884⟩,⟨Z1831,(R Z5392 u109 109),Z1831,Z1831⟩,⟨Z2831,(R Z5779 u106 106),Z2831,Z2831⟩⟩,⟨⟨Z334,Z4086,(R (R Z7256 u28 28) u92 92),Z334⟩,⟨Z1107,(R Z4927 u106 106),Z1107,Z1107⟩,⟨Z2047,Z5494,Z2047,Z2047⟩,⟨(R u121 Z3046 121),(R (R Z5990 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z492 u106 106),Z4423,Z7652,(R Z492 u106 106)⟩,⟨(R u121 Z1276 121),(R (R Z5020 u106 106) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z5599 u102 102),Z2310,Z2310⟩,⟨Z3388,Z6276,Z3388,Z3388⟩⟩,⟨⟨Z686,(R Z4632 u109 109),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5279,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5704 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3616,(R (R Z6558 u28 28) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3875,Z7003,(R Z162 u20 20)⟩,⟨Z917,(R Z4838 u102 102),Z917,Z917⟩,⟨Z1876,(R Z5425 u93 93),Z1876,Z1876⟩,⟨(R Z2876 u127 127),(R Z5815 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4239,(R (R Z7361 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z4950,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u102 102),(R Z5517 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3201 126),(R (R Z6062 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4498,(R (R Z7742 u28 28) u92 92),(R Z545 u79 79)⟩,⟨(R Z1340 u92 92),Z5048,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2408,(R (R Z5616 u106 106) u127 127),Z2408,Z2408⟩,⟨Z3446,(R (R Z6362 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R Z4706 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u92 92),(R Z5309 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u116 Z2644 116),(R Z5722 u102 102),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3663,(R Z6644 u99 99),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R (R Z6808 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z799,(R Z4773 u102 102),Z799,Z799⟩,⟨Z1726,(R Z5342 u106 106),Z1726,Z1726⟩,⟨Z2735,(R Z5744 u102 102),Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4005 u102 102),Z7120,Z268⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4865 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1937,(R (R Z5454 u102 102) u106 106),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R Z5849 u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4314 u93 93),Z7513,Z436⟩,⟨(R u84 Z1209 84),(R Z4983 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2212 u44 44),(R (R Z5548 u93 93) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z6160,Z3321,Z3321⟩⟩,⟨⟨(R Z593 u92 92),(R Z4542 u102 102),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5228 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),(R Z5654 u102 102),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3522,(R (R Z6456 u28 28) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z6893,(R u1 Z38 1)⟩,⟨(R u1 Z828 1),Z4796,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1777,(R Z5370 u102 102),Z1777,Z1777⟩,⟨(R u126 Z2800 126),(R (R Z5765 u106 106) u109 109),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4065 u93 93),(R (R Z7192 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R Z1074 u93 93),(R Z4893 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2018 71),(R Z5470 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5869,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z467,(R Z4366 u127 127),(R (R Z7591 u28 28) u92 92),Z467⟩,⟨(R u57 Z1239 57),(R Z5008 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2287 108),(R (R Z5576 u93 93) u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3357,Z6232,Z3357,Z3357⟩⟩,⟨⟨Z653,(R Z4575 u106 106),Z653,Z653⟩,⟨Z1565,(R Z5261 u102 102),Z1565,Z1565⟩,⟨(R u57 Z2522 57),(R Z5679 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,Z6524,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,Z6965,(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R Z4817 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1855 108),(R Z5407 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2839,(R Z5783 u106 106),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z338 7),Z4116,Z7298,(R u7 Z338 7)⟩,⟨Z1116,Z4934,Z1116,Z1116⟩,⟨Z2053,Z5500,Z2053,Z2053⟩,⟨(R u121 Z3060 121),Z6008,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z503,Z4434,(R (R Z7691 u28 28) u92 92),Z503⟩,⟨Z1296,Z5026,Z1296,Z1296⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5603 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3415,Z6304,Z3415,Z3415⟩⟩,⟨⟨Z695,(R (R Z4648 u109 109) u127 127),Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5288 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R (R Z5710 u102 102) u106 106),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3627,Z6572,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3883,Z7048,(R Z166 u20 20)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z4848 u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1893,(R Z5429 u93 93),Z1893,Z1893⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5820 u109 109),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4246,(R (R Z7413 u28 28) u92 92),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z4955 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R (R Z5524 u93 93) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z6080,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,(R (R Z4514 u102 102) u106 106),(R (R (R Z7748 u28 28) u92 92) u99 99),Z551⟩,⟨(R Z1364 u28 28),(R Z5055 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2418,(R Z5624 u127 127),Z2418,Z2418⟩,⟨Z3470,Z6380,Z3470,Z3470⟩⟩,⟨⟨Z758,Z4734,Z758,Z758⟩,⟨(R u1 Z1668 1),(R Z5316 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2694 116),(R (R Z5727 u102 102) u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3690,Z6672,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,Z6725,(R u1 Z5 1)⟩,⟨Z775,(R Z4741 u106 106),Z775,Z775⟩,⟨(R u65 Z1695 65),(R Z5326 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5732 u102 102),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z189,Z3915,Z7073,Z189⟩,⟨(R u84 Z950 84),(R Z4853 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1918 u102 102) u109 109),Z5434,(R (R Z1918 u102 102) u109 109),(R (R Z1918 u102 102) u109 109)⟩,⟨Z2914,(R Z5828 u109 109),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z396 1),(R Z4270 u102 102),(R (R Z7445 u28 28) u92 92),(R u1 Z396 1)⟩,⟨Z1182,Z4961,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R (R Z5536 u93 93) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6112,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4524 u102 102) u109 109),(R (R Z7756 u28 28) u92 92),(R (R Z572 u28 28) u44 44)⟩,⟨Z1386,(R Z5200 u109 109),Z1386,Z1386⟩,⟨Z2432,(R (R Z5631 u109 109) u127 127),Z2432,Z2432⟩,⟨Z3491,Z6408,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R (R (R Z6841 u28 28) u92 92) u99 99),(R u65 Z26 65)⟩,⟨(R Z805 u79 79),Z4782,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1754,(R Z5351 u127 127),Z1754,Z1754⟩,⟨Z2746,(R Z5750 u102 102),Z2746,Z2746⟩⟩,⟨⟨Z287,Z4026,(R (R Z7132 u28 28) u92 92),Z287⟩,⟨Z1032,Z4870,Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z5459 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z5856 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,(R Z4326 u102 102),(R (R Z7526 u28 28) u92 92),Z450⟩,⟨(R u84 Z1219 84),Z4993,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2221 108),(R (R Z5560 u93 93) u109 109),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3327,Z6184,Z3327,Z3327⟩⟩,⟨⟨Z609,(R Z4554 u106 106),Z609,Z609⟩,⟨(R u126 Z1544 126),(R Z5236 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2497 108),(R Z5661 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3547,Z6476,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z6923,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z4801,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,(R Z5376 u106 106),Z1789,Z1789⟩,⟨(R u126 Z2816 126),(R Z5770 u106 106),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4074,(R (R Z7238 u28 28) u92 92),(R u71 Z322 71)⟩,⟨Z1082,(R Z4902 u127 127),Z1082,Z1082⟩,⟨Z2032,(R Z5480 u127 127),Z2032,Z2032⟩,⟨(R u57 Z3022 57),Z5964,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z480,(R (R Z4392 u93 93) u109 109),(R (R Z7633 u28 28) u92 92),Z480⟩,⟨(R u57 Z1250 57),(R (R Z5013 u106 106) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2293 108),(R (R Z5583 u93 93) u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3376,Z6252,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4587 u106 106) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5268 u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2544 121),(R Z5692 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3608,(R (R Z6540 u28 28) u92 92),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R (R Z6993 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),Z4826,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1860 116),(R Z5418 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2854,(R (R Z5795 u109 109) u127 127),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z343 7),(R Z4210 u102 102),(R (R Z7322 u28 28) u92 92),(R u7 Z343 7)⟩,⟨Z1124,(R Z4941 u102 102),Z1124,Z1124⟩,⟨Z2073,(R Z5509 u93 93),Z2073,Z2073⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6036,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4474 u106 106),(R (R Z7733 u28 28) u92 92),Z519⟩,⟨Z1319,Z5039,Z1319,Z1319⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5609 u106 106) u109 109),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3427,(R Z6324 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R Z704 u110 110),(R Z4670 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1646,Z5298,Z1646,Z1646⟩,⟨Z2613,(R (R Z5715 u102 102) u106 106),Z2613,Z2613⟩,⟨Z3645,Z6600,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,Z6742,(R u1 Z13 1)⟩,⟨Z780,Z4746,Z780,Z780⟩,⟨Z1712,(R (R Z5332 u93 93) u109 109),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5736 u102 102),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3974,(R (R Z7085 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R Z4857 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1923 u109 109),Z5439,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2928,(R (R Z5834 u109 109) u127 127),Z2928,Z2928⟩⟩,⟨⟨(R u65 Z418 65),(R Z4274 u106 106),(R (R Z7450 u28 28) u92 92),(R u65 Z418 65)⟩,⟨Z1202,(R (R Z4968 u93 93) u102 102),Z1202,Z1202⟩,⟨(R u46 Z2154 46),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3305 126),(R (R Z6130 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z577,(R Z4530 u102 102),(R Z7769 u99 99),Z577⟩,⟨(R Z1391 u92 92),(R Z5212 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5640,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3500,(R Z6424 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R (R Z6847 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z811,Z4787,Z811,Z811⟩,⟨(R Z1762 u106 106),(R (R Z5363 u102 102) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2758,(R Z5757 u106 106),Z2758,Z2758⟩⟩,⟨⟨(R Z296 u102 102),Z4038,(R Z7145 u99 99),(R Z296 u102 102)⟩,⟨(R Z1047 u23 23),(R Z4876 u109 109),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1993 7),(R (R Z5463 u102 102) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z5861 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z455,(R Z4340 u109 109),(R Z7546 u99 99),Z455⟩,⟨Z1223,Z4999,Z1223,Z1223⟩,⟨(R u108 Z2273 108),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3337,(R (R Z6196 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4563 u106 106),Z621,Z621⟩,⟨Z1553,(R Z5246 u127 127),Z1553,Z1553⟩,⟨(R Z2504 u110 110),(R Z5665 u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3563,(R (R Z6496 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,Z6937,(R u65 Z63 65)⟩,⟨Z873,Z4807,Z873,Z873⟩,⟨Z1819,(R Z5380 u106 106),Z1819,Z1819⟩,⟨Z2827,(R Z5776 u106 106),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z329 71),(R Z4082 u106 106),(R (R Z7251 u28 28) u92 92),(R u71 Z329 71)⟩,⟨Z1103,(R Z4923 u93 93),Z1103,Z1103⟩,⟨Z2041,(R (R Z5487 u109 109) u127 127),Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z5980,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4408 u93 93),(R (R Z7647 u28 28) u92 92),(R Z489 u106 106)⟩,⟨(R u121 Z1265 121),(R Z5017 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2300 46),(R Z5588 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3384,Z6264,Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z4618 u127 127),Z680,Z680⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5273 u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2551 121),Z5699,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R (R Z6548 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R (R Z6998 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z4834,Z908,Z908⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5422 u93 93),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2873 u127 127),(R Z5806 u127 127),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4218,(R (R (R Z7355 u28 28) u92 92) u99 99),(R u71 Z363 71)⟩,⟨Z1128,Z4946,Z1128,Z1128⟩,⟨(R Z2079 u102 102),(R (R Z5513 u93 93) u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3197 126),Z6052,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z541 u79 79),Z4486,(R (R Z7738 u28 28) u92 92),(R Z541 u79 79)⟩,⟨(R Z1337 u92 92),Z5043,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2402,(R Z5613 u106 106),Z2402,Z2402⟩,⟨Z3441,Z6348,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u92 92),Z5304,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2635 u52 52),(R Z5719 u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3656,Z6628,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R (R Z6783 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z796,Z4768,Z796,Z796⟩,⟨Z1720,(R Z5337 u93 93),Z1720,Z1720⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5741 u102 102),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3990,Z7102,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4862 u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u46 Z1929 46),(R Z5443 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z2947 57),Z5844,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R (R Z7491 u28 28) u92 92),(R u65 Z427 65)⟩,⟨(R Z1206 u23 23),(R Z4975 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2206,(R (R Z5545 u93 93) u106 106),Z2206,Z2206⟩,⟨Z3318,(R Z6144 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z585 108),(R Z4538 u102 102),(R Z7777 u99 99),(R u108 Z585 108)⟩,⟨Z1464,(R (R Z5224 u93 93) u102 102),Z1464,Z1464⟩,⟨(R u46 Z2458 46),(R Z5649 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3517,Z6448,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3789,(R Z6863 u99 99),Z35⟩,⟨(R u1 Z821 1),(R Z4791 u109 109),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1770,(R Z5367 u102 102),Z1770,Z1770⟩,⟨Z2769,(R (R Z5762 u106 106) u109 109),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z304 7),(R Z4048 u127 127),(R Z7153 u99 99),(R u7 Z304 7)⟩,⟨(R Z1070 u93 93),Z4890,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2007 71),(R Z5467 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),Z5866,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z461,Z4347,(R (R Z7588 u28 28) u92 92),Z461⟩,⟨Z1228,(R Z5005 u102 102),Z1228,Z1228⟩,⟨(R u108 Z2278 108),(R Z5569 u93 93),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3352,Z6212,Z3352,Z3352⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4567 u106 106),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1559,(R (R Z5258 u102 102) u106 106),Z1559,Z1559⟩,⟨(R u57 Z2515 57),(R (R Z5671 u106 106) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,Z6512,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,Z6950,(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R Z4814 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5394 u109 109),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2833,(R Z5780 u106 106),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z335 7),Z4094,Z7259,(R u7 Z335 7)⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨Z2048,Z5495,Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R (R Z5992 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4426 u102 102),(R (R Z7688 u28 28) u92 92),Z493⟩,⟨(R u121 Z1277 121),Z5022,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5600 u102 102) u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3390,Z6284,Z3390,Z3390⟩⟩,⟨⟨Z689,(R Z4636 u109 109),Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5285 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5706 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3617,(R (R Z6560 u28 28) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,Z3880,(R Z7016 u99 99),Z163⟩,⟨Z932,(R Z4839 u106 106),Z932,Z932⟩,⟨Z1879,(R Z5426 u93 93),Z1879,Z1879⟩,⟨(R Z2877 u127 127),(R Z5817 u109 109),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4240,(R Z7377 u99 99),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z4951 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R Z5519 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R (R Z6064 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z546,Z4502,(R (R Z7743 u28 28) u92 92),Z546⟩,⟨Z1341,(R Z5050 u127 127),Z1341,Z1341⟩,⟨Z2411,Z5620,Z2411,Z2411⟩,⟨Z3447,(R (R Z6364 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),(R Z4707 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5311 u127 127),Z1659,Z1659⟩,⟨(R u116 Z2646 116),(R (R Z5724 u102 102) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3665,(R Z6652 u99 99),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,Z6812,(R u65 Z21 65)⟩,⟨Z800,(R Z4774 u106 106),Z800,Z800⟩,⟨Z1729,(R Z5344 u109 109),Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5745 u102 102),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4006 u102 102),(R (R Z7128 u28 28) u92 92),Z269⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4866 u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u46 Z1939 46),(R Z5455 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2952 121),Z5850,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4317,(R (R Z7522 u28 28) u92 92),Z440⟩,⟨Z1210,Z4987,Z1210,Z1210⟩,⟨(R Z2213 u44 44),(R (R (R Z5550 u93 93) u106 106) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3322,Z6168,Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4546 u102 102),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5230 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2486 108),(R (R Z5655 u102 102) u109 109),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3524,Z6460,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z6895,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z4797,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R (R Z5372 u102 102) u127 127),Z1779,Z1779⟩,⟨(R u126 Z2803 126),(R (R Z5766 u106 106) u109 109),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4067 u93 93),(R (R Z7205 u28 28) u92 92),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1075 u93 93),Z4895,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2019 71),(R (R Z5472 u106 106) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z5871 u127 127),Z3018,Z3018⟩⟩,⟨⟨Z469,(R (R Z4379 u93 93) u102 102),(R (R Z7592 u28 28) u92 92),Z469⟩,⟨(R u57 Z1242 57),(R Z5009 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5577 u93 93),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3359,Z6236,Z3359,Z3359⟩⟩,⟨⟨Z654,(R Z4579 u106 106),Z654,Z654⟩,⟨Z1566,(R Z5262 u102 102),Z1566,Z1566⟩,⟨(R u57 Z2524 57),(R Z5680 u109 109),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,Z6532,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R (R Z6972 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R (R Z4818 u93 93) u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1856 116),Z5409,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2842,(R (R Z5785 u106 106) u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),(R Z4119 u127 127),(R Z7300 u99 99),(R u7 Z339 7)⟩,⟨Z1118,(R Z4936 u127 127),Z1118,Z1118⟩,⟨Z2054,(R Z5502 u127 127),Z2054,Z2054⟩,⟨Z3071,Z6012,Z3071,Z3071⟩⟩,⟨⟨Z514,Z4442,(R (R Z7692 u28 28) u92 92),Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5031 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5604 u102 102),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3417,Z6308,Z3417,Z3417⟩⟩,⟨⟨(R Z700 u110 110),Z4650,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1634,(R Z5289 u109 109),Z1634,Z1634⟩,⟨Z2596,(R (R Z5711 u102 102) u106 106),Z2596,Z2596⟩,⟨Z3632,(R Z6576 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3884,(R (R Z7058 u28 28) u92 92),(R u84 Z179 84)⟩,⟨(R Z943 u23 23),(R (R Z4849 u102 102) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1894,(R (R Z5430 u93 93) u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5822 u109 109) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4249 u127 127),Z7417,Z387⟩,⟨(R u71 Z1172 71),(R Z4956 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R (R Z5531 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6084,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z557,(R (R Z4515 u102 102) u106 106),(R (R (R Z7749 u28 28) u92 92) u99 99),Z557⟩,⟨(R Z1365 u28 28),(R Z5194 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2420,(R Z5626 u109 109),Z2420,Z2420⟩,⟨Z3471,Z6384,Z3471,Z3471⟩⟩,⟨⟨Z764,Z4736,Z764,Z764⟩,⟨(R u1 Z1672 1),(R Z5317 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5728 u102 102) u109 109),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3691,Z6680,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,(R (R Z6738 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z776,Z4742,Z776,Z776⟩,⟨(R u65 Z1703 65),(R Z5327 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5733 u102 102),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3935 u106 106),Z7074,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R Z4854 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5435 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u116 Z2916 116),(R Z5829 u109 109),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u102 102),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u1 Z398 1)⟩,⟨Z1196,Z4962,Z1196,Z1196⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5537 u93 93) u102 102),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u126 Z3302 126),Z6120,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z573,(R Z4526 u102 102),(R (R Z7760 u28 28) u92 92),Z573⟩,⟨(R Z1388 u92 92),(R Z5207 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5635,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3493,(R (R Z6410 u28 28) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R (R Z6842 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R Z806 u79 79),(R Z4783 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5352 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2748,(R (R Z5751 u102 102) u127 127),Z2748,Z2748⟩⟩,⟨⟨Z290,Z4028,(R (R Z7134 u28 28) u92 92),Z290⟩,⟨Z1041,Z4871,Z1041,Z1041⟩,⟨(R u7 Z1987 7),(R Z5460 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z5857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z452,(R Z4327 u102 102),(R (R Z7528 u28 28) u92 92),Z452⟩,⟨(R u84 Z1220 84),(R Z4994 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2222 108),(R (R Z5561 u93 93) u109 109),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,Z6188,Z3328,Z3328⟩⟩,⟨⟨Z611,(R Z4555 u106 106),Z611,Z611⟩,⟨(R u126 Z1545 126),(R Z5237 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2498 108),(R (R Z5662 u102 102) u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3548,Z6484,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z6925 u99 99),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z4802 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R Z5377 u106 106),Z1790,Z1790⟩,⟨(R Z2821 u102 102),(R Z5771 u106 106),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4079 u102 102),(R (R Z7248 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1088,(R Z4903 u127 127),Z1088,Z1088⟩,⟨Z2033,(R Z5483 u109 109),Z2033,Z2033⟩,⟨(R u57 Z3029 57),Z5968,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z483,(R Z4396 u93 93),(R (R Z7644 u28 28) u92 92),Z483⟩,⟨(R u57 Z1251 57),(R Z5014 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5585 u93 93) u127 127),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3378,(R (R Z6254 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z663,Z4595,Z663,Z663⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5269 u106 106) u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z5694,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R (R (R Z6542 u28 28) u92 92) u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R (R (R Z6994 u28 28) u92 92) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R Z4827 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5419 u93 93),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2863,(R Z5801 u127 127),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z344 7),(R Z4211 u102 102),Z7326,(R u7 Z344 7)⟩,⟨Z1125,(R Z4942 u106 106),Z1125,Z1125⟩,⟨Z2074,(R (R Z5510 u93 93) u102 102),Z2074,Z2074⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6040,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z529,(R Z4475 u106 106),(R (R (R Z7734 u28 28) u92 92) u99 99),Z529⟩,⟨Z1322,Z5040,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5610 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3428,Z6328,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z4674,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z5299,Z1652,Z1652⟩,⟨Z2625,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2625,Z2625⟩,⟨Z3647,(R Z6604 u99 99),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R (R Z6754 u28 28) u92 92),(R u1 Z14 1)⟩,⟨Z782,Z4748,Z782,Z782⟩,⟨Z1714,(R Z5333 u93 93),Z1714,Z1714⟩,⟨(R u116 Z2709 116),(R (R Z5737 u102 102) u127 127),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3976,Z7090,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4858 u102 102) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1925,Z5440,Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R (R Z5836 u109 109) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4275 u106 106),(R (R Z7452 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z4969 u93 93) u106 106),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5542 u93 93) u106 106),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3306 126),(R (R Z6132 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4531 u102 102),Z7770,(R u108 Z579 108)⟩,⟨(R Z1392 u92 92),Z5218,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5642 u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3501,Z6428,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z6848,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z4788 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5364 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2761,(R Z5758 u106 106),Z2761,Z2761⟩⟩,⟨⟨(R Z297 u102 102),Z4040,Z7147,(R Z297 u102 102)⟩,⟨(R Z1049 u23 23),(R (R Z4882 u109 109) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1995 7),(R Z5464 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z5863,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,Z4342,(R (R Z7568 u28 28) u92 92),Z456⟩,⟨Z1224,(R Z5001 u127 127),Z1224,Z1224⟩,⟨(R u108 Z2274 108),(R Z5566 u93 93),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3339,Z6200,Z3339,Z3339⟩⟩,⟨⟨Z623,(R Z4564 u106 106),Z623,Z623⟩,⟨Z1554,(R Z5247 u102 102),Z1554,Z1554⟩,⟨Z2507,(R Z5666 u106 106),Z2507,Z2507⟩,⟨Z3564,Z6500,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R Z6939 u99 99),(R u65 Z64 65)⟩,⟨Z882,Z4810,Z882,Z882⟩,⟨Z1822,(R (R Z5381 u106 106) u127 127),Z1822,Z1822⟩,⟨Z2828,(R Z5777 u106 106),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z332 71),(R Z4083 u106 106),(R (R Z7252 u28 28) u92 92),(R u71 Z332 71)⟩,⟨Z1105,Z4924,Z1105,Z1105⟩,⟨Z2042,Z5490,Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z5984,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4414 u93 93),(R (R Z7649 u28 28) u92 92),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R Z5018 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2302 46),(R Z5597 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3385,(R Z6268 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z4624 u109 109),Z683,Z683⟩,⟨Z1606,(R Z5274 u106 106),Z1606,Z1606⟩,⟨Z2556,(R Z5701 u127 127),Z2556,Z2556⟩,⟨Z3614,(R (R Z6550 u28 28) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R (R Z7000 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,Z4835,Z910,Z910⟩,⟨Z1871,(R (R Z5423 u93 93) u109 109),Z1871,Z1871⟩,⟨Z2874,(R Z5810 u127 127),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z364 71),(R Z4221 u109 109),(R (R Z7356 u28 28) u92 92),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z4947,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u102 102),(R Z5515 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3199 126),Z6056,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z543,Z4490,(R (R Z7740 u28 28) u92 92),Z543⟩,⟨(R Z1338 u92 92),Z5044,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2404,(R Z5614 u106 106),Z2404,Z2404⟩,⟨Z3443,Z6352,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z4690 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,(R Z5306 u127 127),Z1656,Z1656⟩,⟨(R Z2637 u52 52),(R Z5720 u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3658,(R Z6632 u99 99),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,Z6787,(R u1 Z18 1)⟩,⟨Z797,Z4769,Z797,Z797⟩,⟨Z1723,(R (R Z5339 u93 93) u127 127),Z1723,Z1723⟩,⟨(R u116 Z2713 116),(R (R Z5742 u102 102) u127 127),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z247,(R Z3994 u93 93),(R (R Z7108 u28 28) u92 92),Z247⟩,⟨(R u84 Z1008 84),(R Z4863 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,(R Z5444 u106 106),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5846 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4294,(R (R Z7502 u28 28) u92 92),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z4976 u93 93),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2207,(R (R Z5546 u93 93) u106 106),Z2207,Z2207⟩,⟨Z3319,Z6148,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z587 108),(R Z4539 u102 102),Z7782,(R u108 Z587 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5225 u93 93) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z5652 u127 127),Z2463,Z2463⟩,⟨Z3519,Z6452,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R (R Z6891 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4793,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R Z5368 u102 102),Z1771,Z1771⟩,⟨Z2770,(R (R Z5763 u106 106) u109 109),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z306 7),Z4058,(R Z7155 u99 99),(R u7 Z306 7)⟩,⟨Z1072,Z4891,Z1072,Z1072⟩,⟨(R u71 Z2012 71),(R Z5468 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5867 u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z462,Z4350,(R (R Z7589 u28 28) u92 92),Z462⟩,⟨Z1232,(R Z5006 u102 102),Z1232,Z1232⟩,⟨(R u108 Z2285 108),(R Z5572 u93 93),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3353,Z6216,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4570 u106 106),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1560,(R Z5259 u102 102),Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R Z5672 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z6514,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,Z6953,(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R (R Z4815 u93 93) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5395 u109 109),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2836,(R Z5781 u106 106),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),Z4111,(R Z7275 u99 99),(R u7 Z336 7)⟩,⟨Z1112,Z4931,Z1112,Z1112⟩,⟨Z2049,Z5496,Z2049,Z2049⟩,⟨(R u121 Z3058 121),Z5996,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z497,(R Z4427 u102 102),(R (R Z7689 u28 28) u92 92),Z497⟩,⟨(R Z1282 u93 93),Z5023,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5601 u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3412,Z6292,Z3412,Z3412⟩⟩,⟨⟨Z690,(R Z4644 u109 109),Z690,Z690⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5286 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5708 u102 102) u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3619,(R (R Z6566 u28 28) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R (R Z7043 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4841 u109 109),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1885,(R Z5427 u93 93),Z1885,Z1885⟩,⟨Z2878,(R Z5818 u109 109),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),Z4242,Z7383,(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z4953,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R (R Z5521 u93 93) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6068,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z547,(R Z4510 u127 127),(R (R Z7745 u28 28) u92 92),Z547⟩,⟨Z1358,Z5051,Z1358,Z1358⟩,⟨Z2413,Z5621,Z2413,Z2413⟩,⟨Z3449,Z6368,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),Z4711,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5313 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),(R (R Z5725 u102 102) u109 109),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3670,Z6656,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z6829 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z801,Z4775,Z801,Z801⟩,⟨Z1732,Z5346,Z1732,Z1732⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5746 u102 102) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4007 u102 102),(R (R Z7129 u28 28) u92 92),Z270⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4867 u106 106) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1977,(R (R Z5456 u102 102) u109 109),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z5851 u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z441,Z4319,(R (R Z7523 u28 28) u92 92),Z441⟩,⟨Z1212,(R Z4990 u127 127),Z1212,Z1212⟩,⟨(R Z2214 u44 44),(R (R Z5551 u93 93) u109 109),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3323,Z6172,Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4547 u102 102),Z602,Z602⟩,⟨(R u126 Z1539 126),(R Z5231 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2487 108),(R Z5656 u102 102),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3528,Z6464,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R (R Z6907 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z4798 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5373 u106 106),Z1782,Z1782⟩,⟨(R u126 Z2807 126),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4068 u93 93),Z7209,(R u71 Z318 71)⟩,⟨Z1076,Z4896,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5473 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z5872 u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z472,(R (R Z4383 u93 93) u106 106),(R (R Z7594 u28 28) u92 92),Z472⟩,⟨(R u57 Z1244 57),(R Z5010 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z5578 u93 93),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3372,Z6240,Z3372,Z3372⟩⟩,⟨⟨(R u46 Z656 46),(R Z4582 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1574 u23 23),(R Z5263 u102 102),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2538 121),(R Z5681 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3593,(R (R Z6534 u28 28) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R (R Z6982 u28 28) u92 92),Z87⟩,⟨(R u84 Z894 84),(R Z4820 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1857,(R Z5411 u127 127),Z1857,Z1857⟩,⟨(R Z2848 u23 23),(R Z5786 u106 106),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u7 Z340 7),Z4193,Z7301,(R u7 Z340 7)⟩,⟨Z1119,Z4937,Z1119,Z1119⟩,⟨Z2055,(R Z5505 u127 127),Z2055,Z2055⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6020,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R Z4470 u102 102),(R (R Z7694 u28 28) u92 92),Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5034 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5605 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3422,(R (R Z6310 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R Z701 u110 110),Z4654,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1635,(R (R Z5291 u109 109) u127 127),Z1635,Z1635⟩,⟨(R u116 Z2598 116),(R (R Z5712 u102 102) u106 106),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3641,Z6580,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3885,Z7059,(R u84 Z181 84)⟩,⟨(R u84 Z944 84),(R Z4850 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1895,Z5431,Z1895,Z1895⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5824 u109 109),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4252 u127 127),Z7418,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z4957,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z6092,Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4516 u102 102) u106 106),(R (R (R Z7751 u28 28) u92 92) u99 99),(R (R Z569 u28 28) u44 44)⟩,⟨Z1378,Z5195,Z1378,Z1378⟩,⟨Z2423,(R Z5627 u109 109),Z2423,Z2423⟩,⟨Z3472,Z6392,Z3472,Z3472⟩⟩,⟨⟨Z768,(R Z4737 u93 93),Z768,Z768⟩,⟨Z1680,(R Z5319 u109 109),Z1680,Z1680⟩,⟨(R u116 Z2697 116),(R (R Z5729 u102 102) u109 109),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3692,Z6688,Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39591 ok39591)
