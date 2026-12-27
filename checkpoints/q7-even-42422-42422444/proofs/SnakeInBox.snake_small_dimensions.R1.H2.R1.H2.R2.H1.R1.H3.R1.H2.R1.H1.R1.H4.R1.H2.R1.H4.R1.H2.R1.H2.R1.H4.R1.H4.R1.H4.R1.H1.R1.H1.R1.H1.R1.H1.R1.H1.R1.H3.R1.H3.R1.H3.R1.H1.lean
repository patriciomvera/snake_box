import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s21445 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 136354072559706) (lf 548869) (lf 548869)) (lf 102816082649251) (lf 14698569875) (lf 893021)) (node (node (lf 936845490254913676) (lf 91264028819464) (lf 936845490254913676) (lf 936845490254913676)) (lf 105564995961004) (lf 15101305045) (lf 3391773)) (node (node (lf 981871590655615122) (lf 972878683977744396) (lf 981871590655615122) (lf 981871590655615122)) (lf 141300197630113) (lf 59930162520133) (lf 3375461)) (node (node (lf 12953329821) (lf 1044936279626416164) (lf 12953329821) (lf 12953329821)) (lf 12175328519692063694914) (lf 1071986469458493610) (lf 8634103141776224976940))) (node (node (node (lf 4630618117) (lf 1103509462792863776) (lf 4630618117) (lf 4630618117)) (lf 97318390292645) (lf 1777753) (lf 17248805055)) (node (node (lf 46731190509587) (lf 114361557975048) (lf 46731190509587) (lf 46731190509587)) (lf 34638576050203) (lf 15101321375) (lf 3522871)) (node (node (lf 103914386186389) (lf 8560027921910960783380) (lf 103914386186389) (lf 103914386186389)) (lf 1017928978064261315) (lf 61029808136231) (lf 3482023)) (node (node (lf 12013838499) (lf 909828290939273254) (lf 12013838499) (lf 12013838499)) (lf 129757137731786) (lf 16040943847) (lf 1638472))) (node (node (node (lf 10537246853) (lf 972891876976427088) (lf 10537246853) (lf 10537246853)) (lf 8707709974640019669132) (lf 136904298930377) (lf 3187075)) (node (node (lf 10805764245) (lf 5682263784414951669772) (lf 10805764245) (lf 10805764245)) (lf 12953559213) (lf 123710025179345) (lf 3227975)) (node (node (lf 4228128799) (lf 828753601236353050) (lf 4228128799) (lf 4228128799)) (lf 1646665) (lf 9076843046387410583718) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 101166881472560) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7449862223) (lf 2023635) (lf 1867876))) (node (node (node (lf 1140957193) (lf 747680004065902600) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 120410684874907) (lf 3326221)) (node (node (lf 50029859676187) (lf 828747003226963980) (lf 50029859676187) (lf 50029859676187)) (lf 12819325087) (lf 1859683) (lf 3473749)) (node (node (lf 14966579351) (lf 8560181050895361425440) (lf 14966579351) (lf 14966579351)) (lf 57729259970569) (lf 128108541542600) (lf 126454307012636)) (node (node (lf 3288637449) (lf 1071965575314260038) (lf 3288637449) (lf 3288637449)) (lf 14027448521) (lf 1693419988130267224) (lf 136352327729216)))) (node (node (node (node (lf 1335429) (lf 128658162139236) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 48933972254741) (lf 2105565)) (node (node (lf 1812127763) (lf 93463052107784) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 14832803997) (lf 3244321)) (node (node (lf 1286173) (lf 972854491232108556) (lf 1286173) (lf 1286173)) (lf 9445602263833815416992) (lf 107598678076773038304034852) (lf 3506533)) (node (node (lf 123708011454621) (lf 1044925280483311652) (lf 123708011454621) (lf 123708011454621)) (lf 14698504387) (lf 7315742765) (lf 9150638997438796218412))) (node (node (node (lf 11074117765) (lf 134702523793446) (lf 11074117765) (lf 11074117765)) (lf 95119232770189) (lf 6510288969) (lf 16040845503)) (node (node (lf 10537312403) (lf 130854232637448) (lf 10537312403) (lf 10537312403)) (lf 105016045559963) (lf 1843297) (lf 3350935)) (node (node (lf 103914654638221) (lf 8560081965106489327636) (lf 103914654638221) (lf 103914654638221)) (lf 11953940559313576148996) (lf 128108608643239) (lf 3506547)) (node (node (lf 15235080355) (lf 1044936279760633894) (lf 15235080355) (lf 15235080355)) (lf 129757137682572) (lf 16040911055) (lf 128657088397396))) (node (node (node (lf 385041) (lf 747674506507681800) (lf 385041) (lf 385041)) (lf 3288719399) (lf 1117015867454554312) (lf 3449251)) (node (node (lf 14564139159) (lf 6272559594774731063308) (lf 14564139159) (lf 14564139159)) (lf 1564735) (lf 141302345490593) (lf 3244363)) (node (node (lf 6375596059) (lf 8560027928508030550048) (lf 6375596059) (lf 6375596059)) (lf 40136939708425) (lf 7047274597) (lf 3506557)) (node (node (lf 127005338427555) (lf 1044936280431722544) (lf 127005338427555) (lf 127005338427555)) (lf 16040730831) (lf 1728691) (lf 136355146301546))) (node (node (node (lf 2214731785) (lf 747685501624123400) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 990912328639266970) (lf 3260687)) (node (node (lf 10404224882845128286226) (lf 828750301761896460) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 175926223028272) (lf 6913024067) (lf 3277145)) (node (node (lf 53330676293661) (lf 7305658340891777351716) (lf 53330676293661) (lf 53330676293661)) (lf 57730333745161) (lf 61030211084363) (lf 105564659515436)) (node (node (lf 1333122667527847972) (lf 8560262132181328658494) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 14027399313) (lf 136905775456473) (lf 9150593976835685220424)))) (node (node (node (node (lf 1597603) (lf 136355146301546) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 9003002018649834406036) (lf 1941725)) (node (node (lf 14161191059) (lf 96761587040264) (lf 14161191059) (lf 14161191059)) (lf 102266595197074) (lf 53332690034767) (lf 3457321)) (node (node (lf 18143888187405) (lf 828747003763834900) (lf 18143888187405) (lf 18143888187405)) (lf 5570601027) (lf 1099008067021611234) (lf 3359083)) (node (node (lf 123708011454609) (lf 7969759143044550311974) (lf 123708011454609) (lf 123708011454609)) (lf 1053962173398212802) (lf 15906726061) (lf 128655343566906))) (node (node (node (lf 1155085) (lf 1103500667773452336) (lf 1155085) (lf 1155085)) (lf 130304007577765) (lf 66526963769429) (lf 140753462083774)) (node (node (lf 14295474325) (lf 127550328700936) (lf 14295474325) (lf 14295474325)) (lf 102816351084699) (lf 53332287299617) (lf 3506497)) (node (node (lf 8117288054694580748428) (lf 6494001593950499291158) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6912860231) (lf 135805324288199) (lf 3424633)) (node (node (lf 1351717) (lf 7969885243834116915238) (lf 1351717) (lf 1351717)) (lf 5436465223) (lf 811091) (lf 125358956118106))) (node (node (node (lf 1302673) (lf 972854491231649800) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 50033349713947) (lf 3211529)) (node (node (lf 14564139169) (lf 666609715228344332) (lf 14564139169) (lf 14564139169)) (lf 4228341807) (lf 123709622460577) (lf 3178833)) (node (node (lf 10805829787) (lf 7969741125347505913888) (lf 10805829787) (lf 10805829787)) (lf 57730333745223) (lf 7047258185) (lf 102265050841116)) (node (node (lf 15436464295) (lf 8560181059691454447664) (lf 15436464295) (lf 15436464295)) (lf 14966972615) (lf 958549) (lf 125356808634426))) (node (node (node (lf 5436088337) (lf 792723697592205320) (lf 5436088337) (lf 5436088337)) (lf 3288719405) (lf 6241869853) (lf 3195157)) (node (node (lf 120407194837147) (lf 6494001588452941152268) (lf 120407194837147) (lf 120407194837147)) (lf 106115691421857) (lf 15369789635) (lf 3490139)) (node (node (lf 87046201075363972919820304) (lf 828759099465662500) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 128107668971721) (lf 109412288176133265261609034) (lf 126455380754476)) (node (node (lf 10994520702001000833058) (lf 972891874627551300) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1728595) (lf 136904835801273) (lf 123159530176596)))) (node (node (node (node (lf 2483101701) (lf 666609718516678668) (lf 2483101701) (lf 2483101701)) (lf 26941055082509) (lf 6376071191) (lf 17249001711)) (node (node (lf 12013756563) (lf 104465953177608) (lf 12013756563) (lf 12013756563)) (lf 170428463464486) (lf 123710025195727) (lf 3309867)) (node (node (lf 88521223397525) (lf 828750302298767380) (lf 88521223397525) (lf 88521223397525)) (lf 14161600707) (lf 1892455) (lf 3162479)) (node (node (lf 2885984291) (lf 8560081975002093977638) (lf 2885984291) (lf 2885984291)) (lf 14832722061) (lf 1957999) (lf 136352327729216))) (node (node (node (lf 1206988891270258692) (lf 134705745166440) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 6936768500368374268044) (lf 15101272277) (lf 2105537)) (node (node (lf 1237015) (lf 972891874627551240) (lf 1237015) (lf 1237015)) (lf 846779546229620890) (lf 12986944727638820388896) (lf 3227973)) (node (node (lf 8117414157133615890572) (lf 828750302701420570) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1035941177416278210) (lf 135805726941383) (lf 3539321)) (node (node (lf 94569074278532) (lf 891806189405896746) (lf 94569074278532) (lf 94569074278532)) (lf 6375989323) (lf 2007267) (lf 125359358771296))) (node (node (node (lf 1695903) (lf 747678904554258440) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 122610379350219) (lf 3178765)) (node (node (lf 118759605059732) (lf 7969660049559096819724) (lf 118759605059732) (lf 118759605059732)) (lf 12953575611) (lf 9445746397716005191840) (lf 3293521)) (node (node (lf 10671579287) (lf 891813892027105312) (lf 10671579287) (lf 10671579287)) (lf 57729796874309) (lf 136904835915977) (lf 125354795368476)) (node (node (lf 7046750245) (lf 114361557975108) (lf 7046750245) (lf 7046750245)) (lf 12396644407632502259728) (lf 2040055) (lf 123158187999296))) (node (node (node (lf 14026940557) (lf 972867685371379720) (lf 14026940557) (lf 14026940557)) (lf 4362477585) (lf 15101305051) (lf 3195163)) (node (node (lf 102815008776339) (lf 8560081960708442816524) (lf 102815008776339) (lf 102815008776339)) (lf 106115557171377) (lf 15504007331) (lf 3408225)) (node (node (lf 123705863954589) (lf 8560081973902582349860) (lf 123705863954589) (lf 123705863954589)) (lf 127557846040777) (lf 131407411962027) (lf 8633913990591875072044)) (node (node (lf 129204361732267) (lf 8560226107782356140102) (lf 129204361732267) (lf 129204361732267)) (lf 14698586323) (lf 1007723) (lf 136353669906516))))) (node (node (node (node (node (lf 548899) (lf 125359358771296) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 981901281160872082) (lf 1711434936395595868)) (node (node (lf 1204243) (lf 891803990382395400) (lf 1204243) (lf 1204243)) (lf 97318457409680) (lf 1843421) (lf 3522845)) (node (node (lf 981886983952629915) (lf 1044936278015803404) (lf 981886983952629915) (lf 981886983952629915)) (lf 9445602264933595545776) (lf 57731139018789) (lf 3391845)) (node (node (lf 15100813469) (lf 8560145024297365651492) (lf 15100813469) (lf 15100813469)) (lf 13893198019) (lf 1062978719843958954) (lf 125355869110316))) (node (node (node (lf 4630683653) (lf 1103500666968145956) (lf 4630683653) (lf 4630683653)) (lf 97318390292621) (lf 6510288981) (lf 16577847519)) (node (node (lf 1243008891726479364) (lf 118759604551688) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11585104751532957909034) (lf 14967070927) (lf 3359035)) (node (node (lf 103914386186381) (lf 6494001592850987663380) (lf 103914386186381) (lf 103914386186381)) (lf 55531042054213) (lf 13208364209916567371814) (lf 3359091)) (node (node (lf 15235063971) (lf 936849888703545382) (lf 15235063971) (lf 15235063971)) (lf 120960239353996) (lf 131407411994831) (lf 119860995244116))) (node (node (node (lf 11610988677) (lf 666609712007053320) (lf 11610988677) (lf 11610988677)) (lf 8707709976289488437388) (lf 15101272265) (lf 3195139)) (node (node (lf 14563860629) (lf 5903624713299868942348) (lf 14563860629) (lf 14563860629)) (lf 12953559197) (lf 141302345490649) (lf 3342663)) (node (node (lf 6375612447) (lf 747682205102555162) (lf 6375612447) (lf 6375612447)) (lf 44535120453701) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 125355869642884) (lf 891813893100847152) (lf 125355869642884) (lf 125355869642884)) (lf 14027448523) (lf 2023603) (lf 136354743648356))) (node (node (node (lf 2214731789) (lf 792716001010696200) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 999920078253867210) (lf 3162383)) (node (node (lf 50031738724379) (lf 693631312992616460) (lf 50031738724379) (lf 50031738724379)) (lf 864796144299262110) (lf 6913040483) (lf 3490133)) (node (node (lf 14966841503) (lf 8560262115688654241824) (lf 14966841503) (lf 14966841503)) (lf 57730333810761) (lf 136355080093896) (lf 128653330300956)) (node (node (lf 7046832165) (lf 1044949475108126800) (lf 7046832165) (lf 7046832165)) (lf 15101206735) (lf 206716307144808) (lf 8265096218100487585864)))) (node (node (node (node (lf 1597573) (lf 9150639028225121796196) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 102762974726248130400632900) (lf 2105533)) (node (node (lf 10134659219) (lf 891806189405683720) (lf 10134659219) (lf 10134659219)) (lf 483379) (lf 1810589) (lf 3277089)) (node (node (lf 18143888236565) (lf 7969885229540465754124) (lf 18143888236565) (lf 18143888236565)) (lf 1597507) (lf 130307766132963) (lf 3424615)) (node (node (lf 12953329809) (lf 7969885242734605287460) (lf 12953329809) (lf 12953329809)) (lf 15772246211) (lf 7315693613) (lf 136350985551916))) (node (node (node (lf 11074183301) (lf 101166210834470) (lf 11074183301) (lf 11074183301)) (lf 103915460059277) (lf 8120967257) (lf 140753999085790)) (node (node (lf 14295408787) (lf 108856349327368) (lf 14295408787) (lf 14295408787)) (lf 105015911276715) (lf 53332690018385) (lf 3375425)) (node (node (lf 121506840682637) (lf 1044936278552674324) (lf 121506840682637) (lf 121506840682637)) (lf 11953940565910847266820) (lf 135805726957799) (lf 3252619)) (node (node (lf 12013887651) (lf 1071957877524906022) (lf 12013887651) (lf 12013887651)) (lf 129757137731724) (lf 16040911023) (lf 1736788))) (node (node (node (lf 647185) (lf 792710503452475400) (lf 647185) (lf 647185)) (lf 4228259887) (lf 1794139) (lf 3514795)) (node (node (lf 12416458901) (lf 6493920523659648335884) (lf 12416458901) (lf 12416458901)) (lf 4362592315) (lf 123709890961617) (lf 3260747)) (node (node (lf 4228112407) (lf 6494001599448057430048) (lf 4228112407) (lf 4228112407)) (lf 48933703852103) (lf 8121032807) (lf 3539325)) (node (node (lf 11678310562) (lf 891809487940780080) (lf 11678310562) (lf 11678310562)) (lf 13893198023) (lf 1108019663920054450) (lf 2031736))) (node (node (node (lf 3288473609) (lf 792721498568917000) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 999919527894007962) (lf 3293455)) (node (node (lf 10404368998033204142098) (lf 720652910756888588) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 175926223028256) (lf 6913024035) (lf 3359067)) (node (node (lf 53330676293649) (lf 7969741127546529169444) (lf 53330676293649) (lf 53330676293649)) (lf 119311039013063) (lf 61030211084331) (lf 116559775957036)) (node (node (lf 1333122667527831560) (lf 936857579513495620) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 15101206673) (lf 136905775456441) (lf 125357748158536)))) (node (node (node (node (lf 106663500726404) (lf 134704670638088) (lf 106663500726404) (lf 106663500726404)) (lf 26941055131685) (lf 1098999269653364884) (lf 1941693)) (node (node (lf 10403111059) (lf 891809487940616200) (lf 10403111059) (lf 10403111059)) (lf 4228276263) (lf 53332690034719) (lf 3162411)) (node (node (lf 51129505521677) (lf 693635711039127572) (lf 51129505521677) (lf 51129505521677)) (lf 6644342851) (lf 9003074085041039229092) (lf 3391851)) (node (node (lf 8265006124671624773776) (lf 828759099599880230) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14832771275) (lf 1941733) (lf 1523770))) (node (node (node (lf 9887652997286160605188) (lf 1103509463866605616) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 103915728511117) (lf 66526426865737) (lf 135255903944894)) (node (node (lf 14295408773) (lf 936857579513495560) (lf 14295408773) (lf 14295408773)) (lf 855787295844221098) (lf 12986944728738600517712) (lf 3522881)) (node (node (lf 8117414157133615939732) (lf 828753600967917590) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12027736546106405347394) (lf 135805324288167) (lf 3449251)) (node (node (lf 6778363941) (lf 8560181054193896308774) (lf 6778363941) (lf 6778363941)) (lf 6376005711) (lf 811059) (lf 128657491050586))) (node (node (node (lf 1433745) (lf 1044912086343319560) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 104576584825608357357961290) (lf 3227913)) (node (node (lf 101165808402580) (lf 7305577262904345001996) (lf 101165808402580) (lf 101165808402580)) (lf 11732417495893935505438) (lf 141302345375905) (lf 3211601)) (node (node (lf 10805829783) (lf 8560036935707285307424) (lf 10805829783) (lf 10805829783)) (lf 48933166964745) (lf 8121032777) (lf 116558702215196)) (node (node (lf 126455515504802) (lf 1044939579503476798) (lf 126455515504802) (lf 126455515504802)) (lf 16040714439) (lf 2040053) (lf 9150611983537613340730))) (node (node (node (lf 5436219409) (lf 101166075904008) (lf 5436219409) (lf 5436219409)) (lf 4362477615) (lf 6510321749) (lf 3227925)) (node (node (lf 102814874558611) (lf 828753600296828940) (lf 102814874558611) (lf 102814874558611)) (lf 106115691389105) (lf 15369789603) (lf 3277151)) (node (node (lf 10625756967207516225552) (lf 7010555471708161441828) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 118761216090310) (lf 109412288176133265261609002) (lf 128654404042796)) (node (node (lf 10994736874783114616866) (lf 1044949469739221060) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 696403) (lf 9445854497302812360920) (lf 9150593983432754987092)))) (node (node (node (node (lf 4630585349) (lf 1103463281961631756) (lf 4630585349) (lf 4630585349)) (lf 59926672416781) (lf 5973270551) (lf 17249001695)) (node (node (lf 14161240211) (lf 12348588040) (lf 14161240211) (lf 14161240211)) (lf 16711688377) (lf 15101321435) (lf 3391789)) (node (node (lf 88521223397517) (lf 720657308803399700) (lf 88521223397517) (lf 88521223397517)) (lf 15235342531) (lf 61029942616135) (lf 3260783)) (node (node (lf 2886000675) (lf 855785095410728998) (lf 2886000675) (lf 2886000675)) (lf 15906463885) (lf 1648378493627121710) (lf 116561655005256))) (node (node (node (lf 95118293082253) (lf 127555697860712) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486564) (lf 136903762026697) (lf 17249018081)) (node (node (lf 2080563219) (lf 1044949469739221000) (lf 2080563219) (lf 2080563219)) (lf 12953559227) (lf 123710025212121) (lf 3342661)) (node (node (lf 1302559) (lf 720660607338283034) (lf 1302559) (lf 1302559)) (lf 126457260597442) (lf 131407143297191) (lf 3187075)) (node (node (lf 125355869642914) (lf 972870983906525226) (lf 125355869642914) (lf 125355869642914)) (lf 7449731147) (lf 2007251) (lf 128657893703776))) (node (node (node (lf 1695919) (lf 792714901499052040) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 122610245066955) (lf 3195149)) (node (node (lf 118759605141654) (lf 8191020978444014092300) (lf 118759605141654) (lf 118759605141654)) (lf 12953575599) (lf 9445746397716005126304) (lf 3342673)) (node (node (lf 12819095707) (lf 1044936279357980704) (lf 12819095707) (lf 12819095707)) (lf 44535120437257) (lf 136904835899593) (lf 1277980)) (node (node (lf 3288653833) (lf 122058139484228) (lf 3288653833) (lf 3288653833)) (lf 1513254010252492816) (lf 16712130791) (lf 9150593972437638709312))) (node (node (node (lf 11879587985) (lf 1044925280483049480) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 14832853205) (lf 3244315)) (node (node (lf 120409073901723) (lf 855785093665898508) (lf 120409073901723) (lf 120409073901723)) (lf 106115557105825) (lf 15772442819) (lf 3440993)) (node (node (lf 12953329823) (lf 101166076166180) (lf 12953329823) (lf 12953329823)) (lf 1663051) (lf 131407411765419) (lf 105564659515436)) (node (node (lf 102815948431523) (lf 8560262136579375169606) (lf 102815948431523) (lf 102815948431523)) (lf 14295916739) (lf 1007707) (lf 125358956118106))))) (node (node (node (node (node (lf 1161964990027153412) (lf 136354475212896) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 129205167055019) (lf 1744981) (lf 2105589)) (node (node (lf 1543675923) (lf 972868784883023880) (lf 1543675923) (lf 1543675923)) (lf 105564995960976) (lf 15101304989) (lf 3178785)) (node (node (lf 981886983818403986) (lf 1071957875780075532) (lf 981886983818403986) (lf 981886983818403986)) (lf 9445602264933595545760) (lf 107598678076773038304280644) (lf 3424613)) (node (node (lf 106113677893777) (lf 891802890871013412) (lf 106113677893777) (lf 106113677893777)) (lf 14698537163) (lf 1941613) (lf 9150611975841031946284))) (node (node (node (lf 4630814725) (lf 1103509463061299236) (lf 4630814725) (lf 4630814725)) (lf 130304007577771) (lf 5973385289) (lf 16577847487)) (node (node (lf 10182981046450943836164) (lf 122058139484168) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11585104751532957909018) (lf 14967070879) (lf 3391803)) (node (node (lf 88521223348365) (lf 828753600833699860) (lf 88521223348365) (lf 88521223348365)) (lf 46734143692805) (lf 131407277777123) (lf 3391859)) (node (node (lf 11476983971) (lf 972878685722574886) (lf 11476983971) (lf 11476983971)) (lf 129756332376204) (lf 16040943823) (lf 123159530176596))) (node (node (node (lf 11611119757) (lf 693631310173929480) (lf 11611119757) (lf 11611119757)) (lf 1433647) (lf 16711950553) (lf 3227907)) (node (node (lf 12416458903) (lf 6051198665889813790732) (lf 12416458903) (lf 12416458903)) (lf 12684992669) (lf 123710025179297) (lf 3162443)) (node (node (lf 2080595991) (lf 828759098794573850) (lf 2080595991) (lf 2080595991)) (lf 48933166964805) (lf 1908841) (lf 3441021)) (node (node (lf 319523) (lf 936849889374634032) (lf 319523) (lf 319523)) (lf 14027448519) (lf 1859795) (lf 1884262))) (node (node (node (lf 3288473613) (lf 720660604922314760) (lf 3288473613) (lf 3288473613)) (lf 12819226795) (lf 999920078253867162) (lf 3211535)) (node (node (lf 50031738740763) (lf 7305604284502109274124) (lf 50031738740763) (lf 50031738740763)) (lf 1581121) (lf 7181475939) (lf 3359063)) (node (node (lf 1318945) (lf 6494001601647080685604) (lf 1318945) (lf 1318945)) (lf 48933703852041) (lf 136355080077512) (lf 136349911810076)) (node (node (lf 7046733833) (lf 1044953873154637912) (lf 7046733833) (lf 7046733833)) (lf 123709085573321) (lf 206716307144792) (lf 9150539933640156676168)))) (node (node (node (node (lf 1335443) (lf 136354743648356) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 102762974726248130400632852) (lf 2007277)) (node (node (lf 10403094675) (lf 972870983906312200) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 1826911) (lf 3326241)) (node (node (lf 18143888236557) (lf 8560262104693537964044) (lf 18143888236557) (lf 18143888236557)) (lf 4765294659) (lf 128108474425509) (lf 3457383)) (node (node (lf 15100813457) (lf 8560262117887677497380) (lf 15100813457) (lf 15100813457)) (lf 15772377291) (lf 15906726117) (lf 119859250413626))) (node (node (node (lf 90169886736517) (lf 972868787232243750) (lf 90169886736517) (lf 90169886736517)) (lf 103915728511141) (lf 8120901705) (lf 140753999085758)) (node (node (lf 117108525670547) (lf 114354578554888) (lf 117108525670547) (lf 117108525670547)) (lf 105015911276699) (lf 53332690018337) (lf 3408193)) (node (node (lf 103914386137229) (lf 6125057705276382412822) (lf 103914386137229) (lf 103914386137229)) (lf 1630279) (lf 131407277777095) (lf 3375481)) (node (node (lf 15235113123) (lf 891803990382641190) (lf 15235113123) (lf 15235113123)) (lf 1695823) (lf 1076488969238724782) (lf 136353669906516))) (node (node (node (lf 647215) (lf 76970377445384) (lf 647215) (lf 647215)) (lf 7449485359) (lf 51133398212635) (lf 3547567)) (node (node (lf 14563942549) (lf 828743704692031500) (lf 14563942549) (lf 14563942549)) (lf 35738356244527) (lf 123709890896033) (lf 3293515)) (node (node (lf 6375596055) (lf 828753601639006240) (lf 6375596055) (lf 6375596055)) (lf 57729796874311) (lf 7047274569) (lf 3383707)) (node (node (lf 126455515504802) (lf 972874282441408560) (lf 126455515504802) (lf 126455515504802)) (lf 14966972619) (lf 991349) (lf 9150593969139103825978))) (node (node (node (lf 5435957257) (lf 1044923081459761160) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 6510321755) (lf 3326223)) (node (node (lf 10404369013426501148690) (lf 7305631306099873546252) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1441187619047604256) (lf 15504023779) (lf 3391835)) (node (node (lf 10625612834976808796176) (lf 8560036937906308562980) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 128107132035271) (lf 59930565173323) (lf 119858310889516)) (node (node (lf 1400875) (lf 972886377069330500) (lf 1400875) (lf 1400875)) (lf 123709085524113) (lf 141303956185305) (lf 136352864600136)))) (node (node (node (node (lf 872488965) (lf 118755510910984) (lf 872488965) (lf 872488965)) (lf 26941055131661) (lf 1098999269854716052) (lf 1810621)) (node (node (lf 12013723795) (lf 972874282441244680) (lf 12013723795) (lf 12013723795)) (lf 4228276247) (lf 6510338079) (lf 3195179)) (node (node (lf 10478164982626875818004) (lf 7305604288900155785236) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 5033746499) (lf 1099005867797004452) (lf 3441003)) (node (node (lf 1335331) (lf 7305703377987562766374) (lf 1335331) (lf 1335331)) (lf 15906513099) (lf 15906676909) (lf 125357211287616))) (node (node (node (lf 1206980094371930116) (lf 134704671424600) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 103915460010125) (lf 12691900407449987481672) (lf 2105593)) (node (node (lf 117108525670533) (lf 972886377069330440) (lf 117108525670533) (lf 117108525670533)) (lf 855787295844221082) (lf 12986944728738600517664) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 828759098526138390) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 113812943986883) (lf 128108608413863) (lf 3473785)) (node (node (lf 125905692565667) (lf 7969903258232626429990) (lf 125905692565667) (lf 125905692565667)) (lf 7449747535) (lf 13651140117477859147826) (lf 1785946))) (node (node (node (lf 1695889) (lf 693635708220506120) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 104576584825608357357961242) (lf 3260681)) (node (node (lf 118757994446996) (lf 7453151215494289850380) (lf 118757994446996) (lf 118757994446996)) (lf 106115691405487) (lf 9445746397716005191888) (lf 3244369)) (node (node (lf 12819112095) (lf 828759099197227040) (lf 12819112095) (lf 12819112095)) (lf 57729259986953) (lf 136904835916005) (lf 119857237147676)) (node (node (lf 3288653861) (lf 108863999754308) (lf 3288653861) (lf 3288653861)) (lf 16040845519) (lf 2007269) (lf 9150639005135377612858))) (node (node (node (lf 10805715085) (lf 90164517175304) (lf 10805715085) (lf 10805715085)) (lf 4362477613) (lf 6510321693) (lf 3326229)) (node (node (lf 120407060603027) (lf 8560036924712169029644) (lf 120407060603027) (lf 120407060603027)) (lf 106115691323553) (lf 15772475619) (lf 3318163)) (node (node (lf 10805829789) (lf 7305703376888051138596) (lf 10805829789) (lf 10805829789)) (lf 127557309112518) (lf 109412288167125515646877738) (lf 1409068)) (node (node (lf 10994736881380318601250) (lf 1044953867785797700) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 6107603027) (lf 9445854497302812360888) (lf 125358553464916)))) (node (node (node (node (lf 1409392645) (lf 1103500665357533196) (lf 1409392645) (lf 1409392645)) (lf 11068532859376786292772) (lf 6375923735) (lf 17249001663)) (node (node (lf 7748434236364146507923) (lf 108863999754248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16644571321) (lf 123710025195679) (lf 3359031)) (node (node (lf 103914654638235) (lf 7305631310497920057364) (lf 103914654638235) (lf 103914654638235)) (lf 14161633475) (lf 61029942616103) (lf 3285391)) (node (node (lf 11208532131) (lf 101166210383910) (lf 11208532131) (lf 11208532131)) (lf 14832771213) (lf 1648378493358686254) (lf 123158724870216))) (node (node (node (lf 10537279629) (lf 134705744511044) (lf 10537279629) (lf 10537279629)) (lf 8707655931444491223180) (lf 14564368585) (lf 17249018049)) (node (node (lf 253975) (lf 1044953867785797640) (lf 253975) (lf 253975)) (lf 12685107373) (lf 123710025212113) (lf 3162439)) (node (node (lf 2214846491) (lf 7305631313796454940698) (lf 2214846491) (lf 2214846491)) (lf 126457663258823) (lf 9076870068535266394310) (lf 3219847)) (node (node (lf 1026915284114751620) (lf 7969885246033140170794) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6375989319) (lf 2007219) (lf 1835104))) (node (node (node (lf 113261375897744) (lf 1044916484389896200) (lf 113261375897744) (lf 113261375897744)) (lf 11879702695) (lf 122610245066907) (lf 3244301)) (node (node (lf 118759605141652) (lf 8559955859918876213260) (lf 118759605141652) (lf 118759605141652)) (lf 12953575583) (lf 9445746397715736690848) (lf 3375445)) (node (node (lf 14966579355) (lf 1044923081460056096) (lf 14966579355) (lf 14966579355)) (lf 57730333745221) (lf 1117020816129425608) (lf 123155772080156)) (node (node (lf 7046832167) (lf 936857586492899398) (lf 7046832167) (lf 7046832167)) (lf 12396644407632502259728) (lf 2023655) (lf 125357211287616))) (node (node (node (lf 14027071633) (lf 792724797103849480) (lf 14027071633) (lf 14027071633)) (lf 106114751766673) (lf 1810651) (lf 3277083)) (node (node (lf 120409073868947) (lf 101164465553420) (lf 120409073868947) (lf 120409073868947)) (lf 106115288670369) (lf 15772442787) (lf 3490145)) (node (node (lf 15100813471) (lf 891813892295540772) (lf 15100813471) (lf 15100813471)) (lf 1486237360290619458) (lf 1071986469458690250) (lf 116559775957036)) (node (node (lf 129204227498147) (lf 8560262142076933308496) (lf 129204227498147) (lf 129204227498147)) (lf 14295916691) (lf 1007675) (lf 128657491050586))))) (node (node (node (node (node (lf 1204357) (lf 126459138850916) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 51133264076869) (lf 2105581)) (node (node (lf 1812111379) (lf 1044926379994693640) (lf 1812111379) (lf 1812111379)) (lf 105564995944592) (lf 1810645) (lf 3211553)) (node (node (lf 981886983952621714) (lf 891789696731480076) (lf 981886983952621714) (lf 981886983952621714)) (lf 9445602264933595480224) (lf 107598678076773038304280612) (lf 3457381)) (node (node (lf 123705863938193) (lf 972867685371641892) (lf 123705863938193) (lf 123705863938193)) (lf 15772278987) (lf 7315742821) (lf 128654404042796))) (node (node (node (lf 10000375941) (lf 101166210785318) (lf 10000375941) (lf 10000375941)) (lf 103915460059301) (lf 8120901717) (lf 16577716415)) (node (node (lf 1243039678052057092) (lf 127555697704968) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 105016045559979) (lf 1008928926708908190) (lf 3162431)) (node (node (lf 103914654638229) (lf 8560036929110215540756) (lf 103914654638229) (lf 103914654638229)) (lf 11953868501719538221060) (lf 128108608643271) (lf 3424627)) (node (node (lf 12013854883) (lf 999900283486847014) (lf 12013854883) (lf 12013854883)) (lf 1062970472298791052) (lf 16040943791) (lf 125358553464916))) (node (node (node (lf 774704907479523460) (lf 720652908340805640) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288719403) (lf 16711885001) (lf 3350935)) (node (node (lf 14563942551) (lf 6124985642184786214924) (lf 14563942551) (lf 14563942551)) (lf 864795044787617948) (lf 123710025113761) (lf 3195211)) (node (node (lf 4228112411) (lf 101165405077530) (lf 4228112411) (lf 4228112411)) (lf 57729259987013) (lf 57731273498697) (lf 3473789)) (node (node (lf 843815) (lf 999900284157935664) (lf 843815) (lf 843815)) (lf 14966989007) (lf 1859763) (lf 1917034))) (node (node (node (lf 5435957261) (lf 101165404733448) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 999920078253801626) (lf 3244303)) (node (node (lf 50031738707987) (lf 8559982881516640485388) (lf 50031738707987) (lf 50031738707987)) (lf 35738356162593) (lf 7181492323) (lf 3490135)) (node (node (lf 53328528777233) (lf 828753601907441700) (lf 53328528777233) (lf 53328528777233)) (lf 57729796874249) (lf 1925227) (lf 102266124582956)) (node (node (lf 7046832137) (lf 1071984267011932264) (lf 7046832137) (lf 7046832137)) (lf 15101206729) (lf 141303956300009) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 136354877866086) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 1098999269854716114) (lf 2007229)) (node (node (lf 12013707411) (lf 101166881308680) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 6510338139) (lf 3424553)) (node (node (lf 15944730714125) (lf 6125012668180596998164) (lf 15944730714125) (lf 15944730714125)) (lf 5033730115) (lf 130307766132901) (lf 3539303)) (node (node (lf 15101075617) (lf 828755801064947750) (lf 15101075617) (lf 15101075617)) (lf 129207314800843) (lf 1941739) (lf 123157785346106))) (node (node (node (lf 1188989885118226436) (lf 134702523875376) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 97318390243469) (lf 53332287332425) (lf 140753998954686)) (node (node (lf 10537312389) (lf 118753161936904) (lf 10537312389) (lf 10537312389)) (lf 105015911211163) (lf 53332689952801) (lf 3440961)) (node (node (lf 6936696433977169445004) (lf 6493992586751244533782) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6912811079) (lf 131407277777063) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 972868784883269670) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5436465227) (lf 1007715) (lf 123159932829786))) (node (node (node (lf 1216014783430770704) (lf 891789696731021320) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 3154468903) (lf 52232909840411) (lf 3178761)) (node (node (lf 14564139157) (lf 7010429357724455305228) (lf 14564139157) (lf 14564139157)) (lf 4362592303) (lf 141302345441489) (lf 3342667)) (node (node (lf 6375858207) (lf 7674593220167616217120) (lf 6375858207) (lf 6375858207)) (lf 44535120453641) (lf 8121032805) (lf 94568469331996)) (node (node (lf 15436406946) (lf 7969885249331675054128) (lf 15436406946) (lf 15436406946)) (lf 16040714443) (lf 958565) (lf 8634103149472806371386))) (node (node (node (lf 3288604689) (lf 747687700647411720) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 6241869909) (lf 3178773)) (node (node (lf 102815008792731) (lf 8560009903114404757516) (lf 102815008792731) (lf 102815008792731)) (lf 175926222913568) (lf 15772459235) (lf 3440987)) (node (node (lf 10625756950164884652048) (lf 828755800930730020) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 128107668906183) (lf 61030076604459) (lf 123156845821996)) (node (node (lf 58827831877675) (lf 1044943972181000260) (lf 58827831877675) (lf 58827831877675)) (lf 1008921229322158224) (lf 141303956185273) (lf 119860995244116)))) (node (node (node (node (lf 1409359877) (lf 134705744510984) (lf 1409359877) (lf 1409359877)) (lf 24741897609229) (lf 6376071239) (lf 1153055660864929980)) (node (node (lf 14161207443) (lf 1044931877552914440) (lf 14161207443) (lf 14161207443)) (lf 4228177943) (lf 12913153249393756454942) (lf 3260715)) (node (node (lf 10478164982626875817996) (lf 8559982885914686996500) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 13624729795) (lf 1099008066820260004) (lf 3457387)) (node (node (lf 2617548835) (lf 7969786164642314584102) (lf 2617548835) (lf 2617548835)) (lf 14027415693) (lf 1941677) (lf 1572928))) (node (node (node (lf 1206988890464952324) (lf 118759604838488) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 130303739076749) (lf 123709622493385) (lf 2105569)) (node (node (lf 954848892909928580) (lf 1044943972181000200) (lf 954848892909928580) (lf 954848892909928580)) (lf 855787295844155546) (lf 12986944728738600452128) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 1044936278686892054) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 113263121064130) (lf 131407143526599) (lf 3506553)) (node (node (lf 125905692565637) (lf 8781623047872106397734) (lf 125905692565637) (lf 125905692565637)) (lf 5302214727) (lf 2023669) (lf 136354072559706))) (node (node (node (lf 1433759) (lf 720657306387382280) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 104576584816600607743361050) (lf 3326217)) (node (node (lf 972878685320429716) (lf 7674512144379207122956) (lf 972878685320429716) (lf 972878685320429716)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3260753)) (node (node (lf 14966595743) (lf 8560081971703559094304) (lf 14966595743) (lf 14966595743)) (lf 48933703852101) (lf 128108608659657) (lf 123155772080156)) (node (node (lf 2617548809) (lf 111063023042628) (lf 2617548809) (lf 2617548809)) (lf 1712209) (lf 2007253) (lf 136351925076026))) (node (node (node (lf 11879456909) (lf 891802890870751240) (lf 11879456909) (lf 11879456909)) (lf 35737416605713) (lf 6241820701) (lf 3162395)) (node (node (lf 120409073885339) (lf 828759097855049740) (lf 120409073885339) (lf 120409073885339)) (lf 141300197744801) (lf 15504007363) (lf 3375457)) (node (node (lf 106113677910173) (lf 7969786163542802956324) (lf 106113677910173) (lf 106113677910173)) (lf 127557845983430) (lf 131407411962059) (lf 136350985551916)) (node (node (lf 102816082665643) (lf 7969930297422576746566) (lf 102816082665643) (lf 102816082665643)) (lf 745555) (lf 9445854497302812229816) (lf 128657088397396)))) (node (node (node (node (lf 2483134469) (lf 1103509462121775126) (lf 2483134469) (lf 2483134469)) (lf 11068532859376786243596) (lf 1540282755513466950) (lf 17248936159)) (node (node (lf 1220629) (lf 111063023042568) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 15101321423) (lf 3408183)) (node (node (lf 86322065875085) (lf 8560009907512451268628) (lf 86322065875085) (lf 86322065875085)) (lf 15235375299) (lf 57731273252903) (lf 3309935)) (node (node (lf 11476967587) (lf 891813892429758502) (lf 11476967587) (lf 11476967587)) (lf 15906513037) (lf 13503516619794991923246) (lf 128656283091016))) (node (node (node (lf 11611021453) (lf 972886379418288198) (lf 11611021453) (lf 11611021453)) (lf 8707709976289488486540) (lf 16711885013) (lf 17248821441)) (node (node (lf 10604437650) (lf 5534689831825006821388) (lf 10604437650) (lf 10604437650)) (lf 12685107357) (lf 123710025212065) (lf 3211591)) (node (node (lf 2214846487) (lf 8560009910810986151962) (lf 2214846487) (lf 2214846487)) (lf 126457663250626) (lf 9076870068535266394278) (lf 3375485)) (node (node (lf 125355399856260) (lf 855785096081817648) (lf 125355399856260) (lf 125355399856260)) (lf 7449731143) (lf 2023651) (lf 128658162139236))) (node (node (node (lf 1187857) (lf 738672804676943880) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 122610245001371) (lf 3260685)) (node (node (lf 1269787) (lf 8781316788803793485836) (lf 1269787) (lf 1269787)) (lf 12819325103) (lf 9445746396616225063072) (lf 3391829)) (node (node (lf 12819095703) (lf 7969885240535582031904) (lf 12819095703) (lf 12819095703)) (lf 48933166948361) (lf 136355080093924) (lf 125354795368476)) (node (node (lf 7046750217) (lf 1044943977549987910) (lf 7046750217) (lf 7046750217)) (lf 1513262256791027728) (lf 2039929) (lf 128655746220096))) (node (node (node (lf 14027202705) (lf 101166210138120) (lf 14027202705) (lf 14027202705)) (lf 864788446912544912) (lf 14832853149) (lf 3326235)) (node (node (lf 837756402579759250) (lf 891813890684928012) (lf 837756402579759250) (lf 837756402579759250)) (lf 141300197695665) (lf 1876069) (lf 3514795)) (node (node (lf 10805813393) (lf 936849888569327652) (lf 10805813393) (lf 10805813393)) (lf 1486246156383641666) (lf 1071986469458690218) (lf 119858310889516)) (node (lf 129205167038635) (lf 14698569923) (lf 1007725) (lf 9150639022727563657306))))))
set_option maxRecDepth 524288 in
private def p21445 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1e1e2833e8e87016c171423d87a6017211cc23d0c2608e23a0c58f0c2d16d620f86e70b691cf630186b305d51cee0a486fe8e670ed41ed472b8c6a28b2393c7450dfa12ca331c0730cc5191e1db86468e4301b457c471f8ba628da38ec3b115d515d62fc85748ae717e42b945718bf215c2229c5fb08a510362e8840c8bc717342f142a38bfa0a8a22bc5fb08ad11562fd845487db17ec1f642a58bfa0a92205c5d1081514262e785088a0b173c28245078b9e141a38cc7330e4d1c2e399870a8d1f1ccc34747058e661c1238bc7430e811a6e3a1869a8d031d0c34040058e560012339c72b0ce51bfe39d8ada8d8b1cec38c46b58e761b12359c6b50d651a0e35a86828dfb1bfc37e46f18dfe1bc2373c6ff0dcd1b8e37f86e28e231c8438b470d8e421c32383c7210e0d19163a686448db71d3438846a98d521b6a35dc6a90d751bd637a871e8de71c7437946e98e3a1ba2345c71d0d15190e39e86428d6f1cf435b46038e96180a3a2c7490c051d063a086028e531d1c30147238e8a180a2dac7290b69191639185b4800b191400246438c86001258dc13d16352c0e1e28b02958317ec5604a798bb629e252ec5d314b928ae03e8a2a8a27175428945f38ba617ca208c5d7082114462ea85108a2b175428a45178baa145a20ac5d70829103e2eb840e8827175c20945f58ba617d22fbc5d30bed28ee18b8a3a964318dc30b4b1f84da2aa258ec5930c2d2c6e043810b01d104c627d8012825f04c430a812e9633165c11d4a0b8c7e0b045054b178b2e0e82519c4c714651b3e35486ce8cef1cec33b4b15801a072a34ac15d161d19a60a9805c88a31a540fa444d88a2113439f404f8cd2013a589c44309bd2c4603f83c500b92c3e03f8b0d878e0172585c00d017d2a6654c8036961309841424b0785ce05b2582c6bd0c9d191e3238aec96070db429a833c8ccb013c363866495c30c545704b018d7e1b1e39e86c695ff096c02e4afd80ee2bee12e805c95f30d6c1ec4af780aa2bd602d82828cc70d3c1ed4641809e19043314af3802a00da578c6f50e3e1672577c05505092bb61d7831515d70d3c1994ae989a20fba573c001005d19b6336804e95cb022c05b4ae380a2015c1414ae18ade0e0256fc05703952b7632986d495b7198c02747258e861c942da4ad986d60fba56bc01b06c200ba547c04f151e05ca548c005009e2a4432146998dea1a6256ac05b07dd2b4e25783b314452b4636883dc8d731cac35c46c38d521b0a54cca99009d2b3e0148229159b067c0dc4acb8cca013a511c04f07ba288c3314ac9956a0bba563c061006600bc562c6530cb92b0e15081f0958311b41fb848f08a92aee02b8aba957f09d41774abd80f60bf455046a58e861a9255dc05105092ae603d8284956f1b6c354866095430974142422f80ee08bc5504ab58e621aba559c25d03952ac62f18aaf8c061cbc3a187408d231c843484aad808a04e2555c25d14fd1bee37d84b48ddb1d0c37647318e661cc2335c66b009d1b7e3a186de952b01d454a46718ce21cf43284aa987920172553c19d03712a960288a828d2b013c54886948d271cec3494aa38d12194e39586528cb71cf432d473f8b6a180c39f8722954300a40234a9f8e7a1a5254ec18906112a6e02780351533198c39d86588c8f1b0c02786470cd9199e333804e8d831cac3604a978786017254ac12515052a160278a850c9d2a4e13481ca8cfb1c7433e46798e7a19e235ec73b0d792a4639e8664951f2a143424a8d80a209fa545c68715131cf433847138e861c4a0e1c265041906ee0dd800903852a1e0498106950b1cec3314a83804e011a540c26914ff06740e54a7d801600440dc46a18bae121c207464d8c9a1a8253dc1a70352172a535c2c3091629aa53cc5d3087615642f946e5807a0eaa351c6e50d45192639886490d5e0ba2320c64114ef1b441ed4a758c0612dc53a87408c971bf432586b105d51aae0d180128d3b1aac3a6869c94eb1d0c37c47278e4e16d2539c5d90c591bae3a686ea8dcb1d3439646dd883e1b743a686e494e30ad415b828d041529be0d68a6d84ce082a535c185007a04d250cc5b9143129a6161861694cf09941044a65890e164c1d04a638b1e11f41c683a094c3178425986fb8e621ccc37d4a5f8baa1444308840e94bb18d42fa4909921208644e64a5b856a0ae40cf8a5984ca082a52bc19f044e082252ac3d11461294e16c82b494a30f2c18b8390949f0af415c4a4d80a201542534a4b87a229260b084a68d4f1cec3534a478c722916160861694870ce4520c5270a62172a51fc161017d28f630187050e661d120d1c1a10346172a51dc3cb066d28e61e68390946f17cc2ed833e946b0f5402e4a33878e28c60ab84a6945f120c1d54a2d8ba617642fb4a2b898e28a61e383ee944f015c0c94a2580f60bf41424a238e761b42269c4d3099a185a510c60305d21d043a186ac943f165c2dd8a1d89160b1430b4a1b8b7628661618a178916185a50ac6030dd61cfe3a6873e9427099c1064a118b9a178c2838a0f8e5e1c0e3a18702941b16ec505c5971413120c30b43ed88da11521f2c3e507da0172503c09b0201281621584270fe117962e685e494070fec1fe8012940317f414582cb0545074e0d2826303a527fe23685fb091e0fdc22941e9838e07a22f0c5cd0bc1) (ReplayFast.packedGroup 6 0x323623783f50815192632485e09917117c0804c8987de320e2658c82990f184c1d44c858372145a641c4cf0c2d2cb60318b2c99030d244f946b185de12e437e86b098ff134406c4ba197420d6c1b089f8974327ac1b389ee8dcf04a430b441f883e1b9c5d04c7d83ae25d263ac4cb18e931ee0888063006931e62888c778b8a104a63ac4cf073e185a62fc34d18bd31ce10c803696970bfc5a54c7186a60d2c1a288ac98df0d3c4f8435186a20d7445549fb93f627b41b489ee93f70d7c1b089fa98db0d241aa835313e931ae45b8345116131a61a2889285f30be45a94c678bb217ca605c46f181531960eb897e98c71784322872c98c317742a14c5f868e22b249ec4e50b0e141a44bc4ed0a25221e44b888691db0d244ec48e591ca24f408788ec91cb044408588e498bb121c2094865871a15f242bc3f908f6104a42ac597008a0eaa423c31506f9211642288571086043442a4845908a211c0878864908b04440858844964b2c940524c5b8686226a62ccc55113929762ec8a5c90d70afc4354c57803600bc19486b70ca114262c5850898ab0d3c1ad89d498a7165430b4c5187e6102a627c29b0e5524b620d892c939b0c344e6496992d207844ca4c4d83aa075c44a4c4b8d6e0c9a44bc1d5112d2ab61628aac90d711fc07b813290d321a40ee886a9297077c0f3894a925311fc30b485b9252216c0ef89229893076c0eb8970988f17142e481ae988b0af415a4c438d721b224abc3d30671254e4ab81db12a5310612680650ccd30fe53d81ca942f0afc50b4c3d889e03b261dc31f0b9530e604b80be986f047c5df4c358056145a619cab50bc106460c883eb09b530c61628135139e02340834c2f82f2309a388c7290e2215c2616c2bb0c2d30ae2ee862a948b18fc522474786ee1d1c1bc4c2988761a82282c4e50a09309e24284da97630c8c5d84a5789de2c9c52b857c984b0e341d4455789da155a611c4ef03f215fa610c2c50b2e011411f4c1f90fe26741a4899e983b13b4288463d8bb618f42fa4c1b8c7a10fc2fb45578aae1442284c1b30a112f6e5ed84b498330f9c26f4c178b3218c260ac6e30815304e24583a69823129c3184919890e0ea2488c919122204344664c0f886e103a606c4e50a0d302e1fa840c98130fe423445258a4a172a603c6a50d3d2b1600a802f158a2bca5dbcbb7081530162fd8716835b06ac0d685ca9807182c302828d1803172c0d682b897ff091c3354bfd87721bfa5fdc1e713512fe612a814f0ccd2fde0ad82af01fd2fd603d8bf382aa01725f8c2fd05012fbe03d8bed82ae01725f5c3d306792fa60cf820897cf240c00e892a97cb283c2f14be380fa01d446b4be1889e0df25efc56f06fd03a60a2808901d12f7656e83da97b71bf43a24a2d804628b25ecc26500b92f5e5288bd58b1e15fa338c35f081200bc33880a497a702640834bd18c6e18aa5e7c27d0582165c01f823e979b164c28b4bcb82b2024c05f4bb987962ee2143c15b055e09941714281850e014c1404aad89162ab25e4c7cb0a9e1f025e3c3f3084610325e2c445090a13625e1c63d0c2d2f06240840e977f023407f4bbd881e17142884bbb87f21a8252bc26714ad2ee618b83388e0b1c1438a4bb78dc61d125dac46d09692ece23d83f908212ec636f87030a0a16c42054baf81ee04da5d6c1ff149d2eae2468464975313bc2be4ba788fa0e342314ba588fe03dc2324ba38dc62e8639b85e4973f02d42094b9d89e613c40094b9b8862103404f8139075605941eb84b8973317042314b97857a185a5bfc46f16fd2ad655a82ea82f3061c0bc805c972b02c42084b93884e2e1a5c8c1ff0afd2e3e0678132971b2abc2f04b8b83fe0aca5c4c19f04152e1e55785e4970b189c15a411782d2045a5c1cac10dde1cc42f24b8189ca15d25bfc3f508ad2df61dd86fe96f701d402e4b79800e06e25bbca6b00b92dd6309861507412dce23e8468965b05b4596803296e300ac0df4b3980fa2ce2586c15700fa2c325b7c4f50af92c1603280211531273e2428138939b006c1a48333160a00ba4e5c9cd139e0d7c4e549cd86920d4c4e64b6d84c22dae1e485ac96d3056404980fe89bb165c1d4445d88ba281a26bc4dd0c12135a5b3c033165a05ba5b2c08d02a2046407f4b6380ce008401b4b278b1a2c9a5b0c0ff0206026c2314b5f80fe0a0a098c4fd02612d7622584a68a73003c0478091067e14de29b85390b952d6e244861696b30c6c18c85ca88a3094415084508603097c1798b5285f704ac5ac830105f6185a5acc045050d2d5e1e2833896ab19f432f803496a701fc1424b51821a05b25a7c3b30dfd2d3602882e296970be430b4b49802a0d6c59d4b478d520f725a2c10d00692d0e2c7858285d31a741744b4189de144259fc15f04be0bcc171427f84c209fa59ec26105052cee575802e9573097c55c4b39898e064a59bc16305c52cd6243861685af0b5c02e4b3384be058c5874a3582c628d2598c08b017d2c7e0af8b1e965f00d4596c65b0d0d2cae1e8833e946b09b451a4b2987a20cf2593c4ef0b052c96339865c96472b741ec4af987a20cda575c6510cb600d256dc3c5066d28de296833e846f08dc11a861687bf2b741ef4a2d881202922cdc6f50b351d263a482e28e9b0a7c07441c1834607023a5c06b06ca1cca3a4c26d0c55)) (q (ReplayFast.packedGroup 6 0x1d12538c63514e60f5466243218c6a174c50b848b0bb20afc2238b8f0ab234cc6918d3d0c6a0afc1908a7100ae0b7c2538cc494e329c41708d42864334bc1f085c70b92122c1d180411a720cd41904d43894e16b46814d3d857e33f2699c48b1a2a34142e48b7307120e54693c33f06e534162458d15057e0ae415a826505c2341268ac4a3070a119a676c3cd094d30261f08cec8edb122407b8c088a0f1ec4283876c99fb296415c800d19f9341e5ac833e99fb004420181ac94db29b45394c85888e30d62ad8c668e8b17e43a246658cca0dfa608c63918211ab63568abe98071dd413a8796971f29745c78c668fdf11b43f74b8f81a22e3a5f2c7a90bf2328a52dc2d91a651fce04f81328fd30f5c24684b28a2b13b428a47e788a633f422b43ed87ea0fb23f2c48b0b2601041d546218916164c005804119e5080668d848b0b260afc10080f70fca188415a85c90b8e0a3c2348c03008230d409b47e58b26341a212c425084610ac3f247e39a720aca212c7e30fce10923f1c7f3085a1f8a100c5931a2a0802212c4250fd108066428d1b0916164c15f8cf314b601042e1861d04020aca52dc48b0b2633cc52d80411a4e34f23f2c4290fc908065f282011a79296e15f85c50b92100c28b80f314b53216008800b09e2321269ac5cd0e2d34be1e683cf1a0534562448d351a2933f606f8cfc9a5317ec2fc87b29a2b122468a8593057e17142e48d2f1a5135062a587c49a7f34e415a4cfd891a33f269ec2bf1a72004c69dc0f314b134e6146828f002534ce15a85c31a6533f667e8d2c8fff17ec2fc87fe9a53145c6948a5a99e733cc1d44d37875234ae03c83ee9a5312240588bcb1a3618d42c985c11a5a34ac69483a89a6b0fe468a4d338c720b6453882b71a63099c3164c0381ee346c1c4861b1806004a697c5c90b8a0afc2c98d1b0a2e188452d82b302ba2f94545c05b094d29be1598a6f0b9502960528a8b02dd34b631c82d90c5d34ae2c984890162104c1fd8d1b0c720e445e583c3075634a608d8cf89a4f175414684f30b9534262448d089a4b20442c4878a9a471224058843d082934860c283068a83150429f8d1f87a60cda68ec05702c629c22abc5930aad346e2ea8593142d068e0d181b89a1310fc68c4d059a0a0172681c6351a052f0e15d8bc30c7234223c3c8090b161e1a557c5e50b162aba68cc0b10829045623a81149a2f0fdc2294d158162104a689c4f90b95296615c8a5905691ebe689875708e21eba689c46d08ea1d52688c5cd170d2e362e68b8c99af171c15945078366141a5f2ccd7041514162c38be50a0930562c587168e13141460a87088dcb122c37249ff93fe178251eca3d0a09335e2798cd68e8b16243a24d0f88de11cc3d74d0d80ea011a685c41d11b5342616c8cb881f703ec17084650b8218ba683c2bf08fa03dc23285c50b92296c28b4bb78ba22eda682c03d02fe04d2681c5d90c5532f623f82bf197930ee18e8c3a9a0316ec30b4cff879e0172341c1690e790bb634186b302d20af452782b301be0b2408b82ed006209bc11f40fd880203f42324cfd8b86294a65cccb90c5d33ee159815b020133e614e80d28a0f17e42728587147a141a388c5f909ca161c38849ff8e5e1bb44ff4cf787860fba67ac055072133ce1c883c307552e7e2438b9e99e30b2c66a4cef8c6a3312671c05700b2338a5cdc43117361782676c3e900b933ae2e9863b0c2d2b2656485e49703161c5c04ce982ea01725cdc48b0e5e1cdc36f86fd1735339e31b8c2a99cb18e43154ce3841e00441c847e788661f9a670c1590126040266fc07d07dd2f0e16c8bc28def155427686f6983b155460e46f78bb614f2375c6eb0ded337600581be99b716dc30b4cd9995a036a665c27d04852f0e31c8cca8e33174c5e147158e321c542ba4cd7833e145a66acab50bc9334e0db851699a317342e887ac999f054402e4ccd84b60a1208ac1690229332e318862f0bba32aa664c05300a2083c00680fe998b17643174763998a1d8a663c151032533162c3875e8f2317f42fc8790906b0a7441a4ca388562e1a618c7c10b0e1f1a5b3c4851861254e0318b6688a3051c22840a78046029a4a5c94b12a531ce034816e8a730f4c29c4663876a198a323c06d0c8d31b61eb8ca2803f007c6394c5f86aa317a4fdcc6d13f5295e3098a56987b052461e4c2588fa30925e2c1831789330e033803497eb097c5fa4b4980ce2d22561c25115852b861db8ae0958f00545634c0f8902303a65fc47f197d327e23d8c9e99330ebc64c4cc182ba322a63dc01d18f521562458854984716446114c1b8536306a5e3c473178d2ce60ab8b3895e701845794a538576294a5d4c58d1751319e31a8c6688bb057422e4a6f8af229ba539c63514e532fe07b8466997b03dc23285c9057132ee1ea826700b932e62e182b2996f10dc26a4cb58312309a64fc0f7193d32ce12e81d0814f10240534cb1801a001c0df4caf833a073a656cb3101b932ae1e782670af616b2654c6370c5d329e01580b6994b12042084ca3869e2e82650c2b90442296a0dec19f0379327e1fc8464993b05745df4c9b89f2004a64cc30f06f931f6296895692d325a40ed8c7c992f14bc0e84025804a0d642818328992b163c27d838b0af9324e3a781b30eb132460c082c30c720c12647c48b0271) (q (ReplayFast.packedGroup 6 0x1962cb8cd2803f019400f4c258b1e30923dbc6351989113623f87b6874b17ec22642fb80f20bea1d1c3a50c220e8a6a8c35b003600ba60ac5cf1829353e13e827b00b9332e31b8479199533162ec862b04da33126a6c5dd0b5618b26a5cb6d0c61352631682670c4e0adc04c8100994b10e46524ab5956a178a6a3c38508c535161308bee9a870b7416d805c9997126c26d44b582d211d425a403b8076332a69ecc1905050d1e4fd88af068e22f269dcbb916ae0e82699c3b91a63113c4234d298b82170c04e4d1d89e21442682c6790ca133f61618189139d33a61fc83fd020d330e07a80a9026d328e0aa812e843b07bc10e4c9f87f6104a64dc60b0271312623984b88f6f03d43db4c1984b609842bf4a8d80ae2a32609c021198530360ad810696f300345bc41f38ade07ca600c43908290d1e1a388b497cb0a7406c4bc581e21192447c88f10e631244b34b93869a0d9c44e488f9726223a5dbc26b03992e4e0f081d510fd279614e89e4970f229c4e481db13511e6e21184290f352d9e09c813702ea041a589c0451825223e4c98c49111d2abe2428cea942b023c04885ca8fff111c2f947fd82fe33a23d9c7b31326077c44747fb891613723fbc19b08a11f260bc805d00762d9a3dbc40108c91ece0ee81e710fd0b5e08d811f01b903ce16b84ef0b2207fc2c1857f058a01142458cd318420e2c1208261036a0a1403d801301e604d23cfc6250b950b5e2ea85910916291a16ac2d505ad1dce130862c8e8b10b43d042b5863e0ad421082010e8a121468c4745840218dc24281830de21cfe213842d0f350fb61ca8616856b1e1c18f83ed10220804210879f056a1724144873e856b0804210879f0bf21ecc1f183eb0ff218dc15f8c0d0fe20ad419087b701be1d141fb846f091a1dca3d9c2010f5b18dc210848516250ad615a8bd905711e7e10084850f921eca1f6c2010c6e0c7c2108c6707da2f143fd87ad0ac20b7c2d58a72863f0c7c10084850fee17243cf8b948fef1e7c18f87b384021fc43d982df0f591fce0f687f288d303dc23447f386f615d23e4c5c9081d1ece1008637090a0afc3f882b30f5a099c31685c1081d1eb631b848506421ea626a84df093e05e23cfc31f087208023c0c4e50ae11dce50a8454863f0c7c3c087ad0f921ecc2fd87a90ee611bc3cf47ad8f560c7c3f987ad08de1ed23f9c7810f93172448482008f5b161c3f9479f8b9e2aba3c0cc0d0f0e0c7c2e787ab1a521ed42378b86863f0c7c3cf82890b921e04100873f92121ffc2e787b70f5a1f241fb846f09ca1cfa3cfcb9304020afc2428ceb0b0a172448483ed0fee1ff42fd846f07ea1e7a5c9c7ab04020afc2428ceb0b0a0a242e489090f6a0fd423784e50bf2173c39f490989362e92400c909130d1e7e5db83230f3d1fee15f80ef1a390fb6242818307d91efe2ac85f287db18ec2208c18863f0fb418f87bf08de1fe23dfcc0d10010c7e606820118020afc2e985d919fa1efc15f82010c6e174c2ec87fb05be0c7c2e547f1857e0b8407782b4863f03bc6068201063e1fc2589c18309bd1d1616f82b304ce18c2378c3e71625115e1bd845687db0fb42ec87ca87db2e4c3e58775057e080431b85d31802303467e87bf0ff60b7c07780df0b9e1f1c3a283f70de2115c1bd83ec863f0c7c1f64b93981a1ed23fdca6f0c591fc61f68d2f07211efe0778637057e1704201831d07da189e16f8d3105650fb631b848506420e8c08d803d184e127c02e432187d60f8c02e42018c4e1fc410086270f7e08043c383ed064217e431387fb0b9a328a1f6c3ed07f22e0a313c6270b920fb45c1c0b114b3122420946278c4e1ef2371c4f71935190603886408c4f0c8421586270642173c37187730b1611b42fd8b868dc7189c190858708da17ec3714a0f88e61eaa313c3ed0f6a03dc15f82b50bae0fe464f862714b11fd62c38a0e8f1310ac5c1432186421f2a3c0c58b0b0e1e221f6c3ed0f021fc610088028f031fc41f682010fea11cc5f287810bf217345c94be58fe208041f687f5086211cc5f24b938f0e2e4a5f2c8090b9a17e42c48b868fe30fb4100832110191fbe55b83d88f7701cc1ed442f8d6a19621f6c3ed0fe20fcc21784270f7613942c385f90b9e17945c3872f1a1e1fbc392442f864220121f6c2010f0e10bc1f6843108e61f1c3f9c5f90dc7173c5c343ed885e0c8415f8be50ffe11cc2e787770f6e108c3e48745091e1b8c3788bdb07da2f1c0b280df09161fca5f2c321085e11cc2e787c907e617e4272873f0fdf0a24606442f86421fe410087870fde10bc2e78be48fdf03dc23f8c0d0b921fbc2344c0d81ee3412507c5e1141e303250ac5cf14293486690805c9a2b0f1c253432186421ef2600c2bf001a34ea5c7c041191d1fbe23f80f7057e0e243f78d388f0f1e1c2c485870f0529b627285728ff711b43fd4a599802296251ec5f914791fbe0578041026d10be23987ee864308041908a6d0f6a1f1c3e087a10eea11b42e787450dc634243d5842f06463232536c6350ba6285c24582bf01ee345468285c914da2dcc5d282b70736129416f813502fe0172536c28d055629b2283c26714e50c863e386350ba6285c2c282010642037c07b84471a46319c2a285f9171e17442398507142a2b02291c1c70a452e3e3d387a30ed6173c2368ac10de2) (ReplayFast.packedGroup 6 0x6b410741cd80d6210a0d3c84300a2015c0e5819d118a07844658285108623340f088cb05fa0bcc0d388c283530dac51d41a7839a23744218069119e04ec02c805100ae206c53f81cb1aee074446688c50352069c46485350a6614bc0f085cb11a6237c46583bf1bae194c6c88341069e235c5a982f905fe0a0c50683ee839b073442146bf84420a0a0e6cadf03ca067446240bb833a231445f81cd04d2107446d8163032a146440d8de70d7e344c46a80bb11ae01fc0f088ca9a2701540d281a709f2344c18ecbd506391afe46288bf083a236c0ca805d078e0f3446b88d5108602ee18a801915da191c35f80bb0c85379e0ce88c51bd2004443e8de711a507360d288c9033a2314008825311be073451a88db083a234c29d887c839b094c46f8247119637a40e6415f82be02fa6f8c3cd11b537be0a58dd68cd301ec3344ded875e0c3c1bf423d84da08f25ffc51904c6232412e88cb04d6237c1228af117fd37ae15080ec9bd3210c29781e511b9379e20e8de38c52236a0e6c07f11ae379c42181d7118e014c6f188d31bd207326f1c07b1186210c09f807f11ae017c1a7841d1b22236c32786530dfe375c1298de3119d37a60088055067d379e1d783b11bcb23546ba88d29bc718a446f4de1883a373a6efc8d706da377642181e711b9376e11082809bb3050412586fe9baf094433347bb87620ebc1d983b511a6235446d88df1aea35143dd88ca9bab2d7464c452b829a05242954dd3834a067415e85970481374617988cc9b9f02fc45f4dcd876a237a6e5c2fd1199372603983dc8b3b31bc463819d0b3a14640e7459d869e16726d5c3cd063914ae29588be98df076c4214bc588be29423ddc52d11ba14ec0ee88c68d8b0afc647459d87621b1412683b10b391b1636286d10f752e1e064884306a62362573c0c5118604f4295cbcb118114962958524958b02c45df4911922231bc457491186860d2445c48e191c22442429c2bd10a52ade23f8bc4949f122c1d0494b824a23e2491cae70e3924560308ac491f3009c05b48f59ad615bc478c6d30d8e0dfa41ac5d31069221e03683651b5521f61e9833e90e32adc1ed486d8ba60a7441c46b188ea1ac20ecc1d9130226a40eb88a683b321b40ef81d910e521b64b381e510fd21a622285f290a7293c0ad82b2909705f426c484990a621a442581dd109121a60ef81e711e1214e47c88f510a51ece3d98b8690b7252c434886c90b3216c42c885d03b6249a437c09901fd216649181dd10b1078e44381e3122a21bc44381e3122a21c20f1c88703c607940ec887c90df07744374dc7869e0d0c4584dc587e6109c20646a38bca1a8c5004dc3890a2c82491c1df03ce248a6e0c44718cd1c462e78710943b165c50e4dbf8b86171c29e468388ea1a0a5d0c54506aa2e8248ac1df03ce07944b248e591ca24526dec10d02dd366e2ee84f51b3536ee21d84148523004400782909b73164c2884c77890e31dc5e64d138bba344a6dbc24115fe090a690c2c51a4136d661483fb19e536ce0c080b1155912661c2849908c536c627981b5179936be23a87169b5b0e1c2be4a3188be28c26d5cb23005d1c3e3dc81b30edd1936326870e9a43353c6904da9831213626d3c65b18f536960368d50947b161c51e4da3831a137a6d0c9a9126e0a5c4e94d9f89ea16842bf4b5b8bae0b145ad431d863a116c1c84d9d96e632742314d9b8b4214f26ccc5950a2535161ea8d449aab16846814cbf871a32fa4ccc5dd0b4214fa4b6c1c71aa9221e4b6888710f525b64b681db03ae25e24b6c96d03c226620b8c4af02e1365e0358247009d310e6818b3314e529862478a60814b021409f80a4923f0c3c1bf8c4306511b7662883f30db90ade2c881ff056e0acc2e380991982160a470cd97123e2382048c08d012211926cbc11111c136562d683d50c5d3316133820e927f071c662493b8c72350c3174939890e1052475c5d108ee1c5a471c8e3021e042c47548e391c6044449d491591a62474086891491c323a408588e0923f043c49c4917923e237408689168a97152c6ca48078222043c49f47c383661f0a2a5c54b0a9e201a6cac80d0a92203a6c9c551101923d60ed88f49b2300640174d8f811203aa6c6c2c30269362e0d682089b13056c1578b609b0f04fc0b64cad81b605846564a8f84962a3a6c2c5290b95360e18a83b70665360600a802e9aff12046bf42a585160a926bfc43909bd35f635d86609af718ec26f4d7989da15542894d77834a098c0e54d7587960c5c19f4d5f8b1a357a6b9c3c10b3d35c61c68b729adf11e424d84649adb09ac0e84bb5891e2ed26b5c3af07b530763038c1c97b711d45ed4d69889e25026b3c5210a3a277a6b2c15100fa2a5a373c15101fd04ae09586e69ac7165c1404a7b94f6073a682c017010e042c03480eb1a0a00ba6b0c087027a03aa59dc35f167531ce256814318e519c60498cc085ef005c33842f185ee0bc430b4d5f89de15fa6aec4470e55356e27a8b90970b170c2e080f7174a0afc5c24d5980e60bba5cac4891729355e23e84649583038c5604bc39786118a6aac28b053105b6034816d154600ba534c48914d1354e21e8bba99a721fc290889c998b0a2c165829897170af45c54b918b222e423fdc0450ff51e062c3878088d311fc2344a6d8b0e29b265ac63f1969)))) (q (q (ReplayFast.packedGroup 6 0x230409e81471186233c5fa8269108637a44654005834e006402e805f000a233c58a88c70126230404b80950002003c40d8e1311ba059c4698a4306820db446888d71086006c0ed88cb17ea230c09e8dfb11e2193c46d86ff0c5237320b3c1a70032017402f8005119e2c54463809311820004041800f02ce237c2908c6f077e232c5fa807f1086230c46b813d119a013c3358647167e19f437a88d5053e03b4225859f0ace0e420b3c00f0126025404b8019034e017440d8b15118e384c46e85250d2e017c00288cf1182000431285cb0c52236c0a4866d0d9e34c446a85770fed012e18088cc8033015400288cf162a231c63788cb1ba20a12002c093118202540008083001a0b240a380190096065c33e8005075a0f4c1ea83cf0cda234c46d88d50d9e113c61e83150542059c1c0400580322c544638097012a206c00285251c2900160cb867d0032012c04988c1028e0b2458a88c7012e0254041800f001a1a5c365829311aa1c6c0028a391192112c6f54293801e0064365804b012623040008147162a231c04a80970d2e19ac34c81970cfa0b24041800d1032206c2bc80051192188c0cd82a11586172c22880ed052613842c483a48af3206c2b386230b9615e437946cb8032012c04988c10002051c58a88c7001e025404b86970cda1b3c0cb867d0592020c00688db12ae23542278c3d05422324002856707020c54365495791821c6c3fbcd5707211c6e2b3857b0de71fdc46446978d2e236c1de86cb90fa234a34bc81b10fa234c34b83b711a9065e00c804b012623040a38097012a000440d804f032e0ec41d788d311aa14dc6ba4197801e025404b8019012623040a38001162a231c025804f034e0eb402e819711b6235c5878abc8d2f16b424bc577054f188c2e5419790360ecc1de88d711a601fc29b89571bbe232a025c1a700be37dc02e83c911ad006604988c1028e0b2458a88c7012a0004041800d034e237c00c805f1bee017446b83c5078e0f0c46988db11aa1484227841711b2012c38d86cb1ae62b840b3c567000a2322025cdf711ae0f1c46d83c311aa113c025867d0de603ac24b8167018e230a00cc8df032e024c4608001028e2c54463827d0cda1b3c33586f5001e0a9c46d80190a42147446988dd1aea383c46a88d7089e32644684019800235cc2b38018854f09f40078b2b11a6233458a88c70a42024c4608001028e199c32986c1170e37d4421427d877e0eec6f241978bba065a00cc0931182051c1648b15118e025400680051192066c15080191586084442181d716f223120cbc8df012623040a382c9162a231c04b80950002020c007800d1036172c27a80051192066c150801903ea15bc46a8197009e19f4076844b147218ca0cbc00f034e0ed41df88d711a6302456d40198002020c34b8a9f0cfa2b2c07683bf0776112c4698a5111a900161078c4504150006122800d0396003c00388c704aa092412788cf1196232442180191a720abc15380011942075c4624001918e0954467825711be378c463824f1192095c46f857b11aa159c12a88cf00320abc460829f0492232c002884317ea230c0268083001e113c61e867b0cfe194c367838100020c544698d1f068237ea00cc8c70492232c0d38245000a0954467805d049e23240068a6704fa0b8a002c8c704ae237c1e788d507a6234c18a83d511b6093c4648249119609544678245010600342d2820b041e088414f82af118a23040cb8c3d0cf6001400c88429bff18ac2df857c91e30ecc6fb8dfe834b004419f8d7510fa0cec1d683d111aa237c46d8e11118e0694464856f1c2e0dbc46c884311a212ac18788f10e41385e0ce88c511ba07944214e1187a2236c1d68e111c2b2374709c1df10852b4e0a18ad29c230dbc46c884311a212ac18787210da6075c36388c506fe067c2b788c89c1f0db456d4e0d876a0efc46b8e0b9622234a6fecdf71bf938261da82590ccd381e32786ff119a3816467814b117e0504701c0c511850bfe12d82fe95530984554406b861a0efc1a2851906661b0c32b801b1bf6230c03588c715722af663788ca80d7006c18683bf068a146419986c30cae2af4465806b005d2af61a2801b1bf62af44614dfb80d200ba55cc8c7119a0c0446780c5052e22fa491c923029e050c46788c31ba22ae2491c3bf04a6380c49185211bf5248e12983bf1bee19b436186ff0c9e0d3c4914e039bee19b436186ff0c9e0d3c28c89229c0315bc2cf41f384a607ca6fcc5191bf237ee65988c69bf3069c29088df07aa0be6130805c834f210c0d382f911ae0d6c46841a785f2235c0d388c71bf60ecc46d816102c637e26fdc8431bf6230c17c88d71bee069c46388d11c020954467816311b635442578b229c03234417c88d71bee04ec6ffc6670ca635426fecd5111a137ee0d388c702a605546fccdf3117d37de03688429beb00bc00083329be70a5c46742f985f2210a505ca0b07dd0be60d388c705f2233c46683011bcf076c4654d13883a234a17cc2f911ba069c463813b00b2014402b82551a2622fc0b0815311b6230c0348df3119637d46fb86851bcd37de09d8bfd0dfe23541e083bd11be234c1b6831718f937d61728b529be7069c6f4c1db118d379e0b984a9095a0fbc1b888d89a27069c56fc297118d0bfe1108b5e85f3069c0ef88c6835b) (q (ReplayFast.packedGroup 6 0xccc361865703e108c62cb8a448097095c469884311a20d2446986cb04422344186828711be0efc016884306661b040258231050a233c461825b00d20e02118c8d30d96088446e81991086206c0eb8281118a2334118822d09a60fbc1b880c511b2106c45f42579542231a110c8d7033200040d38afb118e0884142822584be233c14b8dce844306640d38afb118e234c11082f911bd08861d88843069e37dc016825703ae231446682fd05e6230c46781410d2e23247038dd70d8237d20ccc8d300b606641428af5075a00b43658843044a231c6e588c300d214ac46b822111be0f541d288db0d822fe46e888ce8443210c12b81d7118a233411082f31192381449186470af114ae02d8001034e2c3c6f088da874b210c14383cf074a235a112caf50c2a18446bb8aab0481066602d8283075a016c4218001034e08442958613050a089411888c9118a06640eb88c7119a289417988c30272233c034814104a219ac55986991ba62b0c29e452b80b60a1419ac81b16962332016c6f3118e14640168b0911be14844698335177214ac46b83c5050209f426e452b805a333436588dd005a2c2446f86f3118e14844698519066a2ee446a88431192234424bc56f0776006c1ad891f09fe158219ac6f3118e1b2c46e802d1612237c12b836d11ae234419a81a715fe232428c8d7511ae0ed46fb884311aa0c3c24b433587a2069446d402d8de6231c28c86cb11ba210c0168b3d0506237c02d824504be096c29088c911a6234400d83350ac20ce45dc830b11aa14ac46b827d0b260ea2295c3bb108637dc24bc35b11e90cd636588dd10860d041b688d71bee0ed470381f19bf607c2016c6f3118e146436581a704f61c6c46b87f7092e234c01688c9049e069446d83d100b9069646888430a5623c2016c001034e088457f802d066a069400944978fee1b2c37988c704f61c6c6fc88db065a0dcc24b88cc8fef1b2c13d851911ba158c3fb88d31bf2374467747f78d96237428c8563034e01741e887f707a6237a3fbc5991a051c6e0d3828711be148470546f38a3232ca365c84303be07944638aab11891afe46588c50d2f096c35f4679849a199a0f9c283042207ca2bccdf111a914f607f88c088a30f44228833e8a6737dc134826b119e237c0a58e0888a3114446c83651bee0044185831711aa0ebc0e98bb7119223d446f445196520dbc46e8cb308a113862778516870323240a08dd6850f0e044218287119623746f48053192d0e0614383811195125e20e80c9117d0e061e481a71086076c463826b00b90a4e466807f16a62d2c2cb8282850f098403f83c9034e017213ec48307dd07c66e588c2838b050c5fe4167834e302205ec07f155100160d3800504c22c3a002c8cb0702231c4218005010729fc00cc1e111890016135826d1be6231a000c81b001e09f446980191182026404d8001075a0efc1de83b711be236c46a845f092e0e42000c08311b600046fb81cd09c2235c465805b0525000600288bf017a059c4638533119e000412f8abc8003059c46388cd0a66233c00c88c10002069c5658a9f038a31bc46582f3050e0b8c464829f03e208441404533800a22fc56f8167962a059c12e88cb039a001445f8269119e052c5ff4527879a28c2270c1a700be37dc02e83c711ad020e00288bf04fa344a00cc08311be00644638005117e09f4469841d0702236a041c019118e001445f808310860a5c29988ce810709f44698005117e069c041805f1bee017446b83c71a15020e00c88c7157a001445f8019118e233414b88cf04fa234c1df8145000219b4361866b0dea2b2c33c85210106003c0d382f305c60a7c2cf80ed0ace112c421828516a6015446b8391074b2bb446a40198032059e00681ce813b0f1c26084a6803300345498519119e027446e85290a5e09f446988df077e001445f81450002020c007800d02ce232c0e681cb1aee2b2c335805b119219e437a82a101da112c5ea839100310276002827d01be151404e826b162902766948dbf0a7a171404e427d9086001445f84e1118e0a5c467827d029a04fc46d88c307a22fd46f3427d800a22fc27088c7119a0a5c4678843074a09f428c8001001e001c0d3881b0a6631bc4658b1105e6235c1718df70bba34e40ef81d711ba2314293852d0b96237c04d866b0dea167c2b38281057a3282299c25f1bcd1386421827d001a14d455988dd08a3079c46543a590860eb413e8005117e00340d383a500a6114446e81e703be232c57d88c688a314d429688c711be0a5c0ed83b5119e232c02588d6874b069c0e588c703be076c46e88cb0a5a383446f4381852e18a44674293800a22fc0d3829284fb003c13e833e85272ccc03f88cf15f62b7a13ec3c511ae37dc00288bf075a0f4446d814d0002065e37f864f11a23544421416784ba2c5200cce0111a90016002801911be0984465826b028f31bc46340198032001404b80950002206c0a388cb04ba231c0b381971086077c46e827d1482234a13ec3bf159637dc03488d71572230a0cbc1670032000413e8acb119a210c0348e0282cf024c4608005028e232c12f88cf04b62324150825d118e066c00c805b0002020c0078a9f0cf207d407685670ade112c1c888d4828f31bc4638843001a025404b881b03ce23740e785331b090066002805b0126) (ReplayFast.packedGroup 6 0x18b46a2862e954704bc09c847f18192a8603f83ee953f18e416c8166952707fc6af4a87808a165c6794765858a1d92533c5330a8506be0fe84fd035d296e165829985320baa527c56311ad290e2fd85fd0f190ba616582e9127d28f61528c07127d28c62e78a3c944b057408148ef891a12d2473c5a116dd201e40388ef0216239a291c4e70a45285e0aa849c9423003c00580b693ef17f4165873c93db018c01b42a585960a923abc4730ead1ee60b48bda84ab1ee43ac81690f29094612a8251131d27ae06f8baa9333170c2de85c9035925b604a815e92af16845ea4923887a0cdc68f83d112ae00242e18ce5124618ca4abc91f0b923172491c05900b634e4171491f815602cc00948cf827a233a375c07d0dd5230e32388c2922304f468244978036125a47ac34d1b8d0ade15e82b6843b162410e403b858600ea15ac4ff05690c7e27f831e822f11d408b48f183b62fea423c3b7108d1b0e03f86c28e9318fc3a44231890608c213fc07f04fd126623c849891bf121c6dd48dd89ea266246dc0611b0123660858d608323120c0c8453d8c6e14f246bc58d168123560ac8a8691a70b7c6a447098b0e1c22378c4830de1234615d8a5a81f7129407d41918c7e0642127c45f049d1aae01586aa919f018c6de48cd88be28e2465c2670af62e22116c22d18e22442116c22d11960d7c1ab88b2919727ac1b288aa845b08b44f648c998b227723fbc4830b261fda463c26903a12316259845307ae0dec52746b182d21ac2461c2010b2e285a460c18506110c0e31c8302917f0dbc63e46fb8df6179245ac19f198921962ac863c908710ec5dd481b88722e5240cc48316411fde1f383a08f77165c5ad4749890a36a2392c183184d1c762cb8b968e37138c29146f58baa314a379c2cb054a042c66a46eb87920662116c22d13ed1b2e23e859307120ea2361c3c907dd1afe35f805d094a24ea35fc4a30b4a339234ec1b30f811a661218239057a331234bcb79194d19e61488b588cd7081c0d742a1931e0a844cd464d8bb2306a181c3030c5d0a6634e82988c8f163c50b45af8b9a2ac20f4c1b103d113862c684e08b3f17f4145872487b70ec41ed459d83e217146b84579827e05ba2b7c3f9071a367420941cd89de07c42c984e1184a067c0148229039914be2978d6c8a7b177424f85a90c550c0e31c830506063514316453b81fe04140ae846281770eec05d453396b20cda295c269166d149e31f8c2c89a71774317449d8e9218ba24bc35f18e62a8c6fd42f7810e0bda228c3b917c10eb60158029026d0e964b6864d0a450e060468100866b1bac2294333893a2ada17ec58f10c908c62db823085f310c45c642938042018c0868b5501d50a1e2c881ff057a090213ec5af1421098e1358cfe84af0f345f6424f82ba33b2124cbb70afd08b6488835b1169089616182bb01fd08862ca851683e716440ff858283e30e345a141cd808e014c03c8a630415069e03c8046834b165c589419b8766053c37f419984da2fca0cbc06f0cf1059e16183068297182464d414782b6328a064c071169d02ee1878bde80330e1c002c58f16dd00060008843000a231c1248255049e075c46588cf1192231446682f31bb50016000804d0176233c12581471195000600c80c900021eec5f140018192065c00c8081000223540a588d300a6059c51d4001800222fc1dd83b90009065e064814b11a6006402a8053034e01fc70688d711be0ebc0cb88d5118e0c5c7098a3711b9065e0a588d310860ecc1da88db11be14ec228414b800222fc1d883bf077a235c002c8df000a236a064c0c90296231c05dc0010032014c42181cb03a22a0446281e511ba14d405d88d28297000445f801900be210c0ed88cb00fe01ec46b88c3027e065a064c001117e233c56f80c91196233c0a3c8430032000445f807f11ae052c02f8d771192375c3298dfc8193210c0f081db019223140ce88c681930064029884303b6072c4634083898a149a025c3411475000600081a7017d00b62608a28803300b40a3802d1086012c13588df0032235c04188d303c2167446240838106006446b804b04c6232413588df1086032429a88d11772125c46a40c99bba00b2041c843005a012c122801911ae079c46e80c90106234a064c8430a6a069422888da81072344421802d119a012c0f088c50032235c196830d06e632bc42185190e3a03243608533117d01ae2638526803300b46ee80191606234a00cc84300d600b4657801880d7012c13588df04d2233c122802d11a20c3428c83bf039a210c46688d1069201ac19988d90d820324333814b117d012e0168083108500b646586cb11ba012c01688c70a6a32ca016c8cb005a00040d3822500b900b60cc88c90336093c466802d11ae37dc465804b00b60eb41e883cb07a6236c46a88df03e22b9c0a688be83e319ac34c81f28333210c0eb86be805b232c0d386cb11ba012c1e28afb118e00b41b683ef04fa358c140884303ae231411688cd19d60a72016c6cb11ba012c1e2836d050e237c0d38aff1192094c13e802d066a0e5446a88d1077615bc187837f0d9a1bd42cf404b805a1b2c40d88d30332088414388df009607c413e825705260efc421825b11920cd41ca88d511a215bc1a4837f16020cca12bc30d11a107c6468830d1086234400d8341077e))) (q (ReplayFast.packedGroup 6 0x154c2f187310bf217343af87451aa630c43d787228ebf10840588a5e882b1f043af84810872154c2fc8587082a2eec05887d18b5e1e363ad84710f691d7e2a985f910061e1c3c6875f0f1a200c10087d08f1b200c2a98ca30aa608043c648038aa62ef43e0475f9006342c3af4bbd8bf2161c5de87f38fea06c42c385e30e5e139438987f2994717e42c387f5194616ba3c6c5f90b0e1e342d74ab585960a940858ab48f1b02c42f1872f0b9a13945c1885707e2167c3c7846d0f19347e6d884f89a3b35d41b94ce794a20dca66cc49b19cd2ebe2fc8bae954b2a9454a8cd888e70b140228472977b1d6c68587bc816b2e8c5de8240815b02d40568b9c9a2717046544d0b88ea2e323b4c1b30ed11dee2c4877a981f01c40524b6f87ce303c3058b751b562dba5d7c5891b5d2cee4218b3a8bff01842ff484b8c6e212a323c48b0c8d2b9e0398ae6863b0f3418e4a61885629820b8c07102e120262e1880891831214460447f88fe2eba5ffc2bd17fd1e062ad87809a0b13c46dc4999855626625cdc3fb18b9231623688c488e711cc5cd42ed88ea0bb217cc47305f121a631d88689677121c6da48d380ae234a2ffc021167509f62ff827c8adf11f42b74cfd80de3762064c143019105c60a181708fe709043f987fa94cf17045334ced859230ca675c15b08cd20262e488091add0b8617082df00b9285e50b8ca8985f06242428cfd011a3632529c49b0a7a18dc67385ab185d154e6a085530bbe155c5e4445d94a611742e54cd78bba2f8a279c59309e533566a58306999b165c2438a4696670f1c1e48b32998b10ac3de4cbf940632f621e840e81f30af400780070fc634fc0fb80f900b9317e23e80fa9743109c3d345538aa61e82404c49b17411a8e3e387750f2e1a8c3c947d190121e0c3e886a30fb92e861568ca8851f0aec31f85dd05b223445d28d2d0c5a057414748b39742317c455835911652e4e5c988a106aa2772636c5d50b26206259acc6d01e2126c24e4a8b991a1ed2351c1ef0d450c1606680cf060921f602b8a8a8ef317f42fc87788f4b21f4595862a827300a401581388eaf0f9424f8aa88a231d5c3a984750f4909260e9824889e7151468e8b350a2213cc48f4cb780aa01640c947cf8bfa1f3a23dc3f908f63672651cc9308ea1c3a55ec26f047513e6243840f09ef121c1fd891f0829104627c85c509ee247c208423b84762af411f4ca1878a14ca3abc4770ead326e0b1805c8df711b437d4adf831a06621f2c4430c6e212c1f28ade97c711e45f14aa98c6e2aa264bc3d51a4132062d585a900b91f3e2fc87ce8a030fd42804c7d8906137a63cc045091604d25d9c63f0312059a534c5d714d129b623a85ae9097128442546fb88561bea380cd950c591b6e38086db14d92b7e6d1805c95532b7c31546e38bba1b8c2e548fb8b42325419b8d9a9133226448a88fa944f014c513448989122ecc20883fd16cd0bd631c82f5155131ce09f801b02d931c62508c6f8b5a18c2636cc0d020e12846544c69820e36323e4c49f09420b6c3e4476d871a1db2631c635143931662ec8adf1a0529862368a6098a70b140228b6684830b141204147829612740a3862e988b0a442994a678b8a172453349cf985e05e402e8079139d29be058843914bd0a3e22e8101051e29ba3d4c7490f5212845874ba589362e923d4c4850f511bee24786fa987b126c5d347a98c6e1ea2323c71d0c8e0ad25cccb9917a12d865b084669837165c5234c078bba14f449d48c1888a060c6bd420f841e3314132862c8a03167c2808c8c8483165c022824086070c0c16e89f91a9e23025ffc1ff19ae07ca157cbff055e35c25ffc58f071a18a42c04bf9974e32fc2e28bf588fa0e340f88d8908cd15de23c849b0b8a16fc231857717a12ebe15f8bae97e710e45e04bed8bf21f1a5f1c49b15be2f425f0c5a11ab52f4624d8bd097bf11f43a04bc385be169c3164ba59a5a170423c8bc28c97168461545b3893618dc26c45738c9612e20fdccbd174a07ec57a42a38bba134c31582c90b320a8c2d9857297b723e450186a0977b01ec6664bb980fe2bea186c30d064d2a7631f82c315392ede16086390de92c862eb8481164124c631f818f0de1216e0eb89309093216c0888848975710ac37d4ba3858a01142cb8242955f0b142ca8aae972b109c5d18b5588ee2d5244ac89118d222525c3c3f318c52dbe2408cb696b713d42d08c6096ab109c6284b4f83c222125a0c20705712cfe1fc8a06967b172c1588d8a93f3350c18148f591ea22ec64089f884cf15f42c182671b152666132899891eb31b447a88b6966b164c2438c788c13156c21d85f30c0e18245de4a5f891210523c0c5bf0b8210ec52f451389e6067428947058e0a1e023f6cc8f0916184c1d547eb8fda153c2a987ea8fdb364c3f64b3399ca0b8a58ac2bd05651e2e13a878a9627120420a4b039406104a576caed094d2b4e0388ad29603172c57ac40107fe004a3ebc7e105961f5a576c6370c592b9e1da83dc95432d4c02d8aa095c3137c0ab84d495bf18dc65484d90dd61352565cca70a2d2b0e0f983cf17212af601481be900b063404047f9940a201421187f890df164427e81fd0afd0ab60ad82ad10dd2ae6028805907dd1fa653187e9174d2ace2eb8b3495630b6415d82b29557279c6b389a89553) (q (ReplayFast.packedGroup 6 0xb562cb8483148a16f42dc82d50aee290c2b7847188e216ba2b7c5cf0f561e4c3da85e30e5e2adc28045278a4e2cd424385d70f8e163c31c8c2d1606178c397856f0f5e2a92293cb350f8e1dd42eb84870b1e149c2c5857714861f4259ac775166a14442c581b304f92cd63e38577156e2a8c581c58b0ee92ade498873e954711c42f087ab0e5e2ec45514aa58b9e290c38b42af871a07cc5ff85c5055d0b560ff8b8b15862f3c16a4aa392621e8248dc7b50f5610ce19184328cd70a34335483197861d5a38dc5490e3519ae27e866a89f7181c48d431d8b8a0c721b1c4fb06c51e061fd86a08c131e04304430385820c0a3c7c48b18a51dc60138bda855f0abc5fc4293827a0a4a3b5c2c30c722a543168ae315ee16dc6e18c10856f07fc15b8cb88ecf07bc3c744e38ece1dc43b5828b09c620c254cc7cf0b5d20c62e68427170d0ae624c82b89047204c41881e1104509f613e85ae952b06040b34291852230ea545c2c312512a1e02e818d01a929a631b862b16d6309a531c7911719297e2b587c694b325a449e8876815b17140568a58948f28545654485831212146178c68941718e4534484195161eaa41fc7ab18161ed240ac7c70f561ef42fc82f8885b10ac216418b902a1e820bdc17b0316169a40ac815107e0d3c420479d81c61ed2153c38d05fa07c40fe801315ea2dcc5d38099054d090e30a8242885b10b43ce4a0181ba03640a980be8f4717ec3d1490b8432242a219c433191927f623c8464834b2d4c23081a492af13d44ab434786ee0d1a1a8c5a11abd0d1e3d0834716ae0d443d049fb87920f1c318493d92d2220c0ea88928f171e2c3f046db8db624f22d3c5a70b4a01724fac7170d3e24fa4f9c63905b6353222cc5dd0b22168422c88e693e318e42ee85910b42239c325862d079a0b74253445988b2291a203c437080d22061c6847d1ae2119c2e2861f05f916ce42b85b28a2716340e788810a2522be28288af17c526be31c8bbf193a26ba4f5c479093618dc66580d109a9279e1c68a5688b3116467249e18c72015c02c82dd18e126be02b805905ba31ba408c48b150d2036408858710192476004804690171edc2d6435d86ba1e823abc4430ead1e163c2880a8fab0f3c315457d8b0615f42d38be88bfb17f42fc87d48387284c0e1862c923716fc30c857c8f9b0b2c3e64913894a2ada471c3d714c5069e0d383a0917734741d048af8b822d946b741ed854a07b45004577893615dc61e8bf51a2516762c7881883db07b406f859c8667009c3fb42b986660172159c2b302b60ae23e9cc8309820e5423147858fa607bc3c248ad996e337a42cccf707511fde1f383698b1e28ba1b1c38b16850d762ae875e86a322ec457836906ba0d8c4564347868e27ec1a887f69093212442c400191ca21141a488e30002246c08689129237246c1a4891c917722bc4d7835f06ae22ea4d7c8b106ca27ca4b5c14b15460c1a45cc3c507dd22be45788b906b20d6c45e48b991720d844fe48ed93ea0d1c47688bc91eb350c66a48819aee14bc6af475391ea21fa28fc7530f41147644183451101146e28d851d0a3e278228dc99f0a3626aa47ac99f069e268a2bfc1310afd22be4fa89f106ce22ba474c8e9189a21e40ed897691d3265c5a7896a9193018403488e8842f259c4798217131d2216464888491db0d6c56d89fc91d714c429948c9935e0d244d847058e0a24f2459c06902e5200e45988f48fef27ec63547f388420d7c1a989cb03c226123afcb930ebd1d4e464875311da22823d8c59315651d7e45389e3069e277a3accb2917d6340a3aaca0b05051d4e62a8c5a8de709842d646a393c226ac28f89e68b6731dc2438593193e33cc0148b031b62011c02a807907222992203c63716de1a8449c8a0d080d11c6238875508de1d4a238c47708e21e8a2c4c3e710a902ae63b8bcd015602cc5ce45018dbe1402282c4790b6501ce03987c688e731dc6d881b71605105600a8b2c880f0f9c24186370de2135454a849b19ce0e8a18fc637166901ce2ef831f00e610846628505084e1eaa039c5530bc61cbc2fc8415080e01cc3ad87ab014223aa039c797063e01cc20384150aa6178c39787ab0dbe1a943ad84771b8a1bcc2398792892b110c2ab87f707ce3472239c2bd18d9101e039831f08e6101c3514473863e01cc2ef81830b26120c2ea82c5008a04d45e5829d10aa320c06d4407857e31b2039c4150f2e17e42a984070a2201cc2d780a18b121dd2039c2110bc61cdc37e872f0dbe1a043ad87bd0f5605a425a8bc716aa33c46198ac918921bec1d98495004602841678073009e2a6433e80ed022d101e20a831f0aa6101c2c987bd0f560fcc2394415863e177c20a84390a0b120453785930d4224e468f8bbb053a0fec5528cf2882b1e5c2a985e30e6e1bf43978681090e10543ad87bd096a123c3da83f910ae027c08a4415890e02c45cd8857150e101e10086a2822b12d44f58114863f154c20a831f174217e42c385050f56101c2d7431f882a154c2f1872f0bf20c7c3af87590f4e30c4475475f8bc61cbc2fc85870f5623ac3ad431f8f82154c3f9831f0d451c8e5e58cf8882b154c2f187310bf2173420a875f1006297c6188759085a1c8c23887a11aa61ec252fc553082a1d7c40184210bf2161c5dd87d0900712042108d188ebf) (ReplayFast.packedGroup 6 0x28ec1d443fd988e103a0d3c487034e24621f4c05507d2349a17ec481197d0ad62de8a1c84cf121c1b1838b04520ea20fec49900b903d621e80b1091100e607a8421007208c40f685df03fa02c440d83fd053a28020fec03903fa0f9c39f80f483fb07b401c87ad01eb08c4039858f03da07f4162803901ea20d46e140f583da07f402282c5007208c4039858f0bbe13fc23b826701ea153c41c8c8283fb08c40fe80390bbe13fc15a83e70aca153c4f242b583da00e40fe81830c6e31f20fec03904620a042ef84ff088615942a7829d037627244c081e1114d04c60fe824081eb163c24583aa8073153c0f6848b046204242ef84ff053a03d410882c5008a04c420280b11a4604dc5e58565126e240c4958be7010a2c9401c4131940a07b407a80450bbe08c414e807309fe099c612813084cf0114108856508d20d044808915114504c611885df0bc21cbc36f81ed01ea0114108829d1206229c48d891481eb07b407a8a051a4610b207ac4ff037608c42ef829d00e607b42e785e10e5e2c0c0988d230aca20ec4c0870f0e2e11b407a87b4826308c4039858f02620e3447382310bbe2c0c27f81bb053a157c41d89810e1e283c2d7413196060ad421987a1026208c4039858f056a08c403984f50bbe0a7468885dd0b42367c41b8d77082904c627f82310bbe0a742af883b1606344207ac5d70b1e0fe43b6838d173e35c45d380f502620bf431182668867178439786df056a12142c5877f08661df2242c5e10e5e2ec43d18b8c88ef03440678aac85db163c24582bf08ee3404176447781ee2202238c3e90dc910562a1836f0a7d08c62a7823087cb170424c43038946351a118c1ed046236cc0f6818106050e9e12b87d4860707b411885d70c72191c1618303060e2b8c159430383da08c431c85d70c8e0b74159c48b058602c40998ce918b908c60f6848b058608c431c82b30b2e306c66d85bd07060c0c0c0848b0b2e0b0c31c8cdb183616f41c18a19143e01145568d8d011a0f941d3830687cb303417e8629174d0e0e31c82c305b21fc43138d2d192e18b2181c2c3091618e42cb8cdb07060bd418143839842083c5d143038586122c31c859719b6306c02285df09fe2ab46c6808d140a1054606838310720c0c272855e87070bcc23b42b383da06040f6823108e20b6c16e82d909fe06ec25c85df058618e424584850c2e13dc66d8a1905ca04245028bcb07ca323c01e8d43054a2ccc06a84ff08920d0402a83a105660e0c4668cff1856157a27bc2c30c72122c0998a0507c9139625185a9185512e623881ed090a12e4271c07f0dc912e616d8282890b163c2c28231102911c631c823103da0b0c1838471007a121414189f3140a12e40d987f50f8d12e60f682010ef2138a242c6390b1e286469e447183da0b0c31c8231015e0c1c2458c8f1b1a02a42388201074e161440a43a799b618bc316815d04c22c3c083845f074d11c631c858f0e8204c466d85bd183218bc3168ae30d2a0e9c1c6857b1562041a218c2e10d551056556804504220b9408484150aca0d04234843108e2165c2458b4b08ef30845d1819f16e111c64518ac7120111a61b888548863204c563881c882b10544ad89d3120605045968015114d1056067896313d2243445e814108290f9618480cf10450c1664a8bd5040e004a057c0af171d0bb61c6846885ab122c1c680f108cd0ad668787aa846307b415a80450b2e08c413d82d5098228ba15ac1ed0bbe13fc17682b50312126c24f84a1090a00f46a1805d176627cc130855f12621dac3d0833d073e200a176c63f09160b0c2c78741143616dc61e82d5093e128417683eb0dc90bb66a185a70ed506260c4863f058632d40c88c0707c623d216accb503220f8c49d427b85aa09ec3d442e18022337216ac1890e922ecc2828a9f0f910ace410883d102e31cc40f420f833e083a152c58f0b4e36b2147c75b08ee1eaa143c487087a13dc65e41ed83da177c27f8bc883db0a3c2f187390e5e1b7c03985cf03da1d6c14382a50f1a30143da42a58d66163c27f858b0f2e1dd415e81ff054a0b543de42a58b161dd415e858f090618dc590859d056e246c2dc82df0f422b0c1f242878e6e1bf42bb87970f7a11d40b4842b11c612e20f6c28f00e61d6c2f1872f0d4a1e5c3c981ed0f3a0a92021c58f057a07fc1438043007e0d8c69c87e305660b842d383870b010b560b482ed05de0a3455e428f8aa610c42eb848718360a3c21882d50b0e17e423883050f5e16ba182c2d9057618e442b8305177511c616a8587051e10c423884870b0e17e42d785e30f5e1cbc1fc871318ba2e041bd8d9c88e317e42388a6d0ece1dba238c75103de1d3a147c431090e175c60d84310bae0b542b38471051e2e9446889e1167e0e04652447185aa10c42b385870bf216bc3c683f90936215c6b78191180e26ba218c2d50bf2161c272843105aa161c2fc8ba508e110c616a84310b0e17e4272c5110b5d10c631f848305aa13942c38567156e1784551872f09361c4c0c88c0713c22d841bd83850ae2350c60b42d58a4e0b542eb8ccc85ab149c16087c70c720b5416c82b685ab18e416a8511058210c42808a430b5d140631c82c10b2e0e345ef8c250b6e16e401f858303f21afa218c5cf0f561ef43c984310bc61cbc39b85010dfa1ed45ef85bb0fd1))))) (q (q (q (ReplayFast.packedGroup 6 0x17c02a80530806253433483c10e76066c4a0899b012621fc00a89930716017c46d86510cb6075a201c09d1346269c1d980c907830e2c04e89a300be2b421ddc38713410e2e4ce809d134607761ad887e813b017c03c88f310fe00540ee802f183e02744d5807f132621fc03c88f303ba23c400a805f005e0d043aa41dd813a26ac0ee887f183e0d044ce875506c226a20eec6510cb602744d5887f00f223cc03f8993054e07721c3c109021a25040468c8a854f245400f8211042a259c465898e83bb01fc4d081dd133e1e841b687b283bb07744d2864f013a26ac03e894d00fe264c1db8cfd082e0a9a0eec07d129a02744d582ed00f223cc1c3892503ba0dac3d043879b4e1942176c14302820a9e4d381e78c52266a0eec99f0caa1a2c04e89ab00fa253403c88f300fe264c02f81dd076e15c44d084c10c52093c4cd894105ce2d420eec64f19fa266c31489a7036f10740618932813b21fc03c88f3002a017c04e8c1f005e02744cf83bf03ce269c03f8993049a01f44a6805f0c9e06dc37f813d128102760ee89a503ce269c03f8993049a0154028836b16520cdc04e8a3b0a320c2c22589a107760df457886cc83cf01f44a6814300f223cc43f83c100fe264c126899d1882194c0f389a90442307c4478e0f160a084453e422191b621fa0eec99d00fe264c126887f00f223cc00a807d129a017c1af8dfb0c9e07744d383c102861bfa0eec05f00f223cc03e894d133a21fc00a835f1bf6194432d81b7168a25020dbc6510cb6193c03f8993049a21fc03c88f3002a01f44a6805f036e33f437f899b027e24cc04981d7806e00d410a810917ee263a0dbc05100a60eec4d0845f064229320d6c941034b2f2c499417f8c6a17646818b370c5905d62e98635118504c653e8b790805041e2ea848481e70bb410040ef974622d461040cb8bb617ca054c92110ba075c493409b97b232ec57640658baa287404d8aad058a31e404680f30f3a0114084821109fe01940548241184206dc0ee8b9d10aa2aec2e8830b1a0a1b2c5dc80bd0ff62f5c2a1807301962a841a0855b053a203c30e8cd31192315c56388fc81971e740548c2104821744162809b18f22aec0db8aad011a21545dc8065173a07743fd80450d9602f45eb85431a0a162455785628153019404d8aad058a31e404680f3008a175405481dd0d961fec61d82b119c62f4a054c09b155a0b1463c808d01e602a43108b9d044102a65d1825b058a026c63c8aad011a0194079879d0baa03dc0d281ac80cb16fc11080a901362ab41628c79011a03cc02281dd0d961fec0328ce3020d019604d8aad058a31e404681dd1a0a179c05485bf00ca170c2e085d503ee03bc3ca86e30ac502a62e1809b155a0b1463c808d0f3a01141208c2103ba2aec42a86cb16a616f4083409b8196026c05480f3871613bc03281dd0262004a04dc0cb01e6153c162848b008a04dc0a880cb09de01942ea874101e60a9c5b38bd30136172c30c84fb18460e1c3fe40cb90aa1e7406580b5008a122c16281dd19862042065c17f02ea060c3ce804509160b1408485950422175468286cb0ff6294454b83c3090a21643cf83410aae032c0fb8c2115f62c2414e8073101e18746698ac711fe1484479461d91522b1c48240cb801e2d9c06582910c3a01cc3eb88988f3f156c66f88548f3b122c5db479598122152307c63b090613522c3c58711d107f62bb849b0b2e120c31b85bb0c1e16dc2328bd10c5e056c13681fd064200fc6648ccb00f608fa217c30f08a210bc01a478f878e326a234c5cf08d11dde3e187768def0b0c2ea8639090915be24184d88a83176c2b7443794fa0cce27685550bb6150453f805b04d60cdc37b42b781e60ada18ec7cd0fb509d613a87dc845710dc24085d70c6e1a841f38c7d080e24e43a087f70b921354570833316ea049c1638075046e08ac501831d04c606ba0eec1b7036a004a0edc78f03b622dc0ee888283b7079c0ed89b28f1f274444981df13291dfe03883dc8efb0edc333477b8a1a32c23a4c6a90e911da63b487948ef315546cc452b8a5e14aa3b7c23100e5126644f88a5089e219a239c42b13fd062624d818886c70bb41c687fb0931099e0da8593090e099c48f8472855f0af42ea82af09de2a4c0ff806506c61f8c69c8bad10a6281c3cf476d988a0cda3b5c5d50b511d9e0298b4c8eab14b45f5475180b2014402b8b5306e21d523a7c3af0e411d261a183da8e8f1ad464c46e7803600bc6d28069129d0fb61c983ec8b0f161c373874703aa24f420d88608e8f21dc20d885e8dcf25a40f081db12591b960aa815719dd1b0e5ac87a48b0f161c20d892f10b6218a35fccef14e612842d34695898a1b9c4fe44db8a66328426d4647911a26f41a489ba8a5729cc2958d028c4f1fcc2c383451121174602d8aee8b7b097c58a45a98b2628222cec25f14e5161e49e89748b07231c6b68a728b031b0c6214571933e0ef44d3456f8aaa17d213ac2750f05136e1e884da8a9f003c02286cb0f1d14fe4058d028a4f185411a84dc8a2317140328a0289ef174c63144b994221d1a24cc59309de13841c6857c89131dec3ef448589162c7223bc5d10f5511a62e887a688670a043f5856512f110b650787bc85270224149441584ea1dd20d9c1b30ee90e2e1c587fa815f0b0c0c080ae881f) (ReplayFast.packedGroup 6 0x36c5198419134d017e4d28781177601541f0899f00be01d620d893280bf105c52489a680ab2b6c4cf841b082e24cc4d381611a290146202803310fe2674034805100aa22e460f405580d2014400d802f0ca21adc1868327133e0c2c56d405180360d041b5802f133e194435b830c809f0d9c3d0403f818e24ca01bc3b5076626ac6a289a6806700cc4798077132604044d38037129a02744d1838b0126263c01f8229111d00fe01988f300ee264c08089a7006e25340a1809d134612bc1d9803f00be014c0d582090556266c1738a8e806704044d38037129a050c04e89a3095e0ecc1c5805f07b21b5c345816f009e249401b894d00660144084810d06d1013e04e89a30202269c01b894d095e0ecc1c5805f003a04443f78034806f04044d3803f00aa01440298b7b00f623cc4c9804f124a01d433d803704220854110898f128205240d58209021e021c3a6403780ea1974028805300aa2dec479887f002a017c01b407580a2014c02a8b7b11e6066c43f404f80a2014c02a8b7b11e621fc00a803f0b8617241c5809d134620a4047804f00ea0684355830b037e06e427f8211133a2d8c6be832880eb01ec447404f80f600ac4474033820200fc2e4844b1aae00cc084809d134604044d383b3007e014404c82ad01fe266c158814f131e013c479807700ea21fc4c9894d1b2e12bc173868b1165013e01f803302120ab44cd809900a203fc158898f0202269c0a7809d13460ecc02f887f0336375a019c09d134604044d383b300be05c44798173129a01ec43f8993038212ac4d281ad018e24cc0198d8f03ce2502019c0150cfa197c02782710065079e03d899310fe0e2c1108ac6835b04044d38149029a06b20e0c05f013a268c1c58101134e0ecc0b888f3133a1fbc60941738202269c0a1809d134612bc02f816f0202269c04e89a3095e0ecc1c5805f168e1a320b8c09d134604044d383b3007e01dc03a8993129a05cc4b6899b05ce05c467e868482e702744d18101134e01d44a684af10fe0e2c02f89330af21a2432986e71339040601f838b013a268c02f81c1129a12144ce887f0dce006c32786510caa19dc32d868b020225040b98c1302da05bc47984a900ee29344c9844b05ce03ac4cd8089080505ce4ce838b013a070443f86e70cae1aa432a868b007e253424289a300be0e1c47980771326091c52684a915ce05cc4d582e703cd091e1c388f30382253408089410216249401f808f133a091c1c5809d10fe1b9c32786b509f6268c2258c9913420c5c47c8923177504064ce838b013a070443f86e70c9e1ad427d803f1346014404c810119820eea1c3c99d071602740e0887f0dce193c35a84fb129a00fc4d18051021a0e1c4a089a1013204042258c9889f704244ce809d134621fc5a4803d11e512160a0813f1336100e4b68932870f04441c343dd922225021e0c095017d07064ce805500a62fbc4c9805116f623cc43f803f0b8617241c5809d1346017c41483c112822d2448a810f042208644928967011e00ac35581c1061613fc62b43c180a2014c02a8b7b11e62fbc4c9887f0716088448a43bb88960eea110c03f0b8e170c2e480531052084410a8220877732644d04221967a263a01fc99d0442269443f83bb11e601d44a6809d134612c403b8993007e0e2c12386e70cae1aa4573874f1356268418b8a3b165614b41bc43bb933a015401f8053077625345f7899310fe08844d2838b013a268c46d89150c9e195c1088219042a1ad43548967131e1d2c5c489ab0ace15ec6f689a0877721fc00a8221134a00fc1c5809d134612c46fd86510cae196c354838b013a268c02f805118f600d41ec8925075e0eea1c3c38712490da61c0894084430da44798221133e21fc04e89a307620e2c02f8bdd11b50da6110803f133a091e43f899f0716017c00d802f0c9e195c32986a9013a268c03a894d00ee264c1d8838b00be35ac1ee89a10952093c4a0813d19fa065c4cd86291355088601f80551052088412388f300ee1eca123c82900aa00fc1c5809d1346017c43f83690e6626ac12386231a0d091e04e8031007e20a429b824707450da60cd86d4848f116c6d58369149908861b788eb165100fe04e89a300aa20a44d3803f095e12ac4a689a500f621fc4c98221133e23c41b78755067a299c5204221934e08844d0805100a6015404e89a3095e25345bd88f310fe01ec4c983b3048e084410c821512ce263c4658b891356159c12686630b361b62123c05100a6015404e89a3095e25345bd88f310fe0ecc1c5805f10e22bca110c09d134612bc4a6807b13260144029805516f623cc43f83b3062a088457986590d6a123c1be4221813a268c1c5805f00a6084410c821512ce263c5c4856706fe1ad453b419b8716194c46d4093848e2b4a01fc9a70126066c4d0822111e601dc4c9824d048e26ac4c7803f1196223a110c9a710fe02744d183b30716017c591838b11b5066e04e89a307660e2c0cd86d50da6194c35c86c70782264c03b822111e50f06126824710fe2fec1c5809d134615144ce801b061e37b419481e10db5066e1c5809d1346017c1ec4093813a268c4d383b3012623cc03b80751326066c4a6809d1346075e06486d083370e2c04e8dc91345024e04e89a3134e0ecc1c5805f012624cc0a68a22812702744d189a70766)) (q (ReplayFast.packedGroup 6 0x253200ac99d011a00cc009887f011223cc00a8061009a12a4414808f1346134426083c5129a269c0a1803513420ee418780bb12820324459810d0d921b3c3298661018619b2086c2e51342007c1be844b0702056c4cd82e7151a264a064c061002a050c01988290d121a1c34286530cb62ff4061cad713da091413889a900ba1d444c940bb821a10ba01ac04d006a28ea047c0350201023604488f310fe084404683411229023604689a114760132046c08d134621fc1d7808e811b0844009801f10fe02244798015009a12a441484d109961304267836b129a269c2cb814312a62e5c086894114762b6c04683190a7502260198013003e21fc4148a830b2e02244b380bb1346320c11981e1132502ee1eb80130066007c2418a83009a2c5c058c443147502260098033003e2a0c2cb887f105208d40448c83134e268c1d9808e809b21fc4cf804d13460ec4047c0271339022625d84c3046d013600984c1134e06dc4cf40358886004a013c0130952022200fc99d004e268c00f88f3024a253408f8941027a004c254810900e205bc015c04d0d11009e4ce801f11e604944a6811f128204f40968013021212a4414887f003601a40b786890ca600bc1af8c751349007e4ce801f00c221fa00fc013003e2694013893300420424254887f1692268c268894d165e15e2013c02b003f007c499802710fe250400984a906be236c32a868b119e03044a64027834a007e0098021021212a401a865f0d1615e40c1894c8027023c1a08013133a009c00f8109072e23cc010887f00a3236c0308aea803f009c009839710fe023c4798013004e0f0c00f808f0682014448a82110d2d007e1a088f311b6194432d803312ce245400f8211042e264c5718afe804f02c4013802b81862692013c99d10fe006c0478341004e00ac47980bb1bf6024c092894c817702c44ce89a1061e193c35a80bb02c205644d38451128102ee327802b11e6014405880bb004e00cc0098421011e0ddc1e2805d048a00ac479839f073a21fc4d0899d10520424092812d023e253430b894100d2125c09e8b7d134e187c4d540bb811623e2015c027135202c4210808f06ee21fc4ce89a1061e004c1a085ff11b60184327891518ae1ad410884ff0a06259c01580c1037a25344c7810d042a02ec4a08993135605641308b10804f02c443f899d13420c3c009808f06820db44cf83b7004e23cc46d864f082e1ad44d3837d078e05845ae40279342023c009836d133e0edc4ce8033016221fc00d8341004e0424092811f129a25040348dfb092e04f432789a70dfe0f1c0b0824500b9009e013805115ca02c6009808f126602c41b8836d134a106c4cf40b19266268406480b113490326009808f06d6267c1db887f135226741a0841d134e0324084817101d30f1c00d899f006601a409f8d8715ae2734327851b0cee1bfc314824513360174166815d01d22502064c013011e0dac4cf83b7133a26a418783410126193c35e86b51b06146428d8629133603344a68cfd13262db42b3837e816324cc009808f00a2108420c89a70162036c5868b3913e612e2058c87f0842267408485ff11e6049406d409390fe236c3d981d9045e23ca009c013133900960a180710daa1b5c0eb86530d16236c6c888b311e609cc4b3822f1325004e00989a5134600944d384ab076621fc044cda50cae1aa4390404d90fe194c6d24025806601440478013004a25344d1887f06e602c41e88a1101262caa012c87f1346004c4d284b100e2023c1a083df1b49004e4d1808f0682108406680c3129a21fc4998149133e0dbc4ce89a91b4a193c35a804d134e00944a080130f6501366d286570d5212bc1d98720804b0f44127815d1baa2682009cda50ca21adc327801b133e04fc03880331052209c4158089009a032437f89a7076a0ebc4d589a1146a14e418b899b052a064c3218195002600ac012896683270c4418985b4809b369432b86a9003600cc122804d0326266c3bf84af134e0f4464d419380660b3c1288d8702120434479822315050526066894d134621fc038808f068226746d286570d520f6a058c109024a0522047c08f016205c6066894c816302c40288a1102e22b6c60f87a082e70e5c479417190fe26744d181dd133a268c6d286570d5201a41ed899f147635ac4d040b1933a02c408089a282932d24479410183ba1e82058c03310fe01a40a48941020202c432786b514520fbc1cb89a7078a2684699899e8163267443f801b016200ba080c99d10fe006c08481008293267443f801b0212047c080c8f3006a197432988db0163267401981dd183e22e44d1408f80a22694395842480ef106457c89a680a321fc02889a300ee26940588101133e26745dd808f00bf369432b86a90e9e017a080c077134a01444d1834b0f4202c603b89a500a2268c058899d17760dcc43f8da50cae1aa404780ff8e9e26846ba852d13560ed439040b180ee01441bc409d876612ac4434093995a055c02e89f30325023e25884ab129a29544d34077887a01444d1899d03ba101443f801b1b4a194435b830d064e267c187805f9476268202acda5061e312c328405180aa0334028894c80ab02c420289a50f0226745dd80550682017c43f801b00ee0304525894d134e12b46fd86510caa1adc374832b03da10d203bc9a51266) (q (ReplayFast.packedGroup 6 0xb61a0803306d60f144d284191266009c02e4005933a000c41487a106c2307c4d483c5067a14b429889ab000a14cc12c8253133626644c74027800626840ac8d6901710076019824b049a266c58f89aa800f001c00ac1650029001e4d38007004e1d4c4d3801d006600b2013c027134d00ae034887e804f00743d04025806a21fa00ec34100062684003899f076e004c4928033133a00741e3837110fe26a403489cd15ae146c32782ed0dfe091402e815d02c22504499810b01d100764ce8007133e268c038887f1b4a1d2432b400782ca000c4d08033133a001c4d18071003a0d0443f8da5003f195c3548d6a803b2ca41e883370066004c003800310522e6c00f84490bb6007423e8a4b01a500761d183d1066e002c1d08b170c0e011c461876c800f0f442608ad88007004c4928003003a253400388f3022202340d4800711e600744a68013124a04444ce802310fe307c0284007803a253400389a702860e5c4d18007005604241cb89a3003a253400389a7095e0ecc0388031004a0f62003c007133e00744a680030026249451d802706820dbc6ba894110fe244422588dd14a100ae00e894d00e2269c01584af02dd001e00e894d072e268c4ce8007128204f4026805f007e00dc019824500ba058c4cd825904a2092c4d589930af6088c48e820a80bf004c00e894d000e250409e803f006e0e5c4d18399133a00cc42a8133057e0134122805d02c6266c12c8251135615ec509404d86860ec43204007807e0e6c1cc80031052001c09186170986093a003c037006600fc0ae805d08be33045128007008e0b7c07c403f872e268c4ce8343076200744a68071134e00ac0a184af02de0f640848025804a21fa01bc397134600744a68071002624941e68385134e00ac0a184af02de04240858941083a3384499402b80562672018c99d06820d0c51d899e803b00744798397133a000c01989a310fe01b46d2864f0cee00c401f899f07960c5c01b805d04ae333c09d8155134e25044cd83b30e76096412882d1135615ec076804b88960e4201bc003134600fc4cf83cb14760dbc0638933133a21fc6d2865300da1ecc02b8033006e097c57f899b1bde263a01fc003007e0ec4001899d10fe3694329806d006610744d384c5049e095c4a08245028a199a018c013124a021401f401d803a0d0451d8c1e803b004c492801d1282043c43f899d0046014200ec003018e24cc04189a7003a00c420e899e806306a4001401d8006031c4998083134e053401989a3011a019c084841d0766267c1e58a3b199e0d041b78245150a024a001c013003a23cc4ce89250006250404383971346004c49289a510fe36943288a89014d000e00e88f30066012c4d383cd08be057402e800302123304081800d000e003c04c8047119a2e2c1cd81f7057a28d412f8c230475000e01889a3134a0074479804b134e0f3422f899d06ae004c492840900460574019805d009a24cc0428a2d0cde19d434986bb0836267c5e283270006017c512811b129a12c4607405f8ace091414f820503ea263a026c04b134e007447982d70ce1012e01889a306f621fc036809c806305cc00ec9a500262494018801d0096253403181110176269c0268941133a102402f8933014a12a4127405f88be01da026c04b129a02ec4d38013124a044404689a500be0584026867300dd0136344804c80972694009892510fe01840258941021e0bdc4ce404b86f602c44d3845f14660dec05889a7134a012c4cf808d021219c403a404b86f602c44d3887f0026012c4a0806b011a042433880d88097004c492810f0096022a05dc37b016321fc030809d934a2684009892510fe005c058809d134502e6009892502a605641ee894c8163269443f80b10786004c4928017006620a41cb8393072a23cc4ce835f005e014432781090222043c353894d128210646678cc71266091417282f116d2266c14f814f05a502c64d2887f07ce26741af87a0811b268c4ce8b4910fd022e0098925003a014203bcce10d8a2352037c013124a042c04389a5145a2672026c033152e0f0c00989250cf62c6c026899315fe097c150404d80262494043813d0cf603ac2258033152e01dc4d5806f009a05bc4cd826501162694046899f062e0dac5288bd709ea2d5a046c13d077e065a045c4a9078612b425389a680ef09841368993009a266a02fc1650026108406b404d80de2c1a00fc01f133a12a44d1887f006a02c44d040359b4a2b743a74027947635d45e2836f11b9007e4ce89a3095221fc6d2805f0cae0de435480fe802b0374009c013003e00540138933011601344d1807710fe00d404640778902030431b84de809b01344cf83c500ee0cdc026899f002a007c0098319011f2f04508407787ce004a013c04d133e00544d28013011e003c01389a307ce01da013c87f011e01344cf899d1052009c1da85391355023e05c808f002a036a047c99d002a007c00980331052023c4d384c902ae131c25f89a310fe00d401388f3076a2a0c4d582371976252c1fe8770811f005420c89a4811b23e4479408987ce0dca026c013009a268c1f38015134a26741a287a0809b26741d8802710fd00d600a89a506ca236c32b86a90caa1a2c328865b00c2007c00984a907b20ecc1da83af134e26ac4d08cc1054e25044c988cf006e) (ReplayFast.packedGroup 6 0xe241d58007002e004c08480f701e2118402e8245003a005424e88590c0a052c355807305021e2c14e89710eee155c53d888e803b0a042ee833f00e60a7405f878b138223dc49a8955138e270c0318021027e0ef454d4007802e122c00982c500ca01143fd84f718f230941c480f108be36dc02e8139037e067c0ce8c2104c2097c31985dd067e157c2a58073053a26a4003880e802f122c0098165002e16ec2e083f9003e10b4013802d19a2007416287fb016a116c23083ad03f600aa016c48b0b7618d409587fd0752116c3db4027984a04ac08d8880803f00540bc401d802603cc00e401782ca004c2458913004e005c2ec85dd170a01cc407801f005a336c093811d10ae35bc00e402d8bb2059431b861b003a11945628412803f176414e85dd0b6e019450e87fb016a157c2a586191aea32bc5554017804e122c489805d02ca004c00a80170c0a182c31a8b83085a334400f8065008a1fec05a8cb1086211fc09b845f005701cc03285fd101a180c35987e10e7a0bbc164826f01de18ca013cc25023635c200fc0f300262e0c0b2801d99a210b400e801f0bfa1e2c30186b305de1e6200fc42d0aa61fe4531401d9a4a12242a987f90bc21ce4359841505dd005e00989130916017400a8017057e049c1628129093a215c61283a9075612341c48a2b003a0b241348073003e1e2c3ff8c85088e383c2fb80c503760a042c3401f80e60f5c2168165003e321423487870f2229d451087d8803f10b466885fd1a4a29d451087da803b0f5c1bd842d05020594316826b00e60074668829d0bfa1e2c6928a75063a26fa00ec62d0b3210b40b28c85088e11a42fb80c5003a09d438887c6803b1e1c0dd8281003a1c3c3c88a74803b25944b98297125d005e02e81071252174c00b8d4d0abe152c43640178ba616e45ec825f03e20a74610882f00e61e2a00ac49b17a209b46544013830218e400b848b0026005450d830315160b0c38c86f7003a0c1c6a184710fd6159440b882503c220ca00ec48b058618e466d84e30c720a0c6a18772802f1bdc31c860d0b2e163c0c48017118617042e285c9038606ec00e8ae315ee007c2e082f504ba00ba00ec0270b2e1bdc2c780170c7218340c488c3037617040e1840107f20ffc161848b0056060418383091b1a25ac16e82db003a302406787a10fd6159421288ec8057170431c803d00822bd4623802b0c5e18b40b384a5094609ac5bd402b8c72350c27288c6804f18e401589f309ca00b4013818502ee0172013c2c3004d00b60168639005613944f980170b2e163c30681891186170457182f5005f2ee457e8b77003a1fb2016c639002e165c2c7860d0312230c37b81bb0b82070c2e485c5003d00ae00b85970b1e18e4306818911861bdc0dd85c1038617242e28583003f311c0578b00803b30dc23083a2802f1bdc2cb860d003e014c00e81bb002d009e14d8308803b07442ee8c3e802f163c31c860d002e165c00f8053041a29ac01e848b06060624013807f07460e2422f801d1a0614fc67782f30e56297443288bf0a3d00761d1837b0586163c2cb85850dee18e400e82f303b215142af8565185616642968373084200ac07a842c805700ac3bb876f153100ae01587cf171a1e144b7402b8e0a1f1a00ec63909a60072013c01f0586061401e89130dee18e4184805303c60204604829b0ac9007e24583030586007c2ec829b13f1007e24583031226017431c8d431a9a183400b858f0312165c2c286f705ca04242af854b00262a5457d818119220acc21687f9003e1ddc01c87cf1719007e4c48983129226340a08449019e0d04054887b004605b200ec6390c621bcc54a40179212230a00ac63904822e8c2cb87fb10aa00ec50f825b12262a5a009c6f7058618e424581bb008a165c3fd8501143e0ad466d838512260e0c6a7820f047d001e6b386a2800b267400389a5003e0d04009892510fe005c00a8005129a000c4d08829081201544d1836d004e194446d809311e600743d940278026249400389a5081221fc00189a1061e007c00b83411895001e00f834110fe005400189a106d6268c003899c803f1e8401389a3003e267443f8005129a00cc1af8ae91349009e080899c804b0d6c3d0401f933a21fc00a800313420f141e889a3134e369401a864f091e1d1a00ec39f05f50056002894d003a267c00f89a5082e269c00a89a3146600144a68153000630e45e58b72802b267c00f89a510fe0d4c00a899c803f00144a680c7003b004c492887f002e24cc00189a1133e0c54002894d133a307c20e89a70836269400a89a31466112c42386c90d821ae46c183290a9226a41b887a0802b000c4d080079b4a01b400f4005933a000c4d08007000a268c2578024800b001c0a180031342004c492899d0046001400a801d06820dac43f899f00d200bc329877c803b001400380031342004c492801d11e6018c63d81c50cb1007600e899f183e00aa00ec01d004e0052015c005002624944ce8023000e050c00189a100561df4329802f10fd009e001803310522b6c18c800b001e0f141cf839d1912182c091853b172e011a00ec003134226741878007002624944a0844f11b219fc3678450800b21fc0248245133a000c4d08007077200141a0802d133e273420b841d134a24cc1b8801d004e26a44c980bd0a35)))) (q (q (ReplayFast.packedGroup 6 0x9ac11283e70ac62de40f14013893600ac6038013005f15dc2d6402d9996009c1308b5e8027332c24d8637005a2ecc654863104c201fc009402d8586332c282802b093618dc16e8d4305b6273c03f80308057063c1f18cca804f00b401586370582126c5d2827b196a03c401382db005e273c6a78031819e2a72017c3e5166500b65d2847903fa306a015c2c10c6e28346b740278c6e2ecc4fd8d4e804715540654021804229f45ab402196ae0c6c28b401d89e2145a00dcc930e1e05a43b44017853a223a009c5c10571000e2e680130f5600ac3da85fb07ea11bc0018793002e1e5c00e87bd140a179439787370e721a0436f86ed0e2e1bf43598841107e008400d8027005a008c2488453075e12ca011c0e701ca008c3338673014500b60b58d591891009e009801d140a005c2a980030f2e1e4c16682730c91006e015801d00361ef2010c0e3096a05a408b849109260bac17782cd04362c1200ec0130f56109c00180170f2e1e4c009802b0bca1cbc35286df107e154c00e8ab50eb5007600e80210056004c2f2872f0dbe138441f809f0dda1ed400187ab08de18dc2c685d51b86060c52b837b1a2e2dfc24680df0e4a0e5c09740178042000c00e8027005a27cc00b402d804e007401087c51a82144c0e384e10dee000c3c9802b0f6a1d6c0718021003a13bc2c680130f5615f45bc869706f604145bf890f0dde1cc44a184090bc1009e01082c10c721bd424180030f2600ac3da80210f7a1bdc3ad80e30f1100762a987c700061e4c00987ab00561ed41fa85cd003a009c3ad80e30bc61cbc3768b7f0ada167a00ec0130f5600ac3da846f0bf616ba001c01d004200c43e384e1036a13bc0f982bd0b1a177c5f087c50492071c001829d05b218e415b401d804200b415f801d020d00b600987ab084e154c2f087390d6600bc3cb8775005a2afa017c021005e1d6c01080310f8e004c3d5802b0f6a11bc1fa87bd140a179439787370dda1bf400e84e100661e5c15d82d90fce0dec5d48b2702f60c1c56782ff074500ce01587b5091e12d2018c033002600c450285670aa61eac01587b508de0fd42fd80210baa17342f0872f0e6a1cb4376870d006a009c31c82d90fce15a42b685230f8a191427685dd09a60a2422e4035806200ac3da80130f5628142a985e10e5e11bc2fd8d348067159c03940318ace01cc010802f8baa0aec31f85a8805700ac0108363039900ae23e80210b2617540158073003a30b2015c02100e61bdc3c9828b00e61e4c3e385f90aa611f401085d500261eac2e68c1b0eea02840f782f90f7a126c0c88c070f8a27842738b6107e60dec38a401b8f121ed2009c5df003600ac017858f003a282c3dd8012805f006c3b787c0805700bc00dc55300621ef421580330eb600ac0e687b50bf6006c6854033806a00c43de836300661ed201ac0310f7a10ac2a985e10e5e1a6c0568bcd036201943ba87c704021e4c37b8c03043900c653784870bbe00ac27088d7180202cc1338acd092a255c2b1402b806a00dc01a87c70b26121c2eb80310142291401540378b66164c243843901661e0468f8cf3008e33d40d340358b661f1c3ad87bd0856027c2a984870bae17342f0872f0e6e1a045d786fd0eea36c428880330f6a045460d87968067154c530847307ae0dec532401b8aa61d6c0e687b500661ef421585e10e6e1bf45da801b02d21e5a019c1cd0f6a13842a986010b0a1d6c24385d7005618fc61683f70bc61d043c9872f14ae038c3768456805700ac3cb4031805e121c2eb802b0f2e306c3ba801d07f21d6c2c986a1185a073442b84210f261e4423d87c70aa617840f7837b1a161cbc3de86a50e26126c2ba82a309ce1f12017c1ed0f8100b6015828f0f561d6c2ef82e5003a05940b487bd0de21cfc3d083f3172a1794191872f0f821b7c3768dc5021600b4039864b149d00b6246849b08aa1ed2015c01d090e00ac3de802d02ca10e46bf884b0de21e0428284d909f20fac56d83210f421d143da848d07ee107c19787c5190210440e48c60805b00ac3de802f005a1e345f1849b0aa610846768ca8805f17045f9402d80561ef424382e5003a00b43a28407106208aa016c02b0f7a1d6c00e85e515921cbc39c86ed0d660bac164824b0c5e123424d87b50bf60fdc68b8d1108aa107c1db83150b0a038c0708ab30f260af43ba80a104ee1992015c75b08ea05a417286fb17561ed424683f9174e01ca013c7c718620194050401d8c7201cc01c87c10f2e18dc3de801d0eb607340b486fb0f69007631c807300721f042778db90a8a18dc3de842b0039008601c87c0803b18e430385e10e6e1bf439786ed00e600e43e083630f6a123c1fb88c4803719343e5801b04621f0200dc64d0f9610ac2e684870bae306c3ba86390b261bdc3d884f3015630b43ad85e10f261cbc3768baf15821f1c4f387b4802f13b42c6835117d2145a009c7c10eea004c5e481b30376162c3cb841504fa10cc1a085e30b161cbc39a87390e061a6c34886b30a12087c0f58abf0036044c028401385021e2c0dd8777053a25c2003c007002e122c009844b07520074252845f025e0a04039878b053a2cc4010401d89160eac00980070502005c225801d08ca04d42e0860b0c5e18ac58f8073053a1e2c010c9c111ee255449a829312890076226848b0752) (q (ReplayFast.packedGroup 6 0xf242ec808381060ea2047c07f008a12842228c67011e15841f58c80811f0f9c022407f888a01fc31d856e80ff111402284c7099a3162022c045088a00ec633807b05c2014404e8d0280a318ec028407b8c76008c0188758808b1114034403b888a011401d807f00f6023a01dc045007611146278284808b176402282390132026c03a8445155101d600084a100e9026e02283eb10090116241804480bb01745ec8506808b111400085d918b2128424f80c300a6026c12080010bb23164250849f0186014c04d863b018a01143d08b190c2618ec01683e71175031615e88d281872dec02e80791af501162ec834118b2127c05d8c67189e14ac01bc04511d2296431387f3068a00da04cc6110485023e31d8c7c805f340c24f8759007a14d4017808e8107026404140c18132068a05ec0990cf102ee04c876c8173026422c40b5813230ea059c099103102c604c871c815f026429240ad81322872055c099142902a604c8b96811b026461f4055813208da023c0990b9500fe04c80030876313c61483fb0b9217041f888430f6a1824243803f0c6a29e402a8d2307d2160c1b987af07ae0f8414380ab0b1e1d0404680470b3206bc293837b01521ef424787b48153114c377870b0f7a02a412a871b0f8902ae31a853f10fa1e3c38040a988da0cd425b4047800610ec6278c290b8a237c30481bb058e2a0c59d80470cd500fe01f8406814f103c1e28d2a814b11f43da40a393be077c44e409f86461e82048c4fd001a081c146809103e233ea046c4fd001a00244378305058d00fe21c84f909fa003400484830b1e18dc425803f054a169c046805c813b0f4c51b40998ba6000a049c68f03d1005e2c8801681230a345a0408d840615fa03bc50d00ed022e0248004810b18bc1ea862c81070a441c8408189de2e44611817e80ef17545234075893e026a039c55f00da1582038c5410c0e35e2037c5d90dca128426b85f110d101b62238c4e80d70a2c52d4069845a0dcc3d040678bb2000a031c3430f4101862228c4e80bf06cc3c1405180a22be202ac5d30bb21b0a028c3d11656156438f404d80a62b52024c1c70f89011e6b681d317a90116442851d06be0d4c4d640418a8e1e8201fc18d07d635fa01ec52d15f2340a01dc2610b3900e663288a0806f075443a403593962252019c235025a2a0a016c5db0f7d007e00f802c8063110461a4019803223ea017c5bb14cd009e02c8026805b13b43bc400380061f2a00cc5a30031009e02d8b32803f15546828332802f16846cf8be103f205fa00ac065055d004e2d38d5e800f0ccc44b4001893618dc00a864b002601cc00a8cd90b56126c31b84d30a7a00046b7815b002d00060168013000e005466c849b0c6e134c29e85dd08f216ec000801f0e3a28343b28adf199612740ad8467072e238200fc01519b216ac24d863709a614f423c801f01f6005e1908016803f16ec00f8013093618dc00a84d319b214f42ee8479058e2b7c665849d07da33aa000c5bb003e2024003802d002a33642d5849b0c6e134c66b85dd002611e4068844313d6136c19080fb02b6119c1cb83ed058e1e840008764803f001c00a85dd0a7a007c4358a530026126c0138397028d009e00a849b08f2119c00385dd0a7a007c4358013089a0c7a003c4790936005466c85ab0c6e134c66b80cd1996001c0138466800f005466b80cd199610e423c8013093618dc3258091005a33642d5853d072e00bc2dd83eb0642317c1f68395000e329c05b82c700120a1434c402f802a33642d5849b0c6e134c6b7802782b60c8200bcadf1995005600a8027088a141200ac035004e332c018849b002a015c2d682d5005d00560138017002600cc0138479002e004c24d86370c5e005417180fd017e33e201ac49b1a06005c013801317a200ce2e087231add00c624d847907860f245cc4017802e00c42bb40178062009c6658505093618dc23c83e3006617042db8d6f0fa6005c318815b05522efa00bc027199611e424d83e30a7e1414018809100262db4017826b0872329c00b4033802a16b45e84031804e14146658479006217042db8d6f02421f4a018c49b0c6e18bc009803102b603dc24e403188f2126c2338027002a0e345344027893618dc23c80270062061c08c8d6f08ce170400a83a7003d00c623c849b004e024400986370062285c45785c10d2900c6013802d08f2126c0488637006217042df84631ade35d401984d51aca0b7c3188cab19722eec3098a111596157c1a34033819a009a018c027019a2f8a016c4790936111462c402b90061e82013c0270026126c31b8479005633bc65486310b82118c6b78bcb02a20634131802d0a96157c6d0402d99de0a72015c18d004e126c31b84790056066413686eb0c4a0f4c26a8757088a27ac1ae402b97a217046b78bcb08f2126c2318d751a06009c009802b09a22f92015c63709aa110c3d0855d1005009e009849b0c6e11e4013846708c605442e0862f093a0aa43b540278026126c23c802b1a062f446ba85c11ade2f2c31b802680570f3c01585ad031a05f42d3402b8026126c31b84790f6e00542e08d751ade2f2c013c29d18fe135422187a10ac61d7a009c18f0056126c31b80130c6206446a14013893606440168ccb0056009c24d8637180e350c49d8cef060e17046b7801300ae) (ReplayFast.packedGroup 6 0x9e04e8008803f0cec19e800f00b202fa008c0df019203c40278076801b0294062858f007a00d2004c0e1011600340048085003e35dc013804f009a308405181cb14fe004456d805f00c5009e00f802d004e2154053805f082a25c2016c07100ca1f94553401f8146007c0138855014e223a013c8550375007e06f804f111e06ec3d9803f0159003606f80cb0012122c042808f01f603bc03f800d00c200c4062806709162ae401380e307de34dc02980f30e0200ec01e400981be00b402080a30012021402080e1003e034c07b80e700ef001419e809a803f037c508833b003e030407e80ab0a3e142c027807681fb329c07cc88f009e147a004c1cf001203e203bc0df0f66223c06080768083038402080fb8ac2023a07cc08503a2039406940e18196037a020c0c501be021405e80410166151421684210f7a1eac3e0809f01161d6c6288a310dbe1f1c37c88ef01c1021606480de80bf1a7402f400180021d6a03fc5930ac1007e00f807e8103007c042401b803e006a001c01f0102000a038c071000500ce0198002800f001c00140f7803e22b200bc003003e005a018c031000503d600f817f000503ce00f876681e3007c2e840ef89ee000a076c53f000503ae2c1800281d31d6400140e7803e32da072c01f144d038e00f849c81c3355400140df8e56000a06eca710005036e697800281b3321400140d79a12000a06acd030005033653980028197111c00140c9888a000a063c5ef0005031631a8002818717ac00140c18bd2000a05ec5db000502e600f82e2816f155400140b38ab2000a053c01f050101ce2ad800280a317c400140418bea000a01fc5ed000500e66338002803b37040014005800635740018005003a27741e883d31a050076196801c800b0014051833d0039001600282e10081001601c8005000600fc038805119662712028c97f03c2228201fc97f1142079401c89e3000a158429a801c805b10fc001402380061d6402a802c8003007c3cb801f000600fc059843f090e18d40008c6700461ef423a81690f8201442e780a707ae1e04019818b00e61dd400b80b1186227dc3c940a7803e000c00087bd02d211d42b986b1059210546778017091a1f1c2fc80a68167000c31a8a78807f1f14001843f18ce02cc27f803f0ac102ce001858300021ef421f80490f8218243ac805500a226c2053cc310f72173c3e0408b803e1e5a016c02d12c10226000800280e73054356406d900e245a013c0030bb2009c538406392fa25ec044887280c334ec28f4035806a34da020c3370a3d00be03780750a2a1f0200fc01f00da000a00fc02f00821f0400f80030b2610dc6bc401f803e000a020c0030536000c2c1808a805f000c0368003053601040308063085a313c21087ab07e6027c20587090dc21f1c38380730a1200bc3ba407380060a6c04784ff00e5023e52e80028083000c2a280410c7a1f12041ca310f8d01be03d87c480c71934001404f8b02000a012c025009e01bc04788aa804b00944588063116d0096012808313dd028e0018c1d0a8102760e881cf00ae2c2a03fc00501461ecc550807e810b1274042874316b902160428b5c8017002c0128498812328ec05383a080ff024403f808f1141024604888a68137026c44d808313a9026e0318025113900764ec88a101122772006ca7d00390026004800d016d0266422807f11c9024604189e280770f1c5ae40358b4a00ec01a8dfe811f0d343d0408986921e82041c34f0f4101fe1aa87a080f715343d040758aa21e82037c3590f41017619287a080ab0cbc3d0405188521e82022c46b0f6900f61c687b480770e3c3da403787121ed201ac4a30f6900ce2ac803c806300040ba40078aaa001a017c0b913e100b64ac85f112bd00a605e8338803b164c00e40218b2e0af40ff80910475004e43587b48017276c4eb844f128d0006222800118ce004c1b688c100761cac2ec863b005a1e94008800b05fa01bc00780bf016e03546ba8d0d0745004e04480018002319c627803b0f42004c0108a7304fe14bc3aa8036804300a40098c67007618ec01780310c5214b426c85610c220082018c3c50bb2340c05d84a105be0c82017c7a100261cac180802f00761dd2017c0350002176401780790906316403a803100660114109898506a6261a022c9b906a6191a019c03106be0d243238213131500c60198031042622341a2888a806721d41098888805f00d4017803310ea08644264033806208644288345109d00c643b834510f100be017835f0692242c4c5402f90020d4c4c28219120d00a600987a10002319c395803b0bb21b9403e8bf1098e32a4681852f047a00da009cc670e561764037860f118201a424f805101761d540078a73005e02fc16f8a86800300ec0dd800100f601a2000c03b18ce06ec28780b318ce00ec0dd8a7d0052143c30a8c590942127c00083eb19e601740094029807606ec018863b004600042ec802901821d64034807918da00cc5898130807718ec01d804509060152022c04500761114633807f14e6340c540808305c201440478b5b07ce1582047c07f1a0600ec04182e1000228e403f8d03008a12f426e4083808a01fc68184bd093e00ec00085d90c76165437a80a9044e357c041407f808a000431d807f097a18a40478595015202641f586be8133))) (q (ReplayFast.packedGroup 5 0x1d6a009c7c70b3203342c280a10ad615a405480a5132226d415580db016a012a005c0010022001401580070a3203ac024882d001216640668477095210b404580f50f2609944fa8d5f14be2642004c001000a00c4015800900f612a4216808b0a32001c00587ab00921e4c075803b05960ba41458a3d127e0e94014827304f20a6409e869f0b6213a427589b10dbe102c206833100ba021c548400b80221464002802b000e012407589b70016265c01a84a90116019400a875b02d2254407380e50b59002e05380150015004600485190ac20012004c0d9001d001e0038421011200e400487bc801f001c3e040098f820004039879a800f00f400380a709fe06ec0458415000a00ac02f89770112108c3de4007800a001c05984ff01de00243e38c31000217e404487bd085a00142a285cf01161d6c3e287290d061c3416485230b320332004c0890f7a13fc04580490eb61f140b4800904de00840358792801300142a2808b05d20bbc3c986af0126010a003c001000e027c3d54007800213fc00285610a8a022400b842d0105001600e8001000e0fdc00280390842022421687bd0f561f04247809f00ea1c2436e87c700aa00643e24005801a00240458593004e00e400284210eb61f1403781690045003604487bc8013001c062808900ce164c68d8027010203a455c8010800f00043d580a50112001c004809f0f810026009800f001206ec017801a80130004007801308ee029401c8005005a03142108089085a019c2cb80b1012200ec008802507de34dc55c800d00f200dc071848d119a2fb4004875d0ec61c9a00dc1bb00720014044895d00362622007c0a50112001e46b85931a0a001c0488011009e003c51480790026029401c8005005a164c6828007081e03ac424876100aa076a009c067007200140168013018a00ec05d80a50112004455c83ef01c601e400f8c8f049e321a01ec0010f5500ee02d80590172037201ac4150115001606880048067031c002403181860012016c0cf000900ae028800480230dd400840279a0a001a00fc07d00f204ba000c0d700010046002806900a200aa007c0d5079203b2005c0f10de5002604c806c800b002406f80cb000a007c01680df01960014047856100220304004802701922ae461c80bf012a011c286888e800b023c06f80090192032c5e5800f147e02fc02c8ab9000a00b451d83370632002c022400f801e002404a8097015e0332007c0bd001225b40af8097008e009c06f80cb001e032404780330ef603e2016c0df0196147a013c0df0192032c0048027017a023c2948535005a30e455c851e805b023402380570781) (q (ReplayFast.packedGroup 1 0x242cc8011000a00ac28c8007011603ac024800b0002000c20a80a7132d000600080050056001c4168599019a0b2423b80330062022c00986831a36) (ReplayFast.packedGroup 0 0x8005001e02dc3e24001801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21445 : (runProg 6 (evenMask 217) (s21445,get4 s21445 0) p21445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21445 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5835 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1060,(R u121 Z2128 121),(R u62 Z3191 62)⟩,⟨⟨(R Z386 u68 68),(R (R Z6810 u68 68) u98 98),(R Z386 u68 68),(R Z386 u68 68)⟩,(R (R Z1230 u84 84) u120 120),(R u126 Z2386 126),Z3452⟩,⟨⟨(R Z647 u69 69),(R Z6997 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1652,Z2566,Z3775⟩,⟨⟨(R u76 Z796 76),(R Z7529 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R Z1897 u5 5),(R Z2769 u125 125),Z5299⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6342,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1103,Z2242,(R u127 Z3247 127)⟩,⟨⟨Z447,(R (R Z6843 u28 28) u68 68),Z447,Z447⟩,Z1461,(R u127 Z2437 127),Z3579⟩,⟨⟨Z684,Z7093,Z684,Z684⟩,(R Z1706 u98 98),Z2632,Z3830⟩,⟨⟨(R u65 Z845 65),(R Z7591 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u102 (R Z1971 u98 98) 102),(R u127 Z2862 127),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6675,(R u102 Z291 102),(R u102 Z291 102)⟩,Z1127,Z2285,Z3318⟩,⟨⟨(R u76 Z573 76),Z6885,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u126 Z1541 126),Z2485,Z3645⟩,⟨⟨(R u7 Z713 7),(R Z7322 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1818,Z2663,Z3874⟩,⟨⟨(R Z915 u90 90),(R (R Z7689 u28 28) u98 98),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u7 Z1997 7),(R u121 Z2956 121),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6751 u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),Z2339,Z3380⟩,⟨⟨Z603,(R Z6922 u28 28),Z603,Z603⟩,(R u127 Z1595 127),Z2507,Z3712⟩,⟨⟨(R u71 Z749 71),Z7472,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1834,(R (R Z2715 u84 84) u120 120),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u20 Z982 20),(R Z7753 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u102 Z2057 102),(R (R Z3092 u59 59) u64 64),(R (R Z5650 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5857 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),Z2151,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z6821 u68 68) u98 98),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,(R u126 Z2393 126),Z3471⟩,⟨⟨Z652,(R Z7012 u98 98),Z652,Z652⟩,Z1658,Z2586,Z3782⟩,⟨⟨Z800,(R Z7544 u98 98),Z800,Z800⟩,(R u102 Z1902 102),(R u62 Z2781 62),Z5308⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6410 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1108,(R u43 Z2247 43),(R u127 Z3257 127)⟩,⟨⟨(R u76 Z467 76),(R (R Z6847 u28 28) u68 68),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1476,Z2454,Z3613⟩,⟨⟨Z692,Z7126,Z692,Z692⟩,(R Z1735 u38 38),Z2643,Z3840⟩,⟨⟨(R u65 Z853 65),(R Z7595 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u102 (R Z1975 u98 98) 102),(R u127 Z2868 127),(R (R Z5378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6718 u68 68),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),(R Z2289 u107 107),Z3333⟩,⟨⟨(R u76 Z582 76),Z6889,(R u76 Z582 76),(R u76 Z582 76)⟩,Z1553,Z2490,Z3665⟩,⟨⟨(R u7 Z720 7),Z7409,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1822,(R u20 Z2670 20),Z3878⟩,⟨⟨Z956,(R Z7695 u28 28),Z956,Z956⟩,(R u71 Z2013 71),(R u121 Z2963 121),(R (R Z5413 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6780 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),(R Z2346 u125 125),Z3386⟩,⟨⟨(R Z620 u5 5),(R Z6936 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2521 57),Z3729⟩,⟨⟨Z774,Z7494,Z774,Z774⟩,Z1838,Z2722,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z7792,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u102 Z2069 102),Z3105,Z5691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5869 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,Z2185,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z6831 u68 68) u98 98),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1282 u90 90) u91 91),Z2403,Z3512⟩,⟨⟨Z663,(R Z7058 u28 28),Z663,Z663⟩,(R u1 Z1668 1),(R Z2607 u98 98),Z3801⟩,⟨⟨Z804,Z7574,Z804,Z804⟩,(R Z1923 u69 69),(R u126 Z2807 126),(R (R Z5336 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z6518,Z247,Z247⟩,Z1115,Z2254,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u76 Z479 76),(R (R Z6861 u68 68) u98 98),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1490,Z2472,Z3618⟩,⟨⟨Z700,Z7216,Z700,Z700⟩,(R u43 Z1782 43),Z2647,Z3860⟩,⟨⟨Z864,Z7614,Z864,Z864⟩,(R u7 Z1984 7),(R u57 Z2945 57),(R (R Z5391 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6727 u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),Z2313,Z3352⟩,⟨⟨(R u76 Z591 76),(R Z6893 u98 98),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u27 Z1564 27),Z2498,Z3689⟩,⟨⟨(R u71 Z733 71),Z7419,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1826,(R u20 Z2682 20),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z7716,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u71 Z2021 71),(R u62 (R u57 Z2971 57) 62),(R (R Z5574 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6795 u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u20 Z1183 20),(R u62 Z2358 62),Z3413⟩,⟨⟨Z629,Z6960,Z629,Z629⟩,Z1635,(R u121 Z2541 121),Z3739⟩,⟨⟨Z782,(R Z7512 u28 28),Z782,Z782⟩,Z1861,Z2740,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R Z1044 u5 5),(R Z7808 u98 98),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2083,Z3117,(R (R Z5771 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6029,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1088,(R u43 Z2196 43),(R u127 Z3242 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z6839 u28 28) u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2429,Z3524⟩,⟨⟨Z679,(R Z7072 u28 28),Z679,Z679⟩,(R u65 Z1700 65),Z2613,Z3818⟩,⟨⟨(R u1 Z817 1),Z7586,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u102 Z1959 102),Z2825,(R (R Z5350 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z6562 u28 28),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,Z1123,(R u76 Z2281 76),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z493,(R Z6874 u68 68),Z493,Z493⟩,(R Z1498 u125 125),(R Z2480 u64 64),Z3635⟩,⟨⟨Z704,(R Z7297 u28 28),Z704,Z704⟩,(R Z1814 u67 67),Z2656,Z3864⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7660 u98 98),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1992 7),(R u121 Z2951 121),(R (R Z5397 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6735 u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),Z2323,Z3372⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z6897,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u127 Z1583 127),Z2503,Z3694⟩,⟨⟨(R u71 Z742 71),(R Z7446 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1830,Z2700,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u20 Z974 20),(R (R Z7743 u28 28) u98 98),(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2052 u38 38),(R u127 (R u121 Z3045 121) 127),(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6802 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u20 Z1199 20),(R u126 Z2377 126),Z3443⟩,⟨⟨Z637,Z6990,Z637,Z637⟩,Z1643,(R u121 Z2548 121),Z3759⟩,⟨⟨Z788,Z7520,Z788,Z788⟩,(R (R Z1870 u68 68) u98 98),Z2758,Z5231⟩,⟨⟨Z1053,Z7825,Z1053,Z1053⟩,(R u121 Z2115 121),(R u62 (R u57 Z3129 57) 62),(R (R Z5786 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5840 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1062,(R Z2131 u107 107),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨Z387,(R Z6811 u68 68),Z387,Z387⟩,(R (R Z1231 u84 84) u120 120),(R u126 (R u102 Z2388 102) 126),Z3458⟩,⟨⟨(R Z649 u69 69),(R Z6999 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1654,Z2576,Z3776⟩,⟨⟨(R u76 Z797 76),Z7537,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u102 Z1898 102),(R Z2770 u125 125),(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6386,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1105,(R u43 Z2243 43),(R u127 Z3254 127)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z6844 u28 28) u68 68),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R Z1469 u30 30),(R u127 Z2441 127),Z3589⟩,⟨⟨Z686,Z7096,Z686,Z686⟩,Z1726,(R Z2635 u59 59),Z3833⟩,⟨⟨(R u65 Z847 65),(R Z7592 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 (R Z1972 u98 98) 102),Z2863,(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z6713 u68 68),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1128,(R u76 Z2286 76),Z3319⟩,⟨⟨(R u76 Z576 76),Z6886,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u126 Z1542 126),Z2486,Z3651⟩,⟨⟨(R u7 Z714 7),(R Z7324 u98 98),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1819,Z2665,Z3875⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7690 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2007 71),(R u121 Z2957 121),(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6753 u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),(R Z2342 u125 125),Z3382⟩,⟨⟨Z609,(R Z6924 u98 98),Z609,Z609⟩,(R Z1600 u91 91),(R u57 Z2509 57),Z3713⟩,⟨⟨(R u71 Z751 71),Z7484,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1835,(R (R Z2717 u84 84) u120 120),(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u20 Z983 20),(R Z7761 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u102 Z2058 102),(R (R (R Z3093 u28 28) u59 59) u64 64),Z5665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5858,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),Z2157,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),(R Z6822 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u126 (R u102 Z2394 102) 126),Z3472⟩,⟨⟨Z653,Z7018,Z653,Z653⟩,Z1659,Z2587,Z3787⟩,⟨⟨(R u76 Z801 76),Z7548,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u102 Z1903 102),(R u62 Z2790 62),(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6411 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1110,(R u43 Z2248 43),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z470 76),(R (R Z6856 u68 68) u98 98),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1484,Z2459,Z3614⟩,⟨⟨Z693,(R Z7135 u28 28),Z693,Z693⟩,(R Z1738 u38 38),Z2644,Z3854⟩,⟨⟨(R u65 Z854 65),(R Z7596 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 (R Z1976 u98 98) 102),(R u127 Z2869 127),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6720 u68 68),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),Z2295,Z3337⟩,⟨⟨(R u76 Z584 76),Z6890,(R u76 Z584 76),(R u76 Z584 76)⟩,(R u27 Z1554 27),Z2491,Z3666⟩,⟨⟨(R u7 Z722 7),Z7412,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1823,(R u20 Z2675 20),Z3879⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z7705 u98 98),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u71 Z2016 71),(R (R u121 Z2964 121) u125 125),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6782 u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),(R Z2347 u125 125),Z3388⟩,⟨⟨(R Z621 u5 5),(R Z6938 u98 98),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2522 57),Z3733⟩,⟨⟨Z778,Z7497,Z778,Z778⟩,Z1849,Z2723,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z7798 u98 98),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R u102 Z2071 102),Z3106,(R (R Z5695 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6014 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1077,(R Z2187 u98 98),(R u126 Z3208 126)⟩,⟨⟨(R u65 Z424 65),(R Z6832 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u27 Z1352 27),Z2405,Z3517⟩,⟨⟨Z667,(R Z7060 u98 98),Z667,Z667⟩,(R u1 Z1669 1),Z2608,Z3803⟩,⟨⟨Z808,(R Z7578 u28 28),Z808,Z808⟩,(R u102 Z1952 102),(R u126 (R u102 Z2815 102) 126),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6526,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1116,Z2256,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z481 76),(R Z6864 u68 68),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1495 u125 125),(R Z2475 u64 64),Z3619⟩,⟨⟨Z701,(R Z7217 u28 28),Z701,Z701⟩,(R Z1788 u3 3),Z2648,Z3861⟩,⟨⟨(R u20 Z877 20),Z7616,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u7 Z1986 7),(R u57 Z2946 57),(R (R Z5393 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6729 u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),Z2316,Z3353⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z6894,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,(R Z1577 u63 63),Z2500,Z3690⟩,⟨⟨(R u71 Z736 71),Z7421,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1827,(R u20 Z2686 20),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7739 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2992 121) 126),Z5575⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z6796 u28 28) u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u20 Z1187 20),(R u62 Z2360 62),Z3415⟩,⟨⟨Z631,(R Z6961 u28 28),Z631,Z631⟩,Z1637,(R u121 Z2542 121),Z3754⟩,⟨⟨(R Z783 u12 12),Z7513,(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1866 u68 68) u98 98),Z2741,(R (R Z5204 u26 26) u90 90)⟩,⟨⟨(R Z1046 u5 5),(R Z7810 u98 98),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u57 (R u43 Z2086 43) 57),Z3118,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6030,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1092,(R u43 Z2198 43),(R u127 Z3243 127)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u76 Z1439 76),(R u127 Z2430 127),Z3528⟩,⟨⟨Z680,(R Z7074 u98 98),Z680,Z680⟩,(R u65 Z1701 65),Z2619,Z3822⟩,⟨⟨(R u1 Z823 1),(R Z7588 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u102 Z1960 102),(R (R Z2849 u56 56) u63 63),(R (R Z5353 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R Z6563 u28 28),Z287,Z287⟩,Z1124,Z2282,(R u126 Z3302 126)⟩,⟨⟨(R u43 Z506 43),(R Z6876 u68 68),(R u43 Z506 43),(R u43 Z506 43)⟩,(R u126 Z1530 126),Z2481,Z3641⟩,⟨⟨Z705,(R Z7299 u98 98),Z705,Z705⟩,(R (R Z1815 u67 67) u107 107),Z2658,Z3866⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7663 u98 98),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1993 7),(R u121 Z2952 121),(R (R Z5399 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6737 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),Z2332,Z3373⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z6898,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,(R u127 Z1588 127),Z2504,Z3696⟩,⟨⟨(R u71 Z745 71),(R Z7451 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1831,Z2706,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u20 Z976 20),(R (R Z7745 u28 28) u98 98),(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R Z2053 u38 38) u56 56),(R u121 Z3046 121),Z5636⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z6804 u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R u126 Z2380 126),Z3445⟩,⟨⟨Z641,(R Z6992 u28 28),Z641,Z641⟩,Z1646,(R u121 Z2550 121),Z3760⟩,⟨⟨(R u76 Z790 76),(R (R Z7523 u28 28) u98 98),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1871,Z2761,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z1054,Z7828,Z1054,Z1054⟩,(R u121 Z2117 121),(R u62 (R u57 Z3130 57) 62),(R (R Z5825 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5850 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1064,Z2136,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z389 1),(R Z6814 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1233 u84 84) u120 120),(R u126 Z2390 126),Z3469⟩,⟨⟨(R Z650 u69 69),(R Z7000 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1655,Z2581,Z3778⟩,⟨⟨Z798,(R Z7539 u98 98),Z798,Z798⟩,(R u102 Z1899 102),Z2772,Z5301⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6394,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1106,(R u43 Z2244 43),(R u127 Z3255 127)⟩,⟨⟨(R Z462 u12 12),(R (R Z6845 u28 28) u68 68),(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1470 u30 30),(R u127 Z2443 127),Z3591⟩,⟨⟨Z689,(R Z7097 u28 28),Z689,Z689⟩,Z1727,Z2640,Z3835⟩,⟨⟨(R u65 Z849 65),(R Z7593 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u102 (R Z1973 u98 98) 102),(R u127 Z2865 127),(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z6715 u68 68),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1129,(R u76 Z2287 76),Z3321⟩,⟨⟨(R u76 Z578 76),Z6887,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u126 Z1546 126),Z2487,Z3661⟩,⟨⟨(R u7 Z716 7),(R Z7343 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1820,Z2666,Z3876⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R Z7692 u28 28),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,(R u71 Z2010 71),(R u121 Z2961 121),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6764 u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1169 71),(R Z2344 u125 125),Z3384⟩,⟨⟨Z615,Z6925,Z615,Z615⟩,Z1606,(R u57 Z2512 57),Z3716⟩,⟨⟨Z758,Z7490,Z758,Z758⟩,Z1836,(R (R Z2718 u84 84) u120 120),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),(R Z7764 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2061,(R (R (R Z3094 u28 28) u59 59) u64 64),Z5670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5860 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1073 u69 69),Z2159,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z418 65),(R Z6825 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1279 121),Z2401,Z3475⟩,⟨⟨Z654,Z7032,Z654,Z654⟩,(R u1 Z1663 1),Z2590,Z3789⟩,⟨⟨(R u76 Z802 76),Z7562,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u102 Z1905 102),(R u126 Z2803 126),(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z6435,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,Z1113,(R u43 Z2250 43),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z473,(R (R Z6858 u68 68) u98 98),Z473,Z473⟩,Z1485,Z2461,Z3615⟩,⟨⟨Z695,Z7202,Z695,Z695⟩,Z1765,Z2645,Z3858⟩,⟨⟨(R u65 Z856 65),(R Z7605 u98 98),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1977,(R Z2874 u120 120),(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z6723 u68 68) u98 98),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),Z2304,Z3339⟩,⟨⟨(R u76 Z585 76),(R Z6891 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1555,Z2495,Z3668⟩,⟨⟨(R u7 Z723 7),(R Z7413 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1824,(R u20 Z2676 20),Z3881⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7708 u98 98),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u71 Z2018 71),(R u62 (R u57 Z2966 57) 62),Z5570⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6791 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),(R u62 Z2351 62),Z3390⟩,⟨⟨(R Z625 u5 5),Z6939,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2535 121),Z3735⟩,⟨⟨(R Z779 u12 12),Z7499,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1850,Z2725,(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7799 u98 98),Z1023,Z1023⟩,Z2074,Z3114,(R (R Z5705 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6015 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1079,(R Z2188 u98 98),(R u126 Z3209 126)⟩,⟨⟨(R u65 Z427 65),(R Z6835 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u27 Z1353 27),(R u43 Z2408 43),Z3519⟩,⟨⟨(R Z675 u30 30),Z7061,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u1 Z1672 1),(R Z2610 u98 98),Z3805⟩,⟨⟨Z811,Z7581,Z811,Z811⟩,(R u102 Z1953 102),(R u126 Z2816 126),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6554 u28 28),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z1119,(R Z2268 u12 12),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z484,(R Z6865 u68 68),Z484,Z484⟩,(R Z1496 u125 125),(R Z2477 u64 64),Z3620⟩,⟨⟨Z702,(R Z7238 u28 28),Z702,Z702⟩,Z1792,Z2649,Z3862⟩,⟨⟨Z897,Z7619,Z897,Z897⟩,(R u7 Z1987 7),(R (R u57 Z2948 57) u59 59),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6732 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1146 7),Z2318,Z3355⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z6895,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,Z1581,Z2501,Z3691⟩,⟨⟨(R u71 Z739 71),(R Z7434 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1828,Z2694,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),(R (R Z7741 u28 28) u98 98),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2023 71),(R u126 (R u121 Z2996 121) 126),Z5582⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z6798 u68 68) u98 98),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u20 Z1193 20),(R u62 Z2364 62),Z3420⟩,⟨⟨Z632,Z6969,Z632,Z632⟩,Z1640,(R u121 Z2544 121),Z3756⟩,⟨⟨(R u76 Z785 76),Z7515,(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R Z1867 u68 68) u98 98),Z2744,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z1049 u5 5),(R Z7813 u98 98),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u57 Z2089 57),Z3119,(R (R Z5776 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6086,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1098 u30 30),(R u43 Z2207 43),(R u127 Z3244 127)⟩,⟨⟨Z436,(R (R Z6841 u28 28) u68 68),Z436,Z436⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2431,Z3572⟩,⟨⟨Z681,Z7075,Z681,Z681⟩,(R u65 Z1703 65),Z2620,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z7589 u28 28) u98 98),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u102 Z1965 102),(R (R Z2850 u56 56) u63 63),(R (R Z5356 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z6622 u98 98),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1125,(R u76 Z2283 76),(R u126 Z3303 126)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z6879 u68 68),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R u126 Z1535 126),Z2482,Z3642⟩,⟨⟨(R u7 Z707 7),Z7300,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1816 u67 67) u107 107),Z2660,Z3868⟩,⟨⟨(R Z913 u84 84),Z7669,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1995 7),(R u121 Z2953 121),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6746 u68 68),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u71 Z1161 71),Z2334,Z3375⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z6899,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,(R u127 Z1589 127),Z2505,Z3707⟩,⟨⟨(R u71 Z746 71),(R Z7466 u98 98),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1832,(R Z2713 u120 120),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),(R Z7749 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2055 u56 56),(R u127 (R u121 Z3055 121) 127),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z6807 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1222,(R u126 (R u102 Z2382 102) 126),Z3446⟩,⟨⟨Z644,(R (R Z6993 u28 28) u98 98),Z644,Z644⟩,Z1649,(R u121 Z2551 121),Z3762⟩,⟨⟨(R u76 Z791 76),(R Z7524 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,(R (R Z1893 u5 5) u38 38),(R Z2766 u125 125),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z1056,Z7844,Z1056,Z1056⟩,(R u121 Z2119 121),(R u62 (R u57 Z3131 57) 62),(R (R Z5832 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5854 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,Z2147,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z392 1),(R Z6816 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1234 u84 84) u120 120),(R u126 (R u102 Z2391 102) 126),Z3470⟩,⟨⟨(R Z651 u69 69),(R Z7009 u98 98),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1656,Z2582,Z3780⟩,⟨⟨Z799,(R Z7542 u98 98),Z799,Z799⟩,(R u102 Z1900 102),(R u62 Z2777 62),(R (R Z5307 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6409 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1107,(R u43 Z2245 43),(R u127 Z3256 127)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z6846 u28 28) u68 68),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,Z1475,(R Z2449 u107 107),Z3606⟩,⟨⟨Z690,Z7105,Z690,Z690⟩,(R Z1734 u38 38),Z2642,Z3837⟩,⟨⟨(R u65 Z851 65),(R Z7594 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u102 Z1974 102),(R u127 Z2866 127),(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6716 u68 68),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u7 Z1132 7),(R u76 Z2288 76),Z3328⟩,⟨⟨(R u76 Z579 76),Z6888,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1547 u90 90),Z2489,Z3663⟩,⟨⟨(R u7 Z719 7),(R (R Z7354 u28 28) u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1821,Z2669,Z3877⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7694 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u71 Z2012 71),(R u121 Z2962 121),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6769 u28 28) u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),(R Z2345 u125 125),Z3385⟩,⟨⟨Z618,Z6930,Z618,Z618⟩,Z1614,(R u57 Z2518 57),Z3722⟩,⟨⟨Z773,(R Z7491 u28 28),Z773,Z773⟩,Z1837,Z2719,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u20 Z989 20),(R Z7768 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u102 Z2067 102),Z3102,(R (R Z5690 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5866 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1075 u69 69),(R Z2183 u98 98),(R u126 Z3206 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z6829 u28 28) u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1280 121),(R u43 Z2402 43),Z3510⟩,⟨⟨Z657,Z7055,Z657,Z657⟩,(R u1 Z1666 1),Z2599,Z3792⟩,⟨⟨(R u76 Z803 76),(R Z7568 u28 28),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1911,(R u126 (R u102 Z2806 102) 126),(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6494 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1114,Z2253,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z477 76),(R (R Z6859 u68 68) u98 98),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1487,Z2463,Z3616⟩,⟨⟨Z699,Z7204,Z699,Z699⟩,(R u43 Z1773 43),Z2646,Z3859⟩,⟨⟨Z859,(R Z7608 u98 98),Z859,Z859⟩,(R u7 Z1981 7),(R u57 Z2942 57),(R (R Z5390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6724 u68 68),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1141 7),Z2310,Z3351⟩,⟨⟨(R u76 Z588 76),Z6892,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u27 Z1558 27),Z2497,Z3670⟩,⟨⟨(R u7 Z725 7),Z7418,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1825,(R u20 Z2681 20),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z7714,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u71 Z2019 71),(R u62 (R u57 Z2970 57) 62),Z5573⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6793 u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R u62 Z2354 62),Z3412⟩,⟨⟨Z628,Z6944,Z628,Z628⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2538 121),Z3737⟩,⟨⟨(R Z780 u12 12),(R Z7502 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1852,Z2735,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z1032,(R Z7801 u98 98),Z1032,Z1032⟩,(R Z2081 u120 120),Z3115,(R (R Z5765 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6022 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1082,(R u43 Z2194 43),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u65 Z428 65),(R Z6837 u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u27 Z1358 27),(R Z2425 u63 63),Z3522⟩,⟨⟨(R Z676 u30 30),Z7066,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u65 Z1698 65),(R Z2611 u98 98),Z3806⟩,⟨⟨(R u1 Z814 1),Z7584,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u102 Z1954 102),(R u126 (R u102 Z2818 102) 126),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6555 u28 28),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1121,Z2279,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z491 u90 90),(R Z6867 u68 68),(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1497 u125 125),(R Z2478 u64 64),Z3633⟩,⟨⟨Z703,(R Z7255 u28 28),Z703,Z703⟩,(R (R Z1813 u67 67) u107 107),Z2651,Z3863⟩,⟨⟨Z909,Z7629,Z909,Z909⟩,(R u7 Z1990 7),(R u121 Z2949 121),(R (R Z5395 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6733 u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2320,Z3359⟩,⟨⟨(R u76 Z595 76),Z6896,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1582,Z2502,Z3692⟩,⟨⟨(R u71 Z740 71),Z7442,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1829,Z2695,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),(R (R Z7742 u28 28) u98 98),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2030,(R u126 (R u121 Z2997 121) 126),(R (R Z5584 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6799 u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1196,(R u62 Z2367 62),Z3441⟩,⟨⟨Z635,(R Z6982 u28 28),Z635,Z635⟩,Z1642,(R u121 Z2547 121),Z3758⟩,⟨⟨Z787,Z7518,Z787,Z787⟩,(R (R Z1868 u68 68) u98 98),Z2757,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z1051,Z7823,Z1051,Z1051⟩,(R u57 (R u43 Z2095 43) 57),Z3120,(R (R Z5783 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6226,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1102 u30 30),(R (R u43 Z2210 43) u59 59),(R u127 Z3245 127)⟩,⟨⟨Z440,(R (R Z6842 u28 28) u68 68),Z440,Z440⟩,Z1447,(R u127 Z2435 127),Z3574⟩,⟨⟨Z683,Z7080,Z683,Z683⟩,(R u65 Z1704 65),Z2623,Z3824⟩,⟨⟨(R u65 Z843 65),(R Z7590 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u102 Z1966 102),(R Z2851 u63 63),(R (R Z5359 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z6639,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1126,(R u76 Z2284 76),(R u126 Z3306 126)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z6884,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,(R u126 Z1536 126),Z2484,Z3644⟩,⟨⟨(R u7 Z710 7),Z7305,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1817 u67 67) u107 107),Z2661,Z3873⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7688 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1996 7),(R u121 Z2955 121),(R (R Z5404 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,(R Z6750 u68 68),Z334,Z334⟩,(R u71 Z1163 71),Z2336,Z3376⟩,⟨⟨Z599,Z6900,Z599,Z599⟩,(R u127 Z1594 127),Z2506,Z3708⟩,⟨⟨(R u71 Z748 71),Z7470,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1833,(R (R Z2714 u84 84) u120 120),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),(R Z7752 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2056 u38 38) u56 56),Z3071,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z6808 u28 28) u68 68),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1229 u84 84),(R u126 Z2384 126),Z3449⟩,⟨⟨(R Z646 u69 69),(R Z6994 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1650,Z2560,Z3763⟩,⟨⟨(R u76 Z795 76),(R Z7526 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R Z1894 u5 5) u38 38),(R Z2767 u125 125),(R (R Z5289 u56 56) u120 120)⟩,⟨Z1058,(R u121 Z2126 121),(R u62 Z3181 62),Z5833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21445 ok21445)
