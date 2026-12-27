import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s18994 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 1080963974181027894) (lf 286727) (lf 286727)) (node (lf 26941055131661) (lf 82468741136406) (lf 26941055131661) (lf 26941055131661)) (lf 1558297154224275482) (lf 3506491)) (node (node (lf 1187979) (lf 8855464086054305038408) (lf 1187979) (lf 1187979)) (node (lf 99517749035156) (lf 8781442900588476366880) (lf 99517749035156) (lf 99517749035156)) (lf 128108474179749) (lf 3383707)) (node (node (lf 14429642899) (lf 630578717441228808) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238511067168) (lf 12751192106) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 69826438324327) (lf 1026906485001322524)) (node (node (lf 14966579355) (lf 792710506137124876) (lf 14966579355) (lf 14966579355)) (node (lf 1495237412451287052) (lf 127556100358206) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1040449) (lf 837764096744439852))) (node (node (node (lf 1409359877) (lf 8855473085556978401338) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 107762206408726) (lf 7449468971) (lf 7449468971)) (lf 1745101) (lf 3293521)) (node (node (lf 5435957261) (lf 8265105231896812109908) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 999887084515360800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135805726941351) (lf 100064887291958)) (node (node (lf 12416458889) (lf 6789194527430081380360) (lf 12416458889) (lf 12416458889)) (node (lf 125907571876035) (lf 855780692129726512) (lf 125907571876035) (lf 125907571876035)) (lf 62129856913489) (lf 98964502642728)) (node (node (lf 12013854883) (lf 8560199054298754662412) (lf 12013854883) (lf 12013854883)) (node (lf 101553310987325458780586000) (lf 13556711498) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195149) (lf 963869282075672628))) (node (node (node (lf 319495) (lf 117655797940288) (lf 319495) (lf 319495)) (node (lf 132503030849709) (lf 8781650060673777647638) (lf 132503030849709) (lf 132503030849709)) (lf 1008928926708973726) (lf 3342687)) (node (node (lf 1812127763) (lf 1008923972329013334) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023593) (lf 8191183121224739258404) (lf 66524816023593) (lf 66524816023593)) (lf 57731273269289) (lf 112158239719431)) (node (node (lf 8043618172539944263818) (lf 9127526408) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 48933703852101) (lf 8781695110963702595632) (lf 48933703852101) (lf 48933703852101)) (lf 1666396739890462770) (lf 128649974513704)) (node (node (lf 1026919682631049378) (lf 738671708655091732) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1744981) (lf 3195163) (lf 981883682867068980))) (node (node (node (lf 1663115) (lf 128650914381888) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 855768597501820954) (lf 12282388643) (lf 12282388643)) (lf 15772459235) (lf 3539307)) (node (node (lf 10537312403) (lf 1080987064327864416) (lf 10537312403) (lf 10537312403)) (node (lf 69823216705591) (lf 855775194571587622) (lf 69823216705591) (lf 69823216705591)) (lf 131957033582820) (lf 810733703289798684)) (node (node (lf 10805813389) (lf 675616915288408076) (lf 10805813389) (lf 10805813389)) (node (lf 50033081294923) (lf 8560199078488010473528) (lf 50033081294923) (lf 50033081294923)) (lf 7986798647) (lf 123153356161064)) (node (node (lf 57727112241189) (lf 130851816718356) (lf 57727112241189) (lf 57727112241189)) (lf 135254830145686) (lf 3457325) (lf 954863182198341686)))) (node (node (node (node (lf 1204357) (lf 1008908577555349562) (lf 1204357) (lf 1204357)) (node (lf 11812577444) (lf 792716003695263766) (lf 11812577444) (lf 11812577444)) (lf 14698504347) (lf 3408193)) (node (node (lf 1302667) (lf 1053952272021405768) (lf 1302667) (lf 1302667)) (node (lf 93696104730989123407855654) (lf 104464342564896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 127558718357668) (lf 98965375057960)) (node (node (lf 118209782145171) (lf 630578720528236552) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 15570108458) (lf 15235326147) (lf 15235326147)) (lf 110621361578709332299202606) (lf 819754091852234792)) (node (node (lf 1318945) (lf 101164465455116) (lf 1318945) (lf 1318945)) (node (lf 13758931085) (lf 999903577189777470) (lf 13758931085) (lf 13758931085)) (lf 925793) (lf 918828890037256236))) (node (node (node (lf 9463472261) (lf 1080966173606936634) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 10066984982) (lf 12819226791) (lf 12819226791)) (lf 53332690034775) (lf 3424597)) (node (node (lf 5436088337) (lf 8855446078252865290324) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 6789149506826970382372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108013067185963174) (lf 112159514787904)) (node (node (lf 101165137297544) (lf 792708306576998408) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907840344261) (lf 882802289357127728) (lf 125907840344261) (lf 125907840344261)) (lf 132507192074417) (lf 100063611633704)) (node (node (lf 29140078370853) (lf 999876089399148556) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839167571) (lf 720976) (lf 5839167571) (lf 5839167571)) (lf 3162383) (lf 1035926877187342388))) (node (node (node (lf 1122313) (lf 1026943867054456896) (lf 1122313) (lf 1122313)) (node (lf 1080961229026328720) (lf 8191075029336124031002) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1843297) (lf 3424613)) (node (node (lf 14161191059) (lf 1080981566769725526) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 11006509092) (lf 1531963) (lf 1531963)) (lf 66527500738633) (lf 123154631426144)) (node (node (lf 18143888236565) (lf 909801896888844296) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166948361) (lf 855785090176237624) (lf 48933166948361) (lf 48933166948361)) (lf 1859795) (lf 1026930672914726952)) (node (node (lf 1368103) (lf 792714903646765076) (lf 1368103) (lf 1368103)) (lf 1531270608053633044) (lf 3522845) (lf 1035926878395613236))) (node (node (node (lf 81000833945388945089052676) (lf 8456699968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 10335420442) (lf 1482805) (lf 1482805)) (lf 15504007363) (lf 3482023)) (node (node (lf 10537312389) (lf 1035953267077333092) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309471) (lf 11140792358) (lf 105015911309471) (lf 105015911309471)) (lf 61030076604459) (lf 819740902544556060)) (node (node (lf 4228128799) (lf 693631313797922828) (lf 4228128799) (lf 4228128799)) (node (lf 129207314784459) (lf 999900278654959672) (lf 129207314784459) (lf 129207314784459)) (lf 135805122822326) (lf 125352782102568)) (node (node (lf 57727112241161) (lf 84672461881366) (lf 57727112241161) (lf 57727112241161)) (lf 66526426882133) (lf 3375413) (lf 1080963973643763766)))) (node (node (node (node (lf 1204363) (lf 900822188109135930) (lf 1204363) (lf 1204363)) (node (lf 96768634421388) (lf 828744800177422358) (lf 96768634421388) (lf 96768634421388)) (lf 999919527894007962) (lf 3244363)) (node (node (lf 1433759) (lf 954875279644983372) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 107762877497376) (lf 101717107957911) (lf 101717107957911)) (lf 108203214782563847118798886) (lf 9329115176)) (node (node (lf 10134659209) (lf 693629115311538184) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 127550328799274) (lf 1613893) (lf 1613893)) (lf 132507192058063) (lf 954862082686615592)) (node (node (lf 10625756967207516225552) (lf 8560117989505461846028) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449747535) (lf 8781650082664010203198) (lf 7449747535) (lf 7449747535)) (lf 3318163) (lf 1080958476622889004))) (node (node (node (lf 10000375941) (lf 109959619084352) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 130851950936086) (lf 35737416605737) (lf 35737416605737)) (lf 69825364451359) (lf 3359063)) (node (node (lf 11879456909) (lf 1053958869091172436) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 6789194542823244169252) (lf 31339772813353) (lf 31339772813353)) (lf 62129454243941) (lf 125353654517824)) (node (node (lf 50031738724379) (lf 7453313342881852227592) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311429) (lf 122057602613296) (lf 125907840311429) (lf 125907840311429)) (lf 132507124957360) (lf 109955995140136)) (node (node (lf 99517413499043) (lf 7010456383720266088468) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295916739) (lf 15570108504) (lf 14295916739) (lf 14295916739)) (lf 3195157) (lf 98964502741044))) (node (node (node (lf 900799099506311300) (lf 1035953265466703936) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 10335109146) (lf 3691421747) (lf 3691421747)) (lf 53332287299617) (lf 3359079)) (node (node (lf 12013756563) (lf 1026940569861783642) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 1071947978161602598) (lf 104466155454618) (lf 104466155454618)) (lf 66528037642281) (lf 128652189565034)) (node (node (lf 1279039888305635348) (lf 1044909887320686600) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57730333745161) (lf 882806687403638840) (lf 57730333745161) (lf 57730333745161)) (lf 8523817079) (lf 109959619084328)) (node (node (lf 127005875298467) (lf 104463537258516) (lf 127005875298467) (lf 127005875298467)) (lf 1761367) (lf 3277089) (lf 1080962875072053300))) (node (node (node (lf 112711552835717) (lf 8265096218100487585864) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387139475112755220) (lf 130852219371546) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1876069) (lf 3408249)) (node (node (lf 14295408773) (lf 125352782266468) (lf 14295408773) (lf 14295408773)) (node (lf 105015844126878) (lf 91265371340838) (lf 105015844126878) (lf 105015844126878)) (lf 130857656139978) (lf 85770363207708)) (node (node (lf 6375596059) (lf 720652912099065868) (lf 6375596059) (lf 6375596059)) (node (lf 8634058124478226456714) (lf 107764890763326) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 66527500640313) (lf 1080992560946429992)) (node (node (lf 31339370061833) (lf 6493974572352735019030) (lf 31339370061833) (lf 31339370061833)) (lf 53332287332425) (lf 3506485) (lf 900819989488533558)))) (node (node (node (node (lf 1597587) (lf 954865384040333370) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 855766397941694486) (lf 4228259887) (lf 4228259887)) (lf 1794205) (lf 3178833)) (node (node (lf 1187857) (lf 1035940072535146572) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 122056528871456) (lf 100617327796375) (lf 100617327796375)) (lf 135805726957799) (lf 98965375156276)) (node (node (lf 12416376969) (lf 6789149491433807593480) (lf 12416376969) (lf 12416376969)) (node (lf 55531042086981) (lf 828759094365454384) (lf 55531042086981) (lf 55531042086981)) (lf 1080995317913600174) (lf 1026919677798285352)) (node (node (lf 1008894837821505680) (lf 9395896332) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972619) (lf 127556503011396) (lf 14966972619) (lf 14966972619)) (lf 3383707) (lf 819754096684089396))) (node (node (node (lf 13221666949) (lf 1080980466318344256) (lf 13221666949) (lf 13221666949)) (node (lf 91880723694654925561987088) (lf 1044917583902015510) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 123710025162959) (lf 3440987)) (node (node (lf 792721505079361672) (lf 8855419057754612645974) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 66524279136297) (lf 7010591500505180471332) (lf 66524279136297) (lf 66524279136297)) (lf 66528037642343) (lf 9060728896)) (node (node (lf 120409073901723) (lf 107761266884616) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412670170696942895236) (lf 96762929479728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974899) (lf 119852807749672)) (node (node (lf 125906229502117) (lf 7010483405318030360596) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134419) (lf 130857453863016) (lf 14430134419) (lf 14430134419)) (lf 3227927) (lf 954862085102796852))) (node (node (node (lf 352267) (lf 1080990361923141696) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 7010591495007622332442) (lf 12550840499) (lf 12550840499)) (lf 6913040483) (lf 3228009)) (node (node (lf 46731190509573) (lf 8855473106447699329120) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564735) (lf 7010591501604692099110) (lf 1564735) (lf 1564735)) (lf 132506789404901) (lf 85770363011100)) (node (node (lf 88521223397517) (lf 5903633720499123699724) (lf 88521223397517) (lf 88521223397517)) (node (lf 127556839309448) (lf 127555697705016) (lf 127556839309448) (lf 127556839309448)) (lf 8523800679) (lf 116556688949288)) (node (node (lf 1035927981061849222) (lf 107762072190996) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 135254830145746) (lf 3522857) (lf 8264979114614571089974))) (node (node (node (lf 7527046286980976582794) (lf 981894677983346760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 96767761055776) (lf 101716973625493) (lf 101716973625493)) (lf 1603336999258325028) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 126452293894246) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592313) (lf 96762929217578) (lf 4362592313) (lf 4362592313)) (lf 1957999) (lf 954848890963263516)) (node (node (lf 12819112095) (lf 747674509863337996) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921925) (lf 111063425695806) (lf 44535388921925) (lf 44535388921925)) (lf 14093884494345342271550) (lf 8456699944)) (node (node (lf 89464347826477860678565896) (lf 720658409657204758) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12691900407449987498056) (lf 3522871) (lf 981884782781349942))))) (node (node (node (node (node (lf 155659) (lf 100064014827574) (lf 155659) (lf 155659)) (node (lf 1351104630041640972) (lf 7010555464011580047382) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1558295504352788506) (lf 3244351)) (node (node (lf 1302673) (lf 1026930674257133640) (lf 1302673) (lf 1302673)) (node (lf 101167217803412) (lf 7010591498306157215776) (lf 101167217803412) (lf 101167217803412)) (lf 127558718603460) (lf 9328656391)) (node (node (lf 12282224791) (lf 7231754255613330292744) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 13153894442) (lf 5033730115) (lf 5033730115)) (lf 61030076833839) (lf 85770363666460)) (node (node (lf 12819095703) (lf 8781442889593360089100) (lf 12819095703) (lf 12819095703)) (node (lf 1495239061920055308) (lf 130854635290686) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 991345) (lf 94566053576748))) (node (node (node (lf 1409392645) (lf 1035930177333149754) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 7453367393773962166294) (lf 11879702695) (lf 11879702695)) (lf 1745053) (lf 3342673)) (node (node (lf 3288473609) (lf 8855401042256591503444) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1044923081460154400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108016365787996386) (lf 102263910039610)) (node (node (lf 828750302433935496) (lf 7010555456314998652936) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125907840311491) (lf 8191210149419573297200) (lf 125907840311491) (lf 125907840311491)) (lf 62129856913457) (lf 837769590141796392)) (node (node (lf 15235080355) (lf 76971720179724) (lf 15235080355) (lf 15235080355)) (node (lf 101553901283135817486237712) (lf 122059347443786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244301) (lf 981883680853590068))) (node (node (node (lf 1122439) (lf 117656200593472) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 7010483408616565243930) (lf 132503030833297) (lf 132503030833297)) (lf 1008928926708908190) (lf 3514795)) (node (node (lf 10134659219) (lf 8855473100950141190230) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242404392) (lf 8560118002699601379364) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 66528037642341) (lf 112159515148364)) (node (node (lf 8043618171440365453450) (lf 122054918258696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874309) (lf 104465953177656) (lf 57729796874309) (lf 57729796874309)) (lf 2023651) (lf 131948912050216)) (node (node (lf 1026915284114751620) (lf 9932455956) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 48933972254741) (lf 3391773) (lf 1008905280631341108))) (node (node (node (lf 1155085) (lf 128651317035072) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8781505947684724785178) (lf 12282388627) (lf 12282388627)) (lf 15369789635) (lf 3285391)) (node (node (lf 12147925139) (lf 123153759010912) (lf 12147925139) (lf 12147925139)) (node (lf 96111964126363120197550110) (lf 107763280150566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 128108541542600) (lf 6863008536317934354460)) (node (node (lf 720662262378037388) (lf 693631311247785996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979623499) (lf 101160975990840) (lf 58829979623499) (lf 58829979623499)) (lf 16577781975) (lf 1035953265466703912)) (node (node (lf 31339370061863) (lf 81369766690836) (lf 31339370061863) (lf 31339370061863)) (lf 1108007568553951382) (lf 3522861) (lf 1008906378532094006)))) (node (node (node (node (lf 1335429) (lf 1035930175722225722) (lf 1335429) (lf 1335429)) (node (lf 96768634421388) (lf 8191147084731138834454) (lf 96768634421388) (lf 96768634421388)) (lf 122610245066955) (lf 3522881)) (node (node (lf 1433739) (lf 1080973869785677896) (lf 1433739) (lf 1433739)) (node (lf 93696104730989123407855638) (lf 855771895499833376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892455) (lf 9328656424)) (node (node (lf 118209782210711) (lf 666607517547266056) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161633475) (lf 15972810794) (lf 14161633475) (lf 14161633475)) (lf 132507192090855) (lf 98960341893160)) (node (node (lf 35736342749213) (lf 7453313345080875483148) (lf 35736342749213) (lf 35736342749213)) (node (lf 1695823) (lf 1044939574134571070) (lf 1695823) (lf 1695823)) (lf 925761) (lf 954857687056285740))) (node (node (node (lf 10000343173) (lf 102263038083130) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 10067050518) (lf 16040452263) (lf 16040452263)) (lf 69825498701915) (lf 3473749)) (node (node (lf 5436219409) (lf 1008922872817385556) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 7010510435711887654948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108016365787996326) (lf 116557561364544)) (node (node (lf 101165808402568) (lf 792708307113869320) (lf 101165808402568) (lf 101165808402568)) (node (lf 125908377215173) (lf 882802289893998640) (lf 125908377215173) (lf 125908377215173)) (lf 16175186152) (lf 100064014286888)) (node (node (lf 55528357437477) (lf 8781695091172493295628) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107603027) (lf 14898937936) (lf 6107603027) (lf 6107603027)) (lf 3260687) (lf 1053941275965259828))) (node (node (node (lf 9740205138888510980100) (lf 1080987063388209216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131953275027600) (lf 8781370839695903424538) (lf 131953275027600) (lf 131953275027600)) (lf 53332690018385) (lf 3457381)) (node (node (lf 10403111059) (lf 117656200872022) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 11006574628) (lf 34638576050203) (lf 34638576050203)) (lf 66527500738601) (lf 123154631475296)) (node (node (lf 18143888236557) (lf 74772696924168) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333810761) (lf 8781505964177399201848) (lf 57730333810761) (lf 57730333810761)) (lf 1859763) (lf 1035937872303685672)) (node (node (lf 56628003282983) (lf 7010591491709087449108) (lf 56628003282983) (lf 56628003282983)) (lf 1531272257522401300) (lf 3178785) (lf 1053941276905127988))) (node (node (node (lf 81000834017446539126980612) (lf 8855355999663247949896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869924) (lf 10335485978) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15504007331) (lf 3359091)) (node (node (lf 12147990677) (lf 1053967665184194660) (lf 12147990677) (lf 12147990677)) (node (lf 860289795624386718) (lf 130853024677926) (lf 860289795624386718) (lf 860289795624386718)) (lf 1630363545429098570) (lf 837755296893321244)) (node (node (lf 6375612447) (lf 693631314334793740) (lf 6375612447) (lf 6375612447)) (node (lf 129207314768067) (lf 1044936275599753272) (lf 129207314768067) (lf 129207314768067)) (lf 8121032793) (lf 1080990361923141672)) (node (node (lf 31339370061861) (lf 693636811356061718) (lf 31339370061861) (lf 31339370061861)) (lf 53332287348809) (lf 3391797) (lf 100063611715638)))) (node (node (node (node (lf 1335435) (lf 900822188511789114) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 828744800714293270) (lf 1433647) (lf 1433647)) (lf 1843419) (lf 3342667)) (node (node (lf 1695903) (lf 963882478497087564) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 882793493264105504) (lf 105015777091751) (lf 105015777091751)) (lf 13208400238713586335782) (lf 918828891312324652)) (node (node (lf 12416376981) (lf 87970057289736) (lf 12416376981) (lf 12416376981)) (node (lf 46734412161093) (lf 7010591507102250238000) (lf 46734412161093) (lf 46734412161093)) (lf 132507192058031) (lf 963869282075574312)) (node (node (lf 15100813471) (lf 7453340366678639755276) (lf 15100813471) (lf 15100813471)) (node (lf 6375989323) (lf 13153992772) (lf 6375989323) (lf 6375989323)) (lf 3350935) (lf 94566456688684))) (node (node (node (lf 11074117765) (lf 1080976068271767616) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672361) (lf 909809593470238742) (lf 62125695672361) (lf 62125695672361)) (lf 105784551419033653416149022) (lf 3408215)) (node (node (lf 10805715081) (lf 1080980466855444564) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 7010555471708161441828) (lf 66524279136309) (lf 66524279136309)) (lf 66527500755045) (lf 131948912050187)) (node (node (lf 85231410240267290920763402) (lf 828737104132898824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 127555160834096) (lf 125908377182341) (lf 125908377182341)) (lf 16175136944) (lf 112155286831144)) (node (node (lf 125905692565667) (lf 84672327663636) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 15972810840) (lf 14295916691) (lf 14295916691)) (lf 3227925) (lf 900818889574252596))) (node (node (node (lf 1138699) (lf 1080989262411497536) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 84668301262874) (lf 3959857203) (lf 3959857203)) (lf 15101321377) (lf 3424615)) (node (node (lf 14161240211) (lf 1080983765792981082) (lf 14161240211) (lf 14161240211)) (node (lf 12752216218) (lf 6789194543922755797030) (lf 12752216218) (lf 12752216218)) (lf 62129453998121) (lf 9060728952)) (node (node (lf 1279038238836817932) (lf 7010429357724455305228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128106595131529) (lf 111063023042616) (lf 128106595131529) (lf 128106595131529)) (lf 8121147495) (lf 112158239719464)) (node (node (lf 127005875364007) (lf 7453340371076686266388) (lf 127005875364007) (lf 127005875364007)) (lf 52232775720983) (lf 3293473) (lf 98964503199796))) (node (node (node (lf 6346382602072256233604) (lf 954873080219074632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 84668301574170) (lf 101716973740197) (lf 101716973740197)) (lf 1603338648727339076) (lf 3449251)) (node (node (lf 14295670933) (lf 1053968764695822438) (lf 14295670933) (lf 14295670933)) (node (lf 105015575691422) (lf 999890383050309670) (lf 105015575691422) (lf 105015575691422)) (lf 15973834978) (lf 900805695434719260)) (node (node (lf 4228112407) (lf 738667310608580620) (lf 4228112407) (lf 4228112407)) (node (lf 8634058123378647646346) (lf 882809985938522174) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13872496543862660726840) (lf 128650914381864)) (node (node (lf 57728186064937) (lf 7010483406417541988374) (lf 57728186064937) (lf 57728186064937)) (lf 66526963769429) (lf 3522869) (lf 954863184614424630)))) (node (node (node (node (lf 1597603) (lf 8855401027962940342330) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 855766398478565398) (lf 7449485359) (lf 7449485359)) (lf 1843413) (lf 3211601)) (node (node (lf 1140957193) (lf 1053954471044661324) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 127554087092256) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777063) (lf 98965375615028)) (node (node (lf 10805747849) (lf 91268592222216) (lf 10805747849) (lf 10805747849)) (node (lf 46734412128261) (lf 8781478938181588418608) (lf 46734412128261) (lf 46734412128261)) (lf 1080995317645164718) (lf 1035926877187244072)) (node (node (lf 11208532131) (lf 9395961868) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 130855037943876) (lf 16040714443) (lf 16040714443)) (lf 3178761) (lf 900818886352961588))) (node (node (node (lf 13221798021) (lf 116556286296128) (lf 13221798021) (lf 13221798021)) (node (lf 91882494582086001678942224) (lf 1071939182068891670) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 123710025162911) (lf 3473755)) (node (node (lf 1204243) (lf 981902374564741206) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 7231952429390097743908) (lf 35737953542185) (lf 35737953542185)) (lf 62129454243881) (lf 9329164352)) (node (node (lf 120409073868947) (lf 7453367386077380771848) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670172895966150788) (lf 999895880608383024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811091) (lf 123151745286184)) (node (node (lf 125905692565637) (lf 87970862596116) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 111056580640842) (lf 14698569923) (lf 14698569923)) (lf 3277079) (lf 954862085505450036))) (node (node (node (lf 614411) (lf 126451891093568) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 828746999737548826) (lf 12148170915) (lf 12148170915)) (lf 7181475939) (lf 3359083)) (node (node (lf 46732801187861) (lf 1035951068054077536) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 101166210285606) (lf 35738356244535) (lf 35738356244535)) (lf 128108608659657) (lf 774704905868115996)) (node (node (lf 10805813403) (lf 7231799293808627335180) (lf 10805813403) (lf 10805813403)) (node (lf 15570903176) (lf 130854232637496) (lf 15570903176) (lf 15570903176)) (lf 8523800663) (lf 117655797940264)) (node (node (lf 1035927981531652230) (lf 9932767252) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 122060220809366) (lf 3309867) (lf 8486340043499488362550))) (node (node (node (lf 7527046286980775231620) (lf 8855446071655795523656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101167217918116) (lf 792721500716531744) (lf 101167217918116) (lf 101167217918116)) (lf 1603338648727093284) (lf 3219847)) (node (node (lf 10256777031044682629126) (lf 1080992561483350122) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 1071953475719790634) (lf 35738356162593) (lf 35738356162593)) (lf 62129856929895) (lf 954848891365916700)) (node (node (lf 14966595743) (lf 9395585036) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921869) (lf 12751339582) (lf 44535388921869) (lf 44535388921869)) (lf 1040505) (lf 810742498980167724)) (node (node (lf 58827831877675) (lf 8191075027137100775446) (lf 58827831877675) (lf 58827831877675)) (lf 1794139) (lf 3227961) (lf 1008906380545622070))))) (node (node (node (node (node (lf 286739) (lf 900822184887844922) (lf 286739) (lf 286739)) (node (lf 1351106279510409228) (lf 96767089967126) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14967070923) (lf 3309887)) (node (node (lf 1433745) (lf 1035937873511891016) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 101165807632416) (lf 1499191) (lf 1499191)) (lf 127558718603428) (lf 774704907143184412)) (node (node (lf 14429708439) (lf 7453115184498247565320) (lf 14429708439) (lf 14429708439)) (node (lf 13624713411) (lf 655402) (lf 13624713411) (lf 13624713411)) (lf 110620845065368920025317422) (lf 94566053412904)) (node (node (lf 14966579351) (lf 7010591487311040937996) (lf 14966579351) (lf 14966579351)) (node (lf 112713566560397) (lf 909831583702794302) (lf 112713566560397) (lf 112713566560397)) (lf 991329) (lf 94566456229932))) (node (node (node (lf 4630618117) (lf 8855491099955487916090) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 882787995705966614) (lf 12819243183) (lf 12819243183)) (lf 1679517) (lf 3375445)) (node (node (lf 5435957257) (lf 963886876543598676) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 1071944679627030560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870068535266394278) (lf 102263910498362)) (node (node (lf 87970997764232) (lf 7231916385199915925512) (lf 87970997764232) (lf 87970997764232)) (node (lf 125908377182403) (lf 8781505959779352690736) (lf 125908377182403) (lf 125908377182403)) (lf 62129856716849) (lf 100059853537320)) (node (node (lf 1017911383462019235) (lf 1044912086343876620) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 101553901350691461298487312) (lf 127556905664586) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260685) (lf 1008905279020466228))) (node (node (node (lf 1237127) (lf 119854821228608) (lf 1237127) (lf 1237127)) (node (lf 97318457409680) (lf 87971265249306) (lf 97318457409680) (lf 97318457409680)) (lf 1008928926440472734) (lf 3375461)) (node (node (lf 10403094675) (lf 1035945570495938646) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 882795692287361060) (lf 12416639157) (lf 12416639157)) (lf 62129454227529) (lf 116557561659476)) (node (node (lf 8043618172539877081226) (lf 127552476479496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 44535120437257) (lf 7453340390867895566392) (lf 44535120437257) (lf 44535120437257)) (lf 2023635) (lf 8053588008)) (node (node (lf 1026919682161262724) (lf 7010555462912068419604) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1531272257522516036) (lf 3440925) (lf 1026919679140855860))) (node (node (node (lf 42334217805837) (lf 131949449314368) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 107762474844186) (lf 12550824099) (lf 12550824099)) (lf 15369789603) (lf 3309935)) (node (node (lf 14295408787) (lf 8855473108646722584676) (lf 14295408787) (lf 14295408787)) (node (lf 96114251527134608588390430) (lf 8560172046994641551398) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 131957033582792) (lf 819740898383806492)) (node (node (lf 2214846491) (lf 7010456379322219577356) (lf 2214846491) (lf 2214846491)) (node (lf 99740291179273090748661770) (lf 999900278654894136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781943) (lf 1080989262411497512)) (node (node (lf 26940786663433) (lf 5903651740395191353366) (lf 26940786663433) (lf 26940786663433)) (lf 53332287348821) (lf 3260721) (lf 1026920777310011446)))) (node (node (node (node (lf 1597573) (lf 102262634971194) (lf 1597573) (lf 1597573)) (node (lf 11812577420) (lf 8781442895090918227990) (lf 11812577420) (lf 11812577420)) (lf 122610245066907) (lf 3547567)) (node (node (lf 1695883) (lf 109959619477576) (lf 1695883) (lf 1695883)) (node (lf 93696104730988573316399126) (lf 855771896036704288) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 61029942616103) (lf 125353654517800)) (node (node (lf 7896026205551422750854) (lf 675614716802023432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 111056580591658) (lf 15235375299) (lf 15235375299)) (lf 132507192090831) (lf 900818886352863272)) (node (node (lf 10625612834976808796176) (lf 828739302619283468) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436465227) (lf 999903577189843006) (lf 5436465227) (lf 5436465227)) (lf 794689) (lf 954857687458938924))) (node (node (node (lf 11074084997) (lf 1026930672914726976) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 122055857782806) (lf 16040583343) (lf 16040583343)) (lf 69825498701911) (lf 3490133)) (node (node (lf 9731940489) (lf 1026937271326900308) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 91270471270436) (lf 1515577) (lf 1515577)) (lf 1108016365720846502) (lf 119856096297024)) (node (node (lf 101165808386184) (lf 7010591485112017682440) (lf 101165808386184) (lf 101165808386184)) (node (lf 117111478853765) (lf 11811815472) (lf 117111478853765) (lf 117111478853765)) (lf 132507124957360) (lf 102258876825640)) (node (node (lf 55528894308389) (lf 675621313334919188) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107619411) (lf 15570108496) (lf 6107619411) (lf 6107619411)) (lf 3293455) (lf 1080962874132135988))) (node (node (node (lf 13490004101) (lf 123153356161088) (lf 13490004101) (lf 13490004101)) (node (lf 131953275011216) (lf 828746997589950490) (lf 131953275011216) (lf 131953275011216)) (lf 53332690018337) (lf 3506533)) (node (node (lf 12013723795) (lf 8855446081551400173658) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 122056797306916) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 57731139051561) (lf 125353654681700)) (node (node (lf 15944730714125) (lf 1044909887320621064) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852041) (lf 107764488110136) (lf 48933703852041) (lf 48933703852041)) (lf 1728691) (lf 1080973869248479272)) (node (node (lf 56628540153895) (lf 7453313349478921994260) (lf 56628540153895) (lf 56628540153895)) (lf 14295802005) (lf 3211553) (lf 1053941277307781172))) (node (node (node (lf 81000834017453136398098442) (lf 918844283200045128) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387139475112869908) (lf 122056126218266) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15772442819) (lf 3252619)) (node (node (lf 14295474325) (lf 1080989262948466788) (lf 14295474325) (lf 14295474325)) (node (lf 105015844192430) (lf 909818389563260966) (lf 105015844192430) (lf 105015844192430)) (lf 1630363545429098538) (lf 837755301054070812)) (node (node (lf 2080595991) (lf 7010483400919983849484) (lf 2080595991) (lf 2080595991)) (node (lf 8043708269824413548682) (lf 8560289150480558047288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121032761) (lf 126451891093544)) (node (node (lf 26940786647049) (lf 693636811892932630) (lf 26940786647049) (lf 26940786647049)) (lf 66526963769431) (lf 3424565) (lf 100064014368822)))) (node (node (node (node (lf 1597579) (lf 918836586618650682) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 8781478923887937257494) (lf 3288719403) (lf 3288719403)) (lf 1794261) (lf 3457357)) (node (node (lf 1695919) (lf 981896877006602316) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 10738073632) (lf 135802102669479) (lf 135802102669479)) (lf 131407277777123) (lf 94567329103916)) (node (node (lf 10805764233) (lf 6789140484234552836104) (lf 10805764233) (lf 10805764233)) (node (lf 55530505183301) (lf 101166881374256) (lf 55530505183301) (lf 55530505183301)) (lf 1080995317913796814) (lf 981883680853491752)) (node (node (lf 15100813469) (lf 855760900383555596) (lf 15100813469) (lf 15100813469)) (node (lf 7449731147) (lf 13154058308) (lf 7449731147) (lf 7449731147)) (lf 3514795) (lf 819754092523339828))) (node (node (node (lf 13221601413) (lf 112158239719488) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 82469278318614) (lf 62126769446957) (lf 62126769446957)) (lf 123710025195735) (lf 3227993)) (node (node (lf 11879456905) (lf 1080980467258097748) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558569) (lf 96768029491236) (lf 35737953558569) (lf 35737953558569)) (lf 57731273498697) (lf 9060679744)) (node (node (lf 85232590957989897410068490) (lf 104462731952136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167502018) (lf 130853695766576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 974947) (lf 116553870213160)) (node (node (lf 125906229436579) (lf 693635711844433940) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698602707) (lf 127558247841886) (lf 14698602707) (lf 14698602707)) (lf 3162391) (lf 918833288083767348))) (node (node (node (lf 106507) (lf 125352379449408) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 999883785980166170) (lf 3959873587) (lf 3959873587)) (lf 15101313184) (lf 3457383)) (node (node (lf 7748434236364146507923) (lf 119855224127578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550815898) (lf 96768163708966) (lf 12550815898) (lf 12550815898)) (lf 66527500509225) (lf 9329164408)) (node (node (lf 1279039888305586188) (lf 81373255860236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15570903236) (lf 12348686392) (lf 15570903236) (lf 15570903236)) (lf 8121147479) (lf 112158642372648)) (node (node (lf 819750800901554310) (lf 855765298430066708) (lf 819750800901554310) (lf 819750800901554310)) (lf 12618104422856315822162) (lf 3326241) (lf 7379535399074901999670))) (node (node (node (lf 7526974222789667537028) (lf 8265105225299742343240) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740181) (lf 1044919782925271066) (lf 101716973740181) (lf 101716973740181)) (lf 1603338648727339044) (lf 3473785)) (node (node (lf 7822230220957683957892) (lf 1080990362460094566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356228145) (lf 855780690384781354) (lf 35738356228145) (lf 35738356228145)) (lf 15973834954) (lf 900805695837372444)) (node (node (lf 6375596055) (lf 747674506776330252) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478159274122) (lf 8560172060188781084734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523735135) (lf 131949449314344)) (node (node (lf 89464347826477860678582308) (lf 87970996813846) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 66526426865737) (lf 3359031) (lf 954863185017077814)))) (node (node (node (node (lf 7158066364012550996100) (lf 963872583295090746) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 8191210135125922136086) (lf 3154468903) (lf 3154468903)) (lf 1843405) (lf 3244369)) (node (node (lf 2214731789) (lf 1080976068808933452) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322663) (lf 130852622024736) (lf 135802505322663) (lf 135802505322663)) (lf 135805324288167) (lf 100064886784054)) (node (node (lf 12416458901) (lf 747672310840082440) (lf 12416458901) (lf 12416458901)) (node (lf 112713432342723) (lf 7231979457584931782704) (lf 112713432342723) (lf 112713432342723)) (lf 1076488969238724782) (lf 1053941275965161512)) (node (node (lf 12013838499) (lf 127552744914956) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 999906875724726340) (lf 16040845519) (lf 16040845519)) (lf 3227913) (lf 918833285130879028))) (node (node (node (lf 73735) (lf 116556688949312) (lf 73735) (lf 73735)) (node (lf 91882494649641645491191824) (lf 999881586957287446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1008928926708973774) (lf 3490139)) (node (node (lf 1543675923) (lf 981902374967394390) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 101166076067876) (lf 66524816023605) (lf 66524816023605)) (lf 66527500755017) (lf 1080973869248479239)) (node (node (lf 6862900449933387776138) (lf 882780299124572168) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670172896167501956) (lf 1044931877553176624) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 811059) (lf 125351036977192)) (node (node (lf 125906229436549) (lf 720657309608706068) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698569875) (lf 122052099637328) (lf 14698569875) (lf 14698569875)) (lf 3326231) (lf 963869284357554228))) (node (node (node (lf 1155211) (lf 126452293746752) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 7453340374375221149722) (lf 12148170899) (lf 12148170899)) (lf 7181492323) (lf 3441003)) (node (node (lf 10182836931262867980292) (lf 8855491120846208843872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823350956091) (lf 828753596807315494) (lf 69823350956091) (lf 69823350956091)) (lf 132506789404873) (lf 774704906270769180)) (node (node (lf 86322065875085) (lf 82472767504396) (lf 86322065875085) (lf 86322065875085)) (node (lf 127556839309448) (lf 909828285167910968) (lf 127556839309448) (lf 127556839309448)) (lf 8523800631) (lf 119854821228584)) (node (node (lf 26940786663461) (lf 9932832788) (lf 26940786663461) (lf 26940786663461)) (lf 1108007568553951382) (lf 3326251) (lf 837769594302578742))) (node (node (node (lf 253969) (lf 1008916275747618888) (lf 253969) (lf 253969)) (node (lf 101167217918100) (lf 792721501253402656) (lf 101167217918100) (lf 101167217918100)) (lf 128108474425509) (lf 3416479)) (node (node (lf 10256777044239291965446) (lf 128651317149802) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953509409) (lf 909828284765110314) (lf 35737953509409) (lf 35737953509409)) (lf 69826572574827) (lf 8265105201110486532124)) (node (node (lf 10671579287) (lf 96766418878476) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 12751405118) (lf 42336231399437) (lf 42336231399437)) (lf 1040497) (lf 810742499382820908)) (node (node (lf 90068884478223274941366282) (lf 8781370837496880168982) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232909840411) (lf 3359035) (lf 1026920778652483638))))) (node (node (node (node (node (lf 1138821) (lf 954865381221597242) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 792716003158392854) (lf 97318390243469) (lf 97318390243469)) (lf 14967070875) (lf 3350935)) (node (node (lf 1695889) (lf 1035937873914544200) (lf 1695889) (lf 1695889)) (node (lf 34638441930775) (lf 828750298272432160) (lf 34638441930775) (lf 34638441930775)) (lf 125909249589412) (lf 85771235622940)) (node (node (lf 14429905047) (lf 630578719991365640) (lf 14429905047) (lf 14429905047)) (node (lf 14161584323) (lf 720938) (lf 14161584323) (lf 14161584323)) (lf 110621361578709332567638062) (lf 94566456066088)) (node (node (lf 14966841503) (lf 7231952416195958210572) (lf 14966841503) (lf 14966841503)) (node (lf 13758980237) (lf 104459510874174) (lf 13758980237) (lf 13758980237)) (lf 991297) (lf 900814491527741484))) (node (node (node (lf 4630683653) (lf 1053944575440011322) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 111060741341206) (lf 16040468655) (lf 16040468655)) (lf 1826911) (lf 3391829)) (node (node (lf 3288604689) (lf 981901275053113428) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 999887084515426336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1071984270166999206) (lf 102263910547514)) (node (node (lf 101165808402580) (lf 96766150443016) (lf 101165808402580) (lf 101165808402580)) (node (lf 117111747322053) (lf 107763951239216) (lf 117111747322053) (lf 117111747322053)) (lf 62129454063665) (lf 1026920777309929512)) (node (node (lf 1351717) (lf 1071933684510752780) (lf 1351717) (lf 1351717)) (node (lf 101553901350691461298454544) (lf 130855440597066) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326221) (lf 1026919677798383668))) (node (node (node (lf 1368199) (lf 119855223881792) (lf 1368199) (lf 1368199)) (node (lf 131953275027628) (lf 720660608680460314) (lf 131953275027628) (lf 131953275027628)) (lf 1004422578034032798) (lf 3391845)) (node (node (lf 12013707411) (lf 1080981566367072342) (lf 12013707411) (lf 12013707411)) (node (lf 12416630964) (lf 882795692824231972) (lf 12416630964) (lf 12416630964)) (lf 62129454227497) (lf 119856096542810)) (node (node (lf 1286173) (lf 130851011411976) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 855785089639366712) (lf 57730333745221) (lf 57730333745221)) (lf 2023603) (lf 8456241192)) (node (node (lf 1026919682631049348) (lf 96766955749396) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1531272257522515988) (lf 3490077) (lf 8855473082258443518004))) (node (node (node (lf 80999653353768227677749252) (lf 131949851967552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 111061009776666) (lf 12550824083) (lf 12550824083)) (lf 15772475619) (lf 3342703)) (node (node (lf 117110136283283) (lf 1035953266674679908) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911309487) (lf 11140726822) (lf 105015911309487) (lf 105015911309487)) (lf 131957033566408) (lf 819740902141902876)) (node (node (lf 2214846487) (lf 84671790792716) (lf 2214846487) (lf 2214846487)) (node (lf 129206375243971) (lf 1044936275599687736) (lf 129206375243971) (lf 129206375243971)) (lf 16577650871) (lf 125352379449384)) (node (node (lf 31338833174537) (lf 7010456384819777716246) (lf 31338833174537) (lf 31338833174537)) (lf 48934106603593) (lf 3309873) (lf 1035927976698970166)))) (node (node (node (node (lf 1597575) (lf 102263037624378) (lf 1597575) (lf 1597575)) (node (lf 11611177100) (lf 101165136543766) (lf 11611177100) (lf 11611177100)) (lf 122610245001371) (lf 3195211)) (node (node (lf 1302663) (lf 954875279242330188) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 8191210140623480274976) (lf 101717107957927) (lf 101717107957927)) (lf 13208400242012188368994) (lf 131948911853579)) (node (node (lf 10805764245) (lf 7010456377123196321800) (lf 10805764245) (lf 10805764245)) (node (lf 1017928978064244931) (lf 5906235434) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 132507192090799) (lf 918833285130780712)) (node (node (lf 10625756950164884652048) (lf 828739303156154380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6376005711) (lf 1071961172301512766) (lf 6376005711) (lf 6376005711)) (lf 3285391) (lf 1026915281094344748))) (node (node (node (lf 13221568645) (lf 109959216431168) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 127553416003606) (lf 1450033) (lf 1450033)) (lf 69825364451415) (lf 3539285)) (node (node (lf 10805715085) (lf 1035944470581657684) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 1071946878649974820) (lf 35737953558581) (lf 35737953558581)) (lf 1908841) (lf 123154631229504)) (node (node (lf 1269787) (lf 101164197019656) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 11811881008) (lf 125907571875973) (lf 125907571875973)) (lf 16175186096) (lf 102263037575208)) (node (node (lf 55528894341157) (lf 675621313871790100) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430150867) (lf 15972810832) (lf 14430150867) (lf 14430150867)) (lf 3326223) (lf 98964100087860))) (node (node (node (lf 13490069641) (lf 123153758814272) (lf 13490069641) (lf 13490069641)) (node (lf 1466419) (lf 855768595756826650) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 3539301)) (node (node (lf 14161207443) (lf 1008926171352268890) (lf 14161207443) (lf 14161207443)) (node (lf 12752216242) (lf 909817290051633188) (lf 12752216242) (lf 12752216242)) (lf 66528037642313) (lf 126453166309478)) (node (node (lf 18143888187405) (lf 999873890375893000) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874249) (lf 7453367412465659838520) (lf 57729796874249) (lf 57729796874249)) (lf 135255098540210) (lf 109959216431144)) (node (node (lf 100617059360931) (lf 8560117993903508357140) (lf 100617059360931) (lf 100617059360931)) (lf 117112082825364) (lf 3244321) (lf 1080962874669400116))) (node (node (node (lf 95117487743109) (lf 7896161336625625464904) (lf 95117487743109) (lf 95117487743109)) (node (lf 1387137825643986964) (lf 127553684439066) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15772442787) (lf 3375481)) (node (node (lf 12147925125) (lf 1080989263351119972) (lf 12147925125) (lf 12147925125)) (node (lf 105015844192414) (lf 909818390100131878) (lf 105015844192414) (lf 105015844192414)) (lf 131407411962059) (lf 85769960554524)) (node (node (lf 4228112411) (lf 87970325725196) (lf 4228112411) (lf 4228112411)) (node (lf 8634004080183119200394) (lf 8781650079365475319864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8120901689) (lf 126452293746728)) (node (node (lf 31338833158153) (lf 8781343815899115896854) (lf 31338833158153) (lf 31338833158153)) (lf 66526426882121) (lf 3473717) (lf 900819989085880374)))) (node (node (node (node (lf 1335443) (lf 954865383637680186) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 104463671476246) (lf 3288719399) (lf 3288719399)) (lf 1794253) (lf 3490125)) (node (node (lf 7600842271574581133446) (lf 1026932873280389196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841255) (lf 10738139168) (lf 105015642841255) (lf 105015642841255)) (lf 128108608643239) (lf 819754097556504628)) (node (node (lf 12416458903) (lf 90169080578056) (lf 12416458903) (lf 12416458903)) (node (lf 55531042054213) (lf 828759093828583472) (lf 55531042054213) (lf 55531042054213)) (lf 1080995317913796782) (lf 1008905279020367912)) (node (node (lf 15100813457) (lf 107761535320076) (lf 15100813457) (lf 15100813457)) (node (lf 7449862223) (lf 122058944790596) (lf 7449862223) (lf 7449862223)) (lf 3547567) (lf 819754096281436212))) (node (node (node (lf 11074183301) (lf 112158642372672) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446953) (lf 999881586957221910) (lf 62126769446953) (lf 62126769446953)) (lf 123710025195679) (lf 3359067)) (node (node (lf 11879587985) (lf 116556689244244) (lf 11879587985) (lf 11879587985)) (node (lf 66524816023607) (lf 792723700276658212) (lf 66524816023607) (lf 66524816023607)) (lf 57731273498665) (lf 9329115200)) (node (node (lf 102815008776339) (lf 855758701897170952) (lf 102815008776339) (lf 102815008776339)) (node (lf 7822338331541218279556) (lf 909823887121399856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974931) (lf 117653516058664)) (node (node (lf 99517413499013) (lf 693635712381304852) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430134467) (lf 130856782774366) (lf 14430134467) (lf 14430134467)) (lf 3211543) (lf 918833288486420532))) (node (node (node (lf 221195) (lf 125352782102592) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 96767358402586) (lf 12282405043) (lf 12282405043)) (lf 1859683) (lf 3539303)) (node (node (lf 1220629) (lf 1026943868799320160) (lf 1220629) (lf 1220629)) (node (lf 104466155454618) (lf 792724799788285990) (lf 104466155454618) (lf 104466155454618)) (lf 108807751488355205487820872) (lf 85769960357916)) (node (node (lf 88521223397525) (lf 666609716570521612) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490487432) (lf 12348751928) (lf 13490487432) (lf 13490487432)) (lf 8121147447) (lf 116556286296104)) (node (node (lf 1035923583015338118) (lf 855765298966937620) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 122609976631447) (lf 3408169) (lf 7822257256844736544822))) (node (node (node (lf 7527046280383705464964) (lf 963880279473832008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 999883785980543002) (lf 99517816152213) (lf 99517816152213)) (lf 13134550210374361710628) (lf 3506553)) (node (node (lf 1237015) (lf 1080990362862747750) (lf 1237015) (lf 1237015)) (node (lf 35738356228129) (lf 11811553322) (lf 35738356228129) (lf 35738356228129)) (lf 15772434634) (lf 918820093944234012)) (node (node (lf 10805829787) (lf 7010510422517748121612) (lf 10805829787) (lf 10805829787)) (node (lf 1679437) (lf 8781532989073698357310) (lf 1679437) (lf 1679437)) (lf 69826438225983) (lf 131949851967528)) (node (node (lf 89464347826474012186542088) (lf 720658409120333846) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 66526963769417) (lf 3424567) (lf 963870384271835190)))) (node (node (node (node (lf 872488965) (lf 981886981401952314) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 8781505945485701529622) (lf 4228243499) (lf 4228243499)) (lf 1843357) (lf 3260753)) (node (node (lf 3288473613) (lf 112158642733132) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 87966836457504) (lf 135801968320663) (lf 135801968320663)) (lf 131407143526567) (lf 100064887242806)) (node (node (lf 12416360585) (lf 1071931485487185928) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853827) (lf 104465416306736) (lf 117111478853827) (lf 117111478853827)) (lf 1974385) (lf 98964099989544)) (node (node (lf 15235063971) (lf 130851279847436) (lf 15235063971) (lf 15235063971)) (node (lf 130856783569098) (lf 13556645962) (lf 130856783569098) (lf 130856783569098)) (lf 3178765) (lf 954862082686713908))) (node (node (node (lf 188423) (lf 1080981565829988416) (lf 188423) (lf 188423)) (node (lf 91882494649641645491159056) (lf 1071939182068957206) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 8265145767599913156766) (lf 3318163)) (node (node (lf 1812111379) (lf 8855446079352376918102) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119913) (lf 828752497295687716) (lf 66524279119913) (lf 66524279119913)) (lf 66527500754985) (lf 109960491892808)) (node (node (lf 8043492070650799079562) (lf 9127460872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1646665) (lf 999895880608448560) (lf 1646665) (lf 1646665)) (lf 679987) (lf 126450682822696)) (node (node (lf 810742502000967812) (lf 720657310145576980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8043744303020015894674) (lf 130849266401360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162395) (lf 963869284760207412))) (node (node (node (lf 1269899) (lf 1080992560946430016) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 855768596964950042) (lf 12550856883) (lf 12550856883)) (lf 15504023779) (lf 3457387)) (node (node (lf 10182981059645083369476) (lf 1080987063925211232) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823350956087) (lf 8191183122324250886182) (lf 69823350956087) (lf 69823350956087)) (lf 132506789388489) (lf 810733702887145500)) (node (node (lf 10537361557) (lf 7453160222693544607756) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 909828285704781880) (lf 1663051) (lf 1663051)) (lf 7986798679) (lf 119855223881768)) (node (node (lf 22542605918217) (lf 127553281785876) (lf 22542605918217) (lf 22542605918217)) (lf 135254360342678) (lf 3440941) (lf 900819985864589366))) (node (node (node (lf 81605370723245044590002182) (lf 8486529204579442917448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 828761849185206420) (lf 8191147090228696973344) (lf 828761849185206420) (lf 828761849185206420)) (lf 125909316706469) (lf 3359103)) (node (node (lf 12282159251) (lf 131949852033136) (lf 12282159251) (lf 12282159251)) (node (lf 4362543137) (lf 999900278654697514) (lf 4362543137) (lf 4362543137)) (lf 69826572574823) (lf 963856090620674076)) (node (node (lf 12819095707) (lf 792710505600253964) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 122058542137406) (lf 44535388872717) (lf 44535388872717)) (lf 1040481) (lf 819749698637578284)) (node (node (lf 1417261) (lf 10066673686) (lf 1417261) (lf 1417261)) (lf 1558297154224275530) (lf 3440955) (lf 1035927978309894198))))))
set_option maxRecDepth 524288 in
private def p18994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcda64bc25704fd32562b381070549324e23084f09923159c08383dc991f119400e46398c7218a41e34c8d88ca118c00e4c478482311a201c3ab0805322e02e80af012d322600481be8d0306343408066990f00d403a497f883a0dc2051c0a50136028c4bf4c85804600fc04e8c8301f216d62da859e9907053c03342e384320bec1714c8188ce13c263fc21905f616b430282e298fb027c1be802500d531ee04f837d004a198a4e9ca5d13a605344c94c79805201d2206c40d115131de1438c0c98eb02d45e2c02f178931ce0e081c304b609f2638c0a1004a0dfc0354c5788de315a5d1cba3071e2e7a637c22517c131b61d583fe98d7095c13d4c69871e16a2633c2250489319662f82f098c7089c1224c61859605bc0994c5f85e6317612f82d498b713dc2a5819f08c2310613e81c4985f061c33c4bd388ce13da5e5c50d012d251601d83368dd7063c03486818b42173233ec309067119e61168bca8b67118427b40dd80ce03742d985a28ce711440c7466d810a020c179466b979e070a334c5a91881199e11682f28ccb03040b285a30b3e16e42df8c0d02660a1416482ea86130c24183854e855305c42d442a18542151c15442c38ae20b0a331c0550dd50f8607783e08cb301546174653895e2f4a07cc16701f116ae02185aa80970d344a2403d807a012a099c057026501ae02a806a83fb01640fe413580ae04d2033c05500cd0d9602d836481f700fc07d40fd807e03f2034c05500d101b602a806c8c9319cc32945f78ce617da321c6730c91170e33e85c28c6b19b432c460d8cda18d22fdc66d0bf516ce33685b28b5319e42d4460b8c1a182a2f9c60d0be5178e30685e28bb318342ec45c98c1a172231ec6430c7918b6321862c8c2f190c30b45c78c86171a32fc6690cbd195633486548c2b19a430a464b8cd2192a2a0c6810a81196e340865a8ca31a0432846078c0e199a320c6070c81188e30386228c7f18fc33245d18cc617422a0c66b0a81308e165816f043e0b8a605c0c1007e302a1b9c04718450db6030836c80f7017403d407780ba01da0eac04703a90dbe030836e83b701841b941d9808e07620ebc04703ad043602381da808b0114086407580ba01d203cc05d00f1014602180509153017c454413f80be04fa09ec05f0279050e02f814298b300b45e34c5583fe315262bc46d0039178633485e0985330a40c64c5584d206fa301c5b90c05181631f86048c27181c30945bf8cf216fa07cc0bd01f1314e00c833a98a3137c2954c4f81fe0352626c19b0385312e08283de989302d4111824a9827010c01680508b571374028407f8b5601fa375cc1300d51b8e37182df0dd519ee61481908c1f19ec307437180c20dc2623c243012d0dd60308374988b011c11180969887021c04a8244988318641d145af8b5e01fa61fc0830122091261ec2db031930ee227844097f3167430e45a98b5201fa391c2dd0e45023e048808f17f1176e31f85da9873089c28e4c378af61bd25f8cbf11839304e609807e888301fc1d384410b5130d6113852a8527066c1494c338af623ba618c19b037d30be01e809b00ce012c2ce85a29843011c6104c2d8a2214aa615c223048930a62dc85ce984f188c30385a6984b02c4103824480e70174058820700e51f363e5857b0f99164e2c9862297d70b745f54c23844607522cac5950c5930861118bf88b5b16b403f46278cfa189a60fc25304d93076129826a9837161c47e4c1984aa0b841664c17873a110a608c0ad18212fae1298bea8bf317e43c9459d8cda16725f5c26b17d60b322fec6810bf93056430857b10c5168633d85a08d0b1504342864480e700cc0394c138b5219e42cf4c1180ba00a4039459380fe164c2d7458f807e163a2f3c5e700fd303e060858e981b00fc07c458f8b1e01fa2dcc66d0b712ff6433885f0a0221622c7c58f0b55179e2d6823d0b2316442f345b58cf216d22cdc07f17fa166a149c229008e0a4c0ea45bb878622822c7c58f0b7603e2605c16d01f1302611482a68b8319ec2e04c07844a0bc2602c059042a0bf4053818d180701fc5fe85ca8283017c0a04c0182f20bc25ffc18d01ba17342d8c67b0b611a16340866a838f052c34241c18382002c0e34bfd8cf216a2383c57b0e0d2fee023822917f3066c0ea4bf78106021417845f98b0e1e12177c00d003606fa0a2c05f02890bb6177809105d9165e2cb85f897d72fac2fe46778342068c2a745958b2a19da5fac107054d2fce098815097e319c42f5c67d0bd50f562af83d497df095c13e4bed979e00722fac6810be919fe33f8beb8d0217a25f4c25901e609f231bc3ab078d17162e286298ce618a22ccc5990c6e0ffa5f3c63d0c8618025f2c62517c71a0431b4be1816e09125efc3d50c4a18c6340863097bb17142f6c6730bd92f6e1f38bd987520f125ebc00900320cda5eac19d05a92f4e4a0893f128b0d2c4a24bd184b209ea5e7c19d033e153a5e6c52b0a66089c5e5c39d012d2f2620e889e978f010c05a8050978b010c1a98050888319e430c43e181c606c400e43db87c215141ed443d8882024c21e4bc3837a06d400e43d787ae049a323c67d0c8d2f062a6854502fa05fc15248bf86c6100a454c0d3027d228e2a485450952128c11581d487670ecc45483e9117d0ece1f683f311450ec61d883b30039) (ReplayFast.packedGroup 6 0x160460d4d079a0e34262c285870af6213a683cd070b0216344714d0790d215fc4264d059a0a037e2c380de9a0b1f4c2c087ae9a0700340e24d01876e007267fc10707b533f61e48cfb8c5a193267cc30d060a120a67bc3b9003933d62a4854307b133ce19486a099e305f4065813e91b319c42f5862704da14fc1e3486f89fa140446c43f787da0fdc4374cef803a099c1a8c3b90a9d012e1a8804a88070eac2018be5078933b62bd86f099cf02ac33448d785760af43b9484b873614ba424c8490b02163446b484990ae15fc424481b8b02161c415458b85ba206a2c4c5890b16163467345898b1215fc2be884a8b13219c2c4884e99d70c5c5ed4ce9866206ec2434ce791c216044254b4d969a0f2a672c57b107521de2bd885687e30fc41f983e510ed338e163812699af1ebc06fc57b0f61009e01380de8b2702742c9423f843208fa33cc05d0cf126e60f389b89907008c64141a18342335a654c1811951190601186408ccf061c33340f9807e03e2670c259059d334624b8cd099bf03ac487495b8052256a206c181081933760cd81d499b7088c08640df8786037a66cc0170012071266bc28f03b133560cd81d899a711842424c798a9a0a9a618c02d186131de1ce8187088525c601b80f492d70c6465f495192d625c452344cf8abe15542ad88f8816f02dc22a44c5898a133a329c56508be128a1a8c3510ca5253605a824a80970d444a6804b12a1134e267888309a21d22267c4d3099e1d9a33cc043015a19e228bc0c10296027428b4c29815a31e24e5c46b00391bae4e581e50dd5145e0b382f7185231da28ac515012a145a668c5430a9219dc657c22303ad110610c80ab0a4e11020acc15900e932ae1d583c48b27008c2c94ca9881e04fa629c1bf090d1a0604e868092d7053c0a4896a97a715142a682aa956b0d344cd45958b2a15ca375c1df156919060a7809d00d1164e0a786ea886710cc32085bc874b164c1d24b4d8c5e17cc1384afd8a8e0f8a2cac59507892b561a68b54956309c432c847a9293059c0c8490792920df4483435186a20d341a78bb086a32ea41a88bac955b117c2424a838a92150c1ef44ab89ce139422f8486894f12ac2a184a692cf259c522814d12dd259e0a7814912cd29760d68c1c93a7274c4974a5988b211ca527c3a907a9274e1a28b4c93972ab40f68ad48d531aa465749b983ca077c55849b1994e09ea4b6c45f09510b8e0b482e285a3097c168400f801a003c00a801b07620f3a4b4c087010a14721c2c38512cb0c141b649618cee075211fc2f503e608fa4adc0ad00a113be1cd84ef061a0dba32fc65f09d518ee32f863a8cb7196c2f4495380ca1712498c5670a9d14de22d8472892b14dc29c8494921f0b145f746a188be1a82365c6170c991b262428483007632aa363c46109e5190e22d864309d5039e12e80e705011b16190832f003917160aa85c507911aee0048c528d5f06ac11882048d5b00d403d46ab80c22f4a354cca90c9d1a8e02e81b9041d1a8626d84828d3b06ac23d46978d2e25841bc895a8d2f0dec1be8a248d0f142c296447588ea196632585ee8c7b094413646018ac60f7a2ffc45b08e917de2a582808b3716142bd86ca892b0f1c218c26d0be618ba10ec21d05190c6e24a854e851b1adc2c086d4843b0874351828d0d420b7434e421d843a1b1a175ca8314b1087618d86870112022c175831b0d46020402e821d0862104c20a81990b36044c2fb8a83056e1a5a2fbc05f14c2296415b86c48b37017402f828b8b3625a210ec55704aa03dc030805d00be04c44b28a5d059a17fc2fb862905160adc32c86010836107410e86ab0d52035c1d5837d0791180602e805f12ca022404081990d5e290c0a789b101e61b24355459b92a626e40a6896c8863161c356421d92620874146c2db05c21aea10ec0f70d0e04c42ab825500c20174029805f13a60b344d88a4f12ca17fc3008023029e17dc31e858714860a343558683022a08741d583f5121e100435d809b007a0e4c218859a92631a1c098893092d3272c521493180be29aa364c05d00be0eac1f983c7148e053c4b546c78b0e1a72343c5870d0d0c6e34f831a8d8b1aac1f986ae8d3f161c34bc57b0d75196632c869d057a1a5a32cc2b705661a6218dc6a30636065435b858d0d910c6e211814700ba017c0b180d701d6044c088842508321b0c363869f0d8a1a6c18d82b10d210c6e1d5806100ba307c2f8862d07920c4c18c831b0d9a16cc3688363131624c457e81fb0cb11a9e0a7814912d11a8e35386a2939726c40a7896492a705240a5895292e305344b846a78b021a9a4c2ca59130a05344e54a83930a052c5414ccf8446332a666c059042a16b2665c19b03ad264e1bc837f132533260bc8096939f264401189ce998f161c42e4cc58a62330e6608cc30afa16044324cc391fe162c4344cc18b0615ec2c38866997f116c23c4cbd80be0b5265dc4e906c932e611282f2996f00ec00e4cb588d232ce2b2854e849b02c403b4247849a02141234cb180ea0832657c45908e932b6062813c8c8711cc321865c867b09bc29e8478866b0cd4006833c99570c1419b4ca98be609aa653c54b090d329631d86150701328e12c82d49943189c32384730a760f1264fc4df090532762b382a499370ebc1e74c998a921214241803b060e)) (q (ReplayFast.packedGroup 6 0x357e6af886895b32b640ef892c9bb7159c08383de915711946e047978ace22aa267c4cf0f2d1e6e41783e710811c363cd82c10e191e6e3cd82bf0e6137662bd87168f3b1ed415d87528e671ccc3ce4dd79a221f026dac1bf0f47066c59147398f460afc39c4cb584ae32d2543c587150d196e28784f289db07ec6da865b09d90d462b183509b87121c01c8dc29b8f01846e34dc39b8634ba6eac0811ba7022c12244bd89aa12f43b74931876a24c26e8c22709e5373e2308dcd8a1613ca343c4d90d0d372e4b48c629b93096413e4c89802e32226e3c305003937160ed84631b870c142434dc18016006c6974ba3817a03ea1c9c393174536fe27481fc9b7b0c2c1b64bdb955236c45ed493392662c640f28adc9b33020c6cc47c98eda0aec3e44dbb820e2c8c64e8db98452075a6dbc22d0a3936ce6d987929abf20ac16d8802971b0f6c1f54aa984ae24c2395c2c1056e1caa4dccaa7171a0bec59f4915914a357c45348d790960dc245dc56504c2153a443c7dd11751f5616e87d48e1b0af438647cb910e12fc3a8472f8e561cbc16d87468e471cb4391872483db07b448a89b915511ef63de87a18eb60aec420479f91ae1f2a389c7130f421c4615f873687e30fc43cf82c10e2136d60d48c1c9b6723f40fd882a869f0d3c4974db18ace0d426c2c25b04ba0072130c2611b09201e4b4852e83db07b44034d8584c60072396c2df05c21cb26b6c22b03ad1c4e15e87129233073456c48bb901a0b843f543ef885a22ea073c0e70502096c00e43e387de0f8a0f6c1ed03ba246238bc7171ada1de415d886897eb159c1dc82630a9d0f561d6842f07a92d260818124909b213441d4b238ace2fd2569c3f30fad2a1e434883107ea20f253fcb4916320bec5434a7d85ea0bdc53e492192420bd417e8a8e92432c8c17b8a7e900f2b4c4dc89208fc3201c17087e0909b1d5c15d87b88fbb0b7c16e87dc8f87061415047a5818e03242a747179b0a1f4a1f7c3ef109a0afc39d43e38f861c5c16087a4821710ec08583e2918b1dd415d88648f2f154c4624437886e1152157c2b3055e1e5c3d782b50e3d0fde3d787cf046e1c7a159c2b307ed36be19d8356888305cc2204dad82360d5a470c8e1117d36ae3f58581100536a60d781ad0e091d3626484cb09861d326d3c6710ae5369626e83549b47132c3a14d978632365a44ec57d113936863c185810f25367e4468d9d8b0220ba6cdc41f1a0d366604384469b2f0c5c4364d95862e133434e48a587560eb44524d938ac6153c4e5c469139535de6bb801c9b23006c0e14d8b8c461752688c84505761d7267dc3b7196923866c58cbe917333ec4b545998b321912437c3631a211e56437879511c110ae215842d1171080e10185e38bc6193a248c1cd092118ee31d84ea9b1f006c1df4d8d879233ec29b4d8b97c619126c4c3191956357667d847a9a4308ac4b04cb3810e11125edc3b71785236e1db830e91830e641b848ab876e153a450c2510352357243ec6c5090521d61b18d368f2b13ec46d476186262f6a30ac6150c551ca61d588be8e17002c00d83368e13117c65943f787ee0adc15c870a87ef1c241608794855f1ca41578d2085670af415f82b30e490fc615e82bf0e690fbe15e82bb0ec10fae1f783f107ee0faa438c265059d0fbe1f7887510f90fbe45088ab07de21c243ac3e907ea21d243ec87d07ce23021f5c8a507d621ca6c3c5510aae154c3ff4d858f620b043904d8380be0b4a5c4cd83171211445474d83889a112c5454d81951a2e1c2278b8c84cb0994133801c8e531ca415d87ea9aff0b1c0914c0f807e303a688c3ad1a2135f618281da91af235c4304d7b823e0d6a6bcc2230a5935de2b2846b0a9d35d6217842b11811c4e160871285d3097c17480c505a935ce049813e9ae3106c683434b86960d1c5c94d6f8a960b3a6b6c2bd057e1d1a6b5c45f09b2120a6b4c83700ca1e126b3c47504e10b9e12f82e7059d192632e86490921359620f8d63827e0b526b0c3191a9d357e1d488ba88070c642014d5d856209aa6a8cd511a0e356e20f8d269ab323c42c0885499430c646504d57834e018c1074d55829a0e026a8cd0b1aa10ba612f82d505d204fa6a9c2bd0e7935460a38d2b06e2076c04a8093003226ae09f89ab05a510c66768702879710c41e54d4f81b6349465f4d4d8b0e20da647c489090a0cc46474d4b84a209aa61acc350a6530e661c85329a9315941534d47876a32426a2c4dd0a55350e1c086cb08f135061c086cb0a6d34fe1178d3d89f214ba69dc03300f534e626c8d19094e14c43298c2098a7006c0068c529a6302540438d309a6f117428084ea9a6b01941c04d338be609ba698c2451095314e186830518a534be243848509be0cda696c03300e934ae2098d069a53036c693cd1f19db161c6764d258c9a193c2f9862d0a7e09ba691c1ad0e8d14fe29f83c88aab15544214d2185621d1268fc7030b021bba68ec8350b02227a68dc2bd057e1d02399c2bf0e65346622f84d909091c3e160870e9a2f0c645ec4d158ac6128a62fc355005e0d6a4d5c13f18bd0ba612f82e9059d269e116852e9307269c4c185271355344e26a84bd0ec5344621783fe9a1f024c1794d0d9a1a16042bd88449a1b211c2c388d49a1710746834ce5983616046724c1b907a161c45b4c15982a) (ReplayFast.packedGroup 6 0x333c232848491ff178410248fd81e20cb41e748fb83a2069228cc39d0a31124622c84908a0b18fc28248f589be14ca3d5c3111ad50f361e68ba88f3f036c0a8471d8f3e346c38e82c10f5513fe27f88f50a0223ea27fc4fd09fe23ca27dc8f911fe13ec47e4aab858a2f9c0778bee83df20f406d86f083d707bc0f581e31555380e64489708cef0a9415382290ced36d622c847297b7095c5ed4cbb820e0bbc71782611b692cde5f78c6b01de3132296c4f30a5a23ea576cc5709ed2b3e59b8acf03ba2bb2559c57b0eed288e24d8e028d5312cc354493d872a32ea49dc93d06f624ea491c697144507be55981ef124519f601c867c970b0dfc1be8b849c9b02bc03c4b4d81b62d32725c4df19a5392626f84849c8f0b6c17088309a030c646c649bf819234022cbc9bf0b2e12426bbc257196a35da722c0c5027d390e0628177027d390601880749acf06b42658d6681cf039c653cca7050138fe6c2854e870b13dc107839b070938f61f788e29c77005c00481c2861b0c340ed4d3f9a7e07d25e5c50f179511ce18c84729c73142c6a24e3784ae0b14077827e992b095c1628c949c67041c6df81d11c6a38cc1db83de9c6b0b146354e33858a38bc6ff4e3188d2128a717c037005a04a26ffc01d01c637ba6dfc257058a2c8a469c25708be2f6c68c48cd832e1152215c8cd0856234a69bc5650549233e12f88ce928315142a682a48c9334dc22e8648879b0d144a040e7864a0ccc1e680e69a2f0fa468b436986d213da664c22d199131a60548c6899770c0c65d4d5f84b20a02673c08503a932de0cd851a880f101c09f46778cee075a61dc461090d128624f84a0978b08846df43bf808e0a642a78309019e0ec41df42c385ea0b0a569c0b3178927de2928ce690470e3c61d4809808602d404b451b861232da24cc085010e146a1ccc0ab0a4e0e9a1bac39906e90c6e24c831a8fff115468347e78fce208c16d87fe8fb71f9c16f82dd0fb51f8e4fb844b13f51f564438d5e87e7221c1f982dd0faa0b7c56943f38fc20fcc3f182e1101132763fb81428f5f20ec37780db0f5d29fe1308c9c875b0eb431d4a7d94fa29fa6e0c01b0346370419d4c3d8a520d522bfc57f0e2d087e02c821e97f30c641d48d8c954700ec19d436586f22a8c274861b0c1e0d925c5c03901e92a8e1bc8dfe814b04041ef403d814a0d341d38bf900792076667820e8fef0b540bf82ce8fb3064c22a46398302101c0a043ff875618e41ff47d585ba0b7c3ec413d81a204f22d2c2df0fa9168e3fa881905b620f22cfc81d0fee0b6c42141338182168c2cf85a50b7216fc2e88c0b187a04ca51cca7517162d9c51c8aa30a2e2692716c0b51c5700bc0284343972a0d0c5d446c98d920cd2714c69f05190f1e1d483e9078d12ee4a884ba8c770d8c31d83fe843f087c2c74e278a8e152c2514c5d80ba08324b3c05f18b912e64b384b89c4b02841bd83a29c47052c0c74ca380be328a710c22505aa05fc04b4e1f80c216ca70ec209041e386e05880749c33160c41f4537863214da2f1c2050bc611e270bc73109921cf23d0c57b10851c463d082bd0e211b2e0d686d687070e0c365847a8b2f165c32b4e1588b21a1634284729c2705cc5d14a878af62a1a707c58111953736289852c8923158424849619c06336c296440b895a102c14b854e881708a44b043758616102c1ba4dbd8f4a00726d8c1b915592cae1a28b2a990336c400e4bdf876a36f24dfc1cd04aa0a220b8c16d02ca05c44fd49b7875e376a03bc413083e04fa014c02900ed16661d5845b063211cc1b1859893672f641d48bde92af0e7470748ed88ce3732405c50b19011f9e42e880b05c21f9a14dc19b053608a40ea48e5862a11ca2c5c83f0b16232225cc4b912a912ee4ab89b7029626fa25cc9bb029626ca258c4b909761d9c3ba84b10ed91dae3b3871f035e1c123b1c1a903561f1225cc8e50ed61d9425c87628ed712cc261876a91cb12fc26584d111c912ee70988ed0976239a709c4b7098e23d2708c4cd11d9383e11685189c1b17442f2410d821a075c14a867681f7030407d4e0b87f604fa4f3c16913cd382600f803c859b0954166496380b2015c4b14e078722266233dc1670cf63032702c02d09060712339c0a90ce536065c48d8099a3334466784869c0708ac086463d81b618f2700c107025537fe1c683a29bfb07440df4be79b0a0074071827c8f470b1412b87a30a0d2bf607983ce90970e641b646418a9a2bf2303cb33133a080458444f19096143427845dd8076371a283c2c51b7512365f3840083fb12345ac40018a4a02ac2748221071a015c00085e70c0e160428340018bba16bc00081fc8b6b19dc0ec40f98c8216d407c4dfb88ce13ca6fcc32b193d37de1e98bb684a7094c2a04df58aca37742a582aa9be735bc2794df186561a826f7c90f03890e4e21383928cf3061c33c4c83813a320a63fc16918fd08fe10c85ad0b2208fa5f6c02d17d9307e06d8c1e97e72fcc5ee8c1e987330e42954ded82120f7a6f5c109054d36c61308db09bd303fc1534de78a8a151c06a4077815a01da3cdc79b107529f653e8b2105fa2a32431c85d08ba218a6f2c54b0a860a926f1c02302d21a02250c4a10a9d37861d583c89bbf061c1784ddd8aca12a26bac46503661212467c26302890fbe6ba83ef119d))) (q (q (ReplayFast.packedGroup 6 0x66c0218e291aca30c41908aab0a4508d63ba8705046a1d122eac57109f5148e0278c2b0336145a1f2c0cb033606241f28c31009e01b4615851783aa08ac66243e58312032c714802d00860f94250c19b1bde049c23f8e430d8a0a54069854e87cb032c000819b008630840ea8bfb19aa228c4598091042608ac3008531165a2ebc5bd82fb02d2029c0ff8523047a17942e8818d0322051c0a08415107e20e41f28ba886df0bec1828523175d0c164298da310c9032e714819b005a010c08c80cb0d8a07145f7827d03aa335410cc22b1c4d033e1038c2a817f052405f809d00462ffc62a868080ff0e7422340538a4a08e2008c30506521b1c1b7400180020cfc0088043175a2ec44ef8a2f022a0a6c08c8a9b17022d64054845102d20bdc0c885cd0baa17442d0862300a602d4615820703fe320c4ce4053953602a428b829f053205a40cd8b330432071c5dc8d6d0942033c2ee8cb7174a014c341838d00fd145e0cd8c2103aa2ccc1158bb9038f0e4429283a6802300040cd8011038e30840ea8bfb04562eb454d89df17722ccc5848b81024202f41c880ab02e62d64143821e838f2eb41428001033600b402181c7195e075c6dc8d6d011637bc36280bb17722ccc5848b81072202ac219c173043d071e0e3849f03a60a140088001067e00b40cd80431536277c6f783210652181c537804702da302c2de8623174a0e3427b80bd1762010c21983d30a2d011e030839b06da390c0234433817a2ec402184f7174a10cc28bcbb5073a19940bd8c8b0a2e02844ce46658cf2255c4ce851f1c49181e190805f0d8a034c45d443387fa112c219406d858a049a008cbad00da0a140548167031203dc000802d0086049c14989df017a004428bcb0917022e941c6821e838f000446e406d833630840ea8bfb042608ac5998bb10152059c01f845116122e045dc805905f60e4460189488023066c6e382631bde049c23f8329052a1b8c2a786c7077a35f2000c19b005a046c4f98a4301ee000413180c50022047c07180e1019207146dc8329185228e2008c001018a02ec00c801113ca290c0b389f3050a066c0168043181a16e42e78bb114de11443398b95028e267460880ad1c820f8419481c48003010c0cd85dd13e600b44fe800111be071c5d6808b0112017402f811f148627940548dd303fe2d644ce8ba514de145c1bd814b1702199403641c7808600b40cd800111be022c66585dd13ca231c0758c5d1aca33cc0e3805d0c0e26745d2837b0d25292e0608451134b0bf433d41c780ba017c58889a5038e29d2463cc5d037d00064f9802d023e010c0cd85dd13ca290c0b380f7007e046c2a38565053a231c0eb8d6d01160244362801d189a071418e81ff116603ac6148cad14722ccc5dc8b09174a000453749fd805a066c0218081010a27f446f40c98192038c38481c49487044451749fd8aca332a4f9c9e5033630840ea8bfb022208ac08f8a2f0a622ee45d68b3317022d6429282fb050e1fa24f7c2fb13cf386442049e582362a6a46fc51b0d8a09dc0e248dd8ca6066c0168dee918f333c0888d369167066c01680431b06338443882cf038a0064231825f091a339a3cac9711716121a1c4c389190d0ece27b839b09e508e61d988df118e0f94459416f85f608e20b2c16502da059c0b98a4282cb1e540b2816f13e51e564f389e48ee31dc44fe816513dd1dc60b6816714951bb63ca88dc808f011c00e81d703aa0ef438446e3873635b44b283bd094114b63b8852d0582217a154c05705510b8637182e10dd911de22c81ad08ed2fc65f8857299cf339c0284dbd808600ac6de416381c2058a59ec88d07ce232a4fbc39113ed2c4658889a504022cf206ec023013e080405f814d01b913fe2a7827d0192146a27dc4ff09f5396e02c805512f521f626f887d1aea1b1272cc3d3142d395e2a3854b0949395629486c69b770e6c4b248e5896a11644724477896e11da52ec2bb14b9313e1318c4e97bb041c0938bdd002e0ee406386011b75204e2d288129ca702cc6094aad89b62ab2728c39b06d938062c0858710051b4e2c085870da5269e1788225134d21f643e8482983f006400680f497bb041c0938e01005603d2416c4cb09aa20b23cfc131183e2f743cf487d991a06ec244448d9aea21f2166c131075612341664e0d8ace3832727c2410a5d38361ef8a81928208a449f48878116098444349af8fda15ec3f546e385c21b8a11cc169014e08e4706819085c32a0417086f09217242c089811f1219242e4d78119121530265eb8b8a910f159c6048a7e8dcb15ec44342e185c21b92552c79f116d2a0616e82db0dd129ee5408a7b0a462a92540c5270a422a025a5c54b0ced2d1e5a38b130a4a2d2a0f5c1eb03d9390e2a5826310f91c3e15e870e9c630404541420b990e082a717c3ef11a903c607280f100392e560b28b949c13158c7184d65805a313204dc09b1c11055e0ab8e4292c701544b14bed80862fb263fc0a718fd344e2098d64899f1544267410b8ace042a5d1c4c91a2510ce2198ba29c4708340e04c79815e321a0acc0af02b12e5604e8e2281f705b407d440783b2075c14282130b1d057e0c080c502be101a49fc54518f124e62888d38879b0f3449c8349068224fa49ccb93069a24e21e6c3cd1729274e4e98b54892707342494d1b83ae) (ReplayFast.packedGroup 6 0xef4066423f8c020edc67b421f887e014e51e8a371416014c52041f3942a014c509418d9432280c50d8053143d03361dd801c808b066c01684db038a313424d8497093a00040218111023237bc6e481331842075410e854d019a36146fd8091012a011446d83d9041a0634212840506e106361c38c2882e305c43fe872705821f920b8c1710ece0ad442a417185720adc39e4163805a071422f8e0482b30c2c65a40d58b0e160c41940d38032034c71f40cf8d2e248c4af837f1465032e2d38623074228ac22889f4817f1a84099404781ee059c0b88175149100460b38c0c80030d4c0008e29067e00b40cd8043017e011c6578cd503ae36e46b68531050a025410984b1002211fc190832906561b145fa82610176032c090811b054a033c6f3852302b20354290852713062bec5068b25014210ca06ac523017603542208a2b16fa05cc11f858f0142260206ac523017614c425886c70472112406a816300fa0e9c30e85fb031a285c5078a0503e60b0a0c6c17317062de45808b4309d214b20b1cc0d141e175451840d58a4616f43118399074e02844be40cb8336010c1a980011c52011c66a8d6d195e14c425886c508fe075c04a809101950346223845480472a7c01189e281972fd41a985310cf21622033cc290419011e05f8353000238a40cd802d0086032c0e9815b043e0c84194832b0d8a09840238aab037e058c1038c290b66038403380d102b21282068c0e1028e02ec021802d1c52056c0e98565050a03541dc8417054a048420f85330a320594068818d0b9e172c2dc8c0d142e27fc4f485bf18c10636054818f089e063433989b881a329e454b85270471019e0cd804306a638a410f86c50652058c61480e1017e032c0e980d100ce105e149812702f23192033c19b00860d4c714821f0d8a032c016832104c20ca40b18c2901c202fc06880d5077215941528121152a019c4ed416386a6032c10f80431c52013c05f8565005a056c190826102c604841528cc91272330a208c6df0dae0aec37743fd918a1f3a1b7c79d1069058e016819b00860d4c71480cb02b6087c24f8607008600b40cd80cb1c52087c19082610d8a02fc0b180c9024d058e0cd80431c52087c3628163023e12e4693431d965e29e452b897d08a22e5210fc043005a0d4c71480cb02b6127c2b2819b038a37bc13b82c509fd056e2b2819b0ca6128c0e284691555032e0cd804302b61774065415b86a62fec016815b189a22cc0cd81d5045602fc10f40cb86a6066c0ea822b1c4e056c16b8bfb005a313445981c5017e010c451860118420004065831d017e0d4c07180d101a90c76610819b005a0714626804f1c52010c00e831f063a0dbc0758e4104190dbe6108bfb03360d4c0ea822b0a620254048800101a219e4222841107fa29ec596836f16f50ff6182823913722eec53983fd0855032e01683530a62010c451860104260254048848b1c52087c00e831f01950b5e0168121023604ca065c0cb0bca141210fc02d038a0d4c71380431146038c06a8091043e1aec21284170281087e21184150281056e05f819b06a6010c45181d50456084c04a809117f6308424580011c520cfc016847f06521b1400884a301760b5c291815b1766148428281210236379c0ac844109ae28245908b1915f226040b982870142087a26bca2b047e2df2220c05900b62c3211fc173007e02ac334823f131e0dec5af415b8022148c1a9847f09460cac19484710a621804245833f0d06056c349844908822cd429384d68883112461485210882135e1cc861d0c6a15ac26b4441889215c422089f08ae3048458a857110ca200415a87748d2714c4065823882b703846f3841f0472056c53d468386a60cac29886010312032c2f2c6790471148e1c8838d174d110601f8a8914f2396c2204505952e2ecc5158391015200fc0b38b2f17422c1c66684e90a090b5e05f80cf023e038c2f240cf86a603446f340cb8a4e148459a40bf86a60004714819b005a010c08a829b0222046406580bf1842075466a88a30122025411585311c4e0b5c099847f065600440678d1514fa19e42228239082229ec291857105ee24845c48e3c8cf31154332c413088d148e53d8b4705f62c5c2908b1a8267066c62040cf88fe0cac3638d15019e04cc432857d10d104ce268857b10cd033e3a287250e861cd43a087370e8e0fa439684fd171d02fe6f780ff0d89027607d8e1314bd019e068804f0312059406786a71452019c099809d017d04ce6108c2b050a07fc6428998819f00b4068804f0046010c0cd8e290a46033c0148c29028e22cc099841f084627ac5038a19140214cc17d82cb0472160c406452386520c740e28dff003a361445180d48267034402780cf013a06240b28067017f0f940c6406780ce2dea04ec0a71659019e05e85cd0b8229a46308b04804706240b28b87146a29cc05e81490046268c0678b3905f6029c0c685cd0b82318458740238292066c04e8023017e04cc03382fb03fe30ac59c43e596f60bec59640d18336010c0008e29005a0f940e286c501a2034c23f80cb0a4604842f28607195e075c6b680950d8e14c4008866516c62efc5878bbb09d21c72332cbaf0baa2d522f2c2af16a9148e093854f052a338a1f2c3e50a46066c01681b91bde075466a822b1c4e09f40908a948a47)) (q (ReplayFast.packedGroup 6 0x295c02b80c1080e07ce0548a78839327dc292805900ae1acc34782c11499064627c86c709f600fc22281c91b0205cc0c88b3113ee149402c86b312422bfa0c8cb3b177a2a845b282fd032103c608f80f71bca046c27c833f00860c3c078801d018a0b440b28679088a07240d08d810b162eac2928b30839313ec2c186ec8333009434041638112328c1784149807e2cb44cc8b9f152a086c1ca816718f503ee27d871d0e2e0fc428084fd07d2230a05fc56707be2a0c2a68026804700041aa819b004633540168def09be330a04ec1991751008e05f819b0002008c0b1809d0a2e02fc0cd80010046058c149804501ee014a069c84110d210bc42240cb846208dc3c8409d858a3082035c38d06f60e84613806a811f0adc0694023805a066c26d8def0045009e3cb8c80804702fc0cd802d09b6071413982690936125c26e849d0526048402280f70002010c61081d5011e33840458095047e0b0c15b844708aa034c0118027013a2cd46fb8a9d13de2e0a04ec2390a4a02740658d81138a16ec58e409d87a62cc2013c02707a62eaa013c09d0b6e16c407d80bd004e2ca454989ef16e503ee4e489d513de26f204ec09d01f626d2069c0d30289008e24d849d017e0a4c047819b03aa0254021802d008a03dc045823f09b607141398497056e111c0908455042602146108dfb19c2122c0118bb301ee0cfc0a4842506e214140ccc525165d052607b8165029206340cc82e106ee30a425d414981962a346c089d714c2052437e40bf805a02fc02785ab198506860cc823907a62cc45d58525176d066601f8ba914d62ecc597805713ed06365bf83d316f905862c1874281a30a1c17c87e90b061faa065c6e50b3d02fe000819b005a058c05f825704320752036c4fb099e01b42c180cb0a021f3442f8beb1049032e3e888b50eee232441484bf07d22fc2036c58310b223dc4108beb0f8d014e2b281f6808b0114024c00106a901160cd804519aa075c04880950092112403680cb0a8e159c222805309be0b5c06889fb146e114451e4053833601140eb8095009211240488cd50196159c22282950a86151c2a2806d011635b46dc8caf0002014c20a816080a713843638449088a066400c830f059e05141b88421031a014c06881a102360e1a0d0c44b14550666224804302de0586029819902c206320ccca07089628220b7c0f1079d0586224816102dd032e03680490892066c02281d7012a02440458db919aa00b402181f7038a11f4065819903420adc2214199889202540488e0d0889058617a81f31421032e0cd802d008a33546dc806d03ee071426f81bf009211240eb8091195e013c1ed81c9019606640b0820c819703440658d8105f627ea0fbc257058a0a920e4c19b1ada36e4657816f82de1384363819109f62104434842d148106461f689e682df28d451f8a1b147a2824292857710cd01b602484490336011466a802d022237bc26f85888093066c02281d7012a02440458cd5005a010c10f8def08fa137c0248115053e0a6408382b7088e11542c44049808a3354016819b043e37bc26f81d704260a146dc8caf095e069c0e4804904760624093806d055a06fc0ff8a05047a285c053816902de06440fb85d30bae18142f582e305ca30742bd83f6847b0bec50b423b808a066c6dc8caf047608f409089f4847b281450b82f5141d08ee0cd8045195e28140228cd5005a066c10f8def09be35b43638a29146214945fe421f833601146b68db9195e0cfc08d8111023e04ca09ec147195104ce5148a0f146227d450b8a0501520bdc0b481c71b160642068c42701a211343f140d1827a28d2065ca0713e211445044045833600b4000804f093a16ac26d8497093631340e2804501a2074c6f7811b0196162206ac06102b22aaa067c02d09b6074c626804f0b56253410640cb858a095c1528cdf009e0cfc22a81870a9e10340658c251bf610741ba80cf01aa22745e440cb83fe31742248cdf00862aac04b81590716107461480cf1452032c05080a912b1032e06583a10c3e174418e8a2112ba31f451340d1808a00b426d8c4d03fe066c0e2849b092e013c2d5849d091600040218c2103aa2fec670808b01220254109823f058604cc08d811f04ee08ec15b80d1043d08ee19f842708aa06345148399047604f622789f88267010c016819b0002136c0e281d501160b0c022823f042602540488c4d093637ec5fd8ce11842125c02785ab093a122c024823d084e04f416b813308aa06341dd82e114520e6448589f90a9e052406688a913d90eee213845519c2109420c837114520e6451f8a090a4a141209ecce103fe013c19f802d008615346c28273061e049c09e842508320dc21ccc44b07e6168c2cf83e911c504f60cc813d089208ec1c38a18847708ec5024387947628d44f58a25140226b42bb83c30596206211dc23b146108f6021802d0336000426d81c503aa022c11e82c387622bf211ec043005a066c02281d5011608fc04a809109b6126c6fd849700020b0c11e8387024203421c3c19b03aa025404581c502662f9c2a6897f061d08f620982c2847702ac1c88525038e18842c8863f047608f42848a0f142e0b043ee42c3808600b40cd804503aa022c11f80950122308426d81c50936125c02785ab093a087c20c8199024e09cc15bc54f019b) (ReplayFast.packedGroup 6 0x1601f805500da00b4000895b0336339c62c8051010a332c2b280430102056c24b808f00460a1404c816708a2033c00280d1166a2e6c4f080250f4a047c5ad82fd134a252406085cd0b9629c42d085a918d201a4291813d176d0016000895b005a014404c819b19ce0a140118c59010a332c021808102b6023c067806d08a2059c07b803f00aa0e442c780570b5216b400285cb0c32176c3398147013a27644e38341038d0276016800112b6066c62c80c50002047c0168051010a332c02180810336339c0ad84970aca3164729895b04ae014c03e805914a20c745338201178901b6011802d0002014404c8c591ca6256c036803f175202ec08f899b165e2a5c5ab8bb300aa059c17e809d0722179c1008b06817700044ad899b175201b4011802d000201440428ccb008602040cd8ce702b6125c2b282850132394c02a80d513762a7405e83910b1e05cc0ba8a8901762a6206acba900da00fc016800112b6066c6738c5900a2021466580430102056c0478023050a02640b380cf13c227644e3839106fe009433182011385033e0b38055017a03e42c7839101a102ee14b82b7004e3662053ce53024d023e240820d189901b60008c59165e00b40008051010a332c02180810336339c0ad84970aca256c03681ff186209a412b8cdf056e023c0888cf113ba266c58380dd14d5023e4ae820113fd01b6515800118b2394c4ad829b0222046453e89dd13362df454b814f1bc5008e0008c590045012615b854f004e012202cc19b005a00046738051010a332c2b28e5305360a4c14b80f1024d012622383b1008b11541f54001805a012402c82131996136c24d8c4d0002081c011c023166a088457b4023842a086c5854001808600b40cd8023023e012402c82131996337424e84970936136c0e280eb04ee011407b805300fa01b462681ff050a00040478a71181616dc5cd899f0b4231c2047c22114a2302c2db85a112f631c4581407d80be102a036cbaf04422c1202cc049033601f46dc84dd1892008c0cd802d009201f46dc84db038a03ac079849b092e137408f8bfb050a0a5c14e811b00da109c22a804501ee0f6c0ba8001067e010c20580f100be023c6148377034203f42db860f00b22e7c06a8b93127a2c12047c49b050a0cfc02c84db189a07fc0a480d480fb0124011811b00da109c22a807d09ba162203ec04500da008c08f811b067e066c0168043195e33540eb8d6d050a022c04880ed00fa0166070838f02ea00fc02b8a7114ae2914528852500b2208a03ec175175e2cb41cb8b55152a2c145bd80a7017501b6011811f02360114000819b011e0ddc0678145195e33540eb8db9012201b403e8b2d014e2a52076c19102ba03ac062c20d037d01f603e8a95050a2eac5aa8b05165a2dec17b80bb072a2e7c0628a691846180c60540bb80b200fc02b8c0518fe29a40a382c9195901f60b38173151501b608f80f71c1a2a0404a8091011613e408d802d00da01f40b3817302ca02ec54780c5818a103c09a406d823601b4070c0ab03e501b61c8811f023603dc70680950122022c14284f9007e0cfc01681a70086015c0e4814701d603b407081bf038a1b1c43e820d02ba0b4452b821f01f601b210fca4714b6301452941c987220a1402b803f005a010c614819112c6295c2d485250c320e9c224844514d906460628135195a007420a8ce1183d051602484dd1985015e02b8c0e81e301842a7830b1b79033e04783770092008c000802d0336033c26d849b038a03ac6148baf01a32e6c1bf899e819f008c08f811b008a03dc000802d033632bc66a81d71b7235b40458091012a2a0470680f1175d023e024819b011e034406780d51ada2eba06ac49b175d03460248023023e011407b802d0336010c51181d517f633540458091012a127426d84dd092e08fc0e28277056e111c5c880d116dd033e04780cf0092008c08f811b008a03dc000802d0336010c06a81d71b7235b40458091012a2a0470680f1966a2ecc0558285023e02ec07880c5026a103c5db4135919e0b3c0a240f181562d6c5388a4b153902ee08f80f71bca0a14021830f0a46007405d80c502ca19e42c784450269035614280f70336127426d84970936071407582770a9e035402f85230ee22cd40558ba700b6163c0608a70819f01240278ccf1842088c26e8249040e033a047c0490046047c08d8045000200b40cd804301e2127426d84dd092e07140e48c4904ee03dc19f819b043e07545fd808b01220254670823f056e111c0478135008e064210fc0eb050a153c06a805f0432299c5328303043d017e02f8bc1056e391210fc39114ae29445338a650a4a02ac1b24219872200fc02b816d018227dc0f9858e8393008c0cd802d009203c426d81c504ee03ac0718497093a046c0228001008607220a4c1491725072627c819b1bf6072402f82b7193a04fa0e4cbab14d205b401f805701822c145c98a950a9e0dd45cf8395127a184430985b90b5e3034053828518422cb2078c4f9033632bc29780f0832300fc4fb8b30826b016402b8a5481e3008c08f8cd5008a03dc024819b03ae383454080950122022c1428db9195e13e408d8001067e00b427086c709f603c40c88455088e0fec2078165039229a40608c0b0b6e170409a8b0505962dea0e4cdb901ee059401f83910392)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4299423f9aa61c620e9c851097e1cf20b9c01b001a070a060c0c102e5013e027814f829e15ec0b9c769097e23a2087c10f0541053e2bd80c18966132c3b740bd974603045d180bc81ab020c659404f809e0a1411f89b701aa09cc0c382b71a890356142804f047e26dc71484af02e60a94288829f030a37d414381d1093e03540a74173847e05cc28881d2850f0134196835882e70a1411f804f02e6024c0e9c0e904d905ce0b981d30aca38a4257853109460d541ad8467064e202420a830d050d05ce2b28e29095e129472b8549055623f407f8172829f38a4257835518be0c7c0a742b78a220a7a136c8490b0e1614265873a809f09b4139823f050a013c15b8511053e341c04184af083e0d541ad8389000214cc1078c3e856f08fc152c4af0a5509b613982a5030e12bc11f828504da013c14f42a5895e08fc142826d04e6013c14f81851be90a7e332844484e708fc1398d06850f14441cf4273895e30b407442139a0e03a671484af119a14ac3ec8272809f159471484af020e013c67f860115060ee41da82871bba31dc60b81d1192a05ec109804d16920d640748b8a853705cc0db8281006300c410742978af60a562c38746852715ec2c387470996215a142c5870509087e104821f04190a1e2a484a2850b20b470b42738a26025a136c511094d08fe11f84cb09862aca132c4351a8d013e0838e29095e18042a48cff1bba10ec21c81d3012e013c1ad42619b322332124c2631bd108fe2c18c3281c3095c48782c501c209ea0b5c3b702d508f611c8d9e847715ec3f882b90ea108e62bd8587106108de11b87df046e391c402423790260b6c2d287f0844308345e7821f8066071205ec0bd10fd086e10d821f06f60de44c3421f969e0dfc4c5406980d2241c1bc837f1209086e4c68b5d06fa2d4210cc13f1c8a38ec6af4215816201e205fc65908ed009601280be819b00940664027804a009a0b7c02502dd084e012823e840b009443e4201804a221a0f9c025091907260128cba838f009455541a1804a2bb20c8c0251c65063e01288d2831b00944df4173804a272a0b5c0251b25039e01280e682d300946bb4167804a2f2a0b2c0250a3505760128a7e82b70094710414f804a22ea0a4c0251919051e0128cee828b0094438413d804a371a09ac02517b504ce0128d8481fb009413040fb804a099207cc025191d03de01286c481e3009462340ed804a30ba075c0251799038601283e081bb00945e14097804a025a00ec0250039035601283b081a3009445140cf80f202c429740c59942369a060c4cb09661d2a05ec4bf0e9102ee1b18642813b0d7c2014099802e363a047c0db0f2a2552040cd6f09ed01ee03d86ad006630ea03ec8731b2e220a036c02518ad01a649d890280bf08bc032820480b313e431d4053896e2962024c3fb06d9011629f826c8087063450e40258da6009435c403f831a286a012c57b0d69008e011802511ce13344424025898212dc44140238e9e1d9c25a876c8023152c2a3854d095234847134005800a1d34269888109aa1d92002c005111638443ba4005898a134c263874e800715ec36e4001833600b40008ce700a202146658565010602040218003093e001412b8cdf056e153c454801105aa00b40288bf700a50046021802d0336000402880030102339c0428ccb093e001412b80270aca0adc24d8111077e120c6f74005833600044ad8c59005a0312001c043005a066c0008ce700a2020403680851996056c02280bf010e020c7298003152a0014224844d088a2eaa002c02d000201440018baf1ca62a5462c8b2d0086021466580810336339c0ad806d008a28a405f8497050a02640438083000a0e5c1ca8bab173e01645bd844705f6103c33d80c114d10016021802d000201440428ccb0102066c673815b00da01140018a291ca62a540b3895b1332015401f8023092e1594142809918b216a42c780570b9602f4534818f1292276c0a383e5023e0a5c03e4003808600b40008051010a332c040819b19ce056c036804512b631640478023050a0264729800512ba25bc4cf897d132e00fc0b384511c0e0d040e3861d0c3216e42d4800300210016021802d000201440428ccb0102066c673815b00da01144ad8c59011e008c729800514420d041bf89f51462009402a8451009214944fb852f0d790116016800112b6066c6738c5900a202146658565092e023c04380830102394c0218111053203fc08382b7003a111c007804480932814593811106fe164c4e34025800a00b4000895b0336339c62c8051010a332c021808102b6023c0128def1ad601240b4805f0a4a281414d8b1e809301b4016800100a2021466580430102066c673815b092e159404380831ca627d414c804880bf0014036802d0002256c0cd8ce718b201440428ccb008602040ad808f08a205a402f8a2105362dc202fc34106fe21ac20e887a804b01b4016800112b6066c6738c5900a202146658565008602040ad8497011e021c0418e530222047c05f8a2113ea0d04228816b026628b414b82b7088d001602a806d005a00044ad819b19ce3164028808519961594021808102b6125c0478023050a0264729803f01ee001454e8a7915220e44292834106fe00941d186690432186c0b98a450b422a240348293052e102c0a3805f024d) (ReplayFast.packedGroup 6 0xcc4243407d874601f21eec31911c1063622c83d2818700740c680c307b900c60188e1c87df059c27943ed879a08e21f4c01d06d606821f2c3191c290f8620d8ce487bf244c548834515290f5e40782550fd90f4e18c8cfd08e5057e0af82d487872c741e189c486ef0b3c3fb82f286670ddc484429b86660a6a1e7cb7d16e20d045bd43cb8172025a1e3c0951a1d0efe45888af0a0222da1aec8b106ba205a1dec46d09ed0eee5d7834d128d04ae0cb812a8763216c2c088f8869715ec6ce434386860d2c1d88b9886870d0c5d843b186822eb21d1c3a3076222b21dcc2871ab10ede3ea83f5076b168c3f082dd05be1f5a1d8c313062e225a1d1c315062e223a1d0c69503f61a921ccc57d0fd10e5e09e84f6872b0eac680436786ce13da1c8c3ef1c7a38bc21488ca871b256c141821100562f1a1c5c48109c50dde55a89a286930ddc1c58349069a2ca21c5c929068224921bbc37712550d961b2877287132dc449a834516f50d4637a857b0de505ae1a8816b00390e1e511852e86e70dcc5ab438594461b1a1c0c8ed0d8e138a1bec4f309ea0184036437989020f321bbcb2b167107c63a8857b0e9d079e240837683c724cc0f881e303ce24aa0f8c91d03e22b5a010c02112350dde6c8833880432b9c1a28ae2803f008400f895486eb00e401d8282861f0c3c5ac437395aa24ba1b2c75306c61d721aec1fb0f150ace18b8d5d19d500a60df80291829076602e820e826f18dc65580d70622329a014c029083a3422014ccc10b0e342409b841f0826106c2ab80030af60d746728d0d053220dc1d58363064e00a441883f506261652014c4df0a6600a44d08c4306e104de2c38cc31a12000c17c8365056606e42098dc50af604dc68c88ab10ba076467288371a1a0a5c11c81cd06c60fd457742b39986000c68482f906ca15ec2ab8d9b08260acc67287b119da07bc68682510c7a0eac2f485f10a8218b443187ab07910d9620f841306bb15ec672885719da20dc686853706320eac1b186450c9a34045f186171aaa1ca2062c3f50189091612288cd064b104c6cc430b99ca0fa442142f98836342217bc45b0d0904de351813684b70b543fb8e4481f3096c06e80f885cb06b46a5426b84d614e42b942cb826609ea15bc4ab09110a6e192813285270794589426d86c6197c31540bd8af620da011c0bd004505ee0cd817a81f3096c07c425d88761f6212dc463059509361c284f28323158c0c8421f8ac2165a109c2bf1acd081e280864882b701740ad42058446346a0bdc00b1b810436111810c82c7095c28341459b0605120a7c57b0531041604581628007000c66040e9840e0932001c2b705ee000c6f8841b04d9034631b83c71179000e0b2800301a2020c043827281a303442578c2d056d03462578c3900060a4c71484af009e03446d88d6b1a320acc1638311034e3424299852b01d203c40c0866705a615ec1858b430b3e0fa42d140d1820a000c17b8e2901a204de10281b903aa038c14040d185ee000c0278105029e38a4257801101a204dc30080970202144c14d8d1481a3004406881b1050235ec13d410580060bdc0278e29095e0414102800902f630e20f4c7db0fcd05ee6ba836519e60dcc65841058006013c163814f095e07a409b8105077203441ed800b02f603d41eb41e99c5212bc07880970a263454235821e83ab152c12d825d03a703dc64f4003895e000c17c85328307074c25984cb0e7d000e0018165883e342209dc18703060f6a09bc5631895000e0278e290526000c0b282f71ad60cbc19081331a3206d4172893903aa0b5409d8137088e084a0eac2f7052633cc714857b009e000c68c81b51ad61ab449c84af0a66075461a8c3f1012161c14b8c150532203c3c281fb120207a44ba43278e561d1c15c87ec86170c2c67241bf8b0e017e2bd87ec80070bdc25782931be233cc6b58d1906220cbc0d381bf03360d94027805f0e0e0d7415c80030af61df2001c0030af61e32001c00304a20c9a1aec57b0efd017e257835d06ea0ae42bd856b00be1b843db87bb0f7e14cc0328bd9045e23fc315405f914217bc2f885e10c5a017c37d8bd90dfd017e5a6889100be14ca1bac04f0af615b42b587f50dd22d343cc43658ac625b21aec57b0ada15ac36c8721169a1d621acc30906750d3e30a8380864f15ac193432d85860822193c0db07950c76057820c82a704bc0a9430f869e2d52186c0db12a90bde14b84d50471059668c81b51ad638a422f856305ee153c1dc8164861734145a68d2683ab30846e681d4860715ec2c287fa85fb0824106841f1a590bde257801085970c8c24142c987720b2a027c04f19810a3e21789b2809f0adc02784af051e159468c82d705ed0ade2bd8295097e331a14cc5871ad233b2147cd090836366c68482c9083a0adc02784af193235ac6d88c09009e12bc68c856512da00042b2896d0e120a3c14c81288593013c68482b71c5235ac68c803b05920064183816905dd0b2622f84af083a0b2217ccc431871052e4d48a7702962a9a17bc4af06b50bd66b684f285cb38a425780f70292120a171c50d12c90b6e0eb8d6d1af10b5e000896c8597159c6f642c98906251424242c39a5a0832053c0a702510ade2bd84bd0f950a7e22e863a850f161c43b40298d5a00a41ae42858af62172139ce29095e)) (q (ReplayFast.packedGroup 6 0x12dc27c8d11076238e4026871d0e22116c062436f800e1c5c68385810e8a06b41b74385800e1c5c1c680070e2e16041a58745035a0e121d6c5810e890dbe20d8ce50f5e1074103831906dd0e362c0834b099a1d121c2cd7119ca1ebc18b836f9a4a11ea1b3c70505761e0a185c0db0ead0c163c580db0db5098e1318dea849322e415841c387620acc12481c306950ace70788408493223446588f9038712d4159408b84be0b3a009c89f063222da003c249000e004c045847103860c1414d8cdf083a017a182c59b049311c41248dd9032332546df82291c6a064466542499a160922130c5510aa9092602782f91bb2337c02f81a70af6161c672883710860c646ae8d1680db104c130806c824f049c094415986160af4160871a8257092400e40d19ada333c297408b88e2022c6ec8e350f4632540828190809b041c3008941127e2a0467f813b03a210e40128097009a04aa045cdd91c6a069c1568bef01e6035c684804f0826022c0ac86ab01a10566660808b1a1237642098e35034e0ab45f780f301ae013c07080d1021f0564405408b9a12376471a81b1055a2fbc182808901160234082867903ae043a182cd091bb2330420982611c6a0ab45f7804f00da104c0d380f301ae03462b783050af60342182c62b0c9617fc60a406d882638d40d88bef01c603bc66f830500da196c17a83670542040c1f74367934e377c3ec40d181a220f4160875883df0b0438a41bf8122024c28e40b1845a12b2013c0970872324467a854d004d008e476802280e3006c681405d8412083c16b805d00e203ec0a283c70161060e683841d08e2341c0f781bf098613242658182837f330c014805f034e104c20d85870af60a5c0df8d0d19ca0c9c6c4831907ea11ec41886450c9e38e432885d910ba073469f82e2862b096416a83690fee006409f43059b92096412d417f882605fc70e854b001a0da202fc02f00be0a1a062c42f0759017e2bd80c5055a017c635871685630c641e440c5818a07be2c380bc82ff387416a82cf001205fc03b40df80ca1aba062c0c51c6a017a062cd7100be013c2bd80df0b0e33940f783190e8e06b4558405f852e017c15c81be80bf161c05e858700be0a5c265857b018a09a40d6825105620b1c56186a90bde192c23d83150472330c26e885c818b0a5c265857b00be155c01487b11986341c06288311c72217422c82fd07ae104c20d884707e620f217ec25917a2357c08e815f08a90316265841b018a20f20c1c5870052060c1828e390e610b966148c8706ad0b8e25b849085630ac417242d788da0d9a064c0c701910aae04182fc82db0d4c16b405782da015a103c2e306dd056e2ac8206816302c40ad410d821a0aaa1b4c4f707660db218dc31908f50286084867680d70284035402f82ca00ba185c73f057e1ea2171c70f0e650a6e14d82c1057a1a2214dc699057e1a2a017cd07083600ba0b7c3af02dd053e23084f705c61b1a017c02f00f63762017c02f029e0a562bd8587061500be661814f005e041c14a8a86829f01ec212814e852b2a0c724428983de1ec20a7cd0519ca053c67641618b0e1eb415f8160849b150c2a582a303aa03fc0d141ed8dd6077448b41d58a922d2a0d2c107150500be6cd802e829f036c24a88d90ae504ce30a8d34805f00a4099846106d200a461d802f08c20932099c029187600bc01ace1d006a083a017cd07083a00ba096c52f0183064c0cb8166805f01ec0148cd31982137c61d8d71115630245eb80c1052e0abc1638c3b1c3e0fa40178cd3070a11840f68dd117c204b2060ccc1005230ec060850d12ca16ca093ce2b0166049a03dc07b0d4633040a7854b03aa121c14d8a87034a0c8c09941a5829e095c03d86a30a96121c14d8cc103aa00a42428d190a9a151c2da81a504ea370c1c68c930a5215ec14a41a59a0e0a0c15684130af6330468c814f04ae361c21285730ce2189c03d86a30a96121c14d81a5026e34320d2c5871079053e13d814f058a00a20a7cd071876118403d84130499039e1db823680f7366c03d40cf98ea201c715407b9c6a01ea03cc07912d2033a060cc930a5e310c4b2407b818201ec6af8bd104b200a42308c3b19a60e14071811301de069409e840519260c24183831b0ad2057c1ed407b818201ec2108425005230ec18883290af6161c14b81bf1986339411c832707ae155c68c83f50ae6217433886750cde073431386550bea0a241e2853b092607a2060ce1f005101ee03d85870af600a414382971a4e06fc6618d07106e1e14060841b107a0c6434e86450c9a194430b8d3506be13d440584f90922217203dc5870af60bb40148297037e053c661807b19a63464725838510ba20c40e6897701ce0edc4bc40c18182132c26888ed11dd10962578cd30005039e07980e68833223c032878a882f2b6455c4295864e07b414a440d8b021de20efcad1155e077c48f423589be12220b4c23115e9032e0658234819b03340b441a38346052404581d6881720541b1881e84671b5c3a980650e090776375891b03ba249a065c0cb10ca032c1194407912e23441b188ea880b038c077801c88071fdc09f43fb8626265a10cc25905aa1fdc10c43f7906a21841b1884481d300cc07443f387560c64342423384661e0a0e9c0e3036a05240e9437d9c760df2099c54b0266) (ReplayFast.packedGroup 6 0x55c043836d06e2314c16382af09be366c0ae8c2902b10586177815f9a620db20aec9d31b3d055e01a812b09be304c24084d9058e0abc4e987ef111a1d3c417888505be246201acd9b1b8a30ec01a8dc5187634c44b2414988fa05240ab8019027e050c0418d2d1aa2056636385290419055e1b481da82930bbc6448d7306d9051e00382ae821b150c2a5810d1bc904ae68381298a5613bc1cd848308262592093c4df024e121c63a852e824f316429740af815e34b2084c885111a1404444410396422b840f2893681ff2e144c9899481ef0b542a584f681df16043f540bf817e297204cc099179d010e72c804281c31c8c39740d18826057c22a815705a9032666d838680db0ddc1128ce0804f1fdc6b14025887a0e445b44007804e00946518007020a032470f86a30d3e375434886b70daa1a9434a806d05ba05a2064c68d0d620b043664027804e0092036c3a10da1009e14d8384804b0324013802504ae0ab467d80d1031e117c5fa8135090a325c26d82b7007201b400e40d1804e009412b80c919f60ab46df80e1166d0326013802501871e8c71a40a7980e0832036c45f04ae06d447d4027804a337c0128027019203dc0de806d03a6330a050c76d0ee61174102406d855a009401380a101ee342c69d80ff00da013c053857b0b0e030a053cd3b090215ec068406d804a0ab40138d0b01fe03dc03680a11a76029c672406d804e009407b81b5055a028406481bd1a1603fc07181491a0e104c06b8915062233941cb80ef00d903fe06480f3004903de1c6802481df368468e81c31a4d033637c835d083225ea036c82f107620d437788410f060fdc03640c987d20092062c89307ce21b2061c83d0de220c46b483fb106d029e6d080c3014e2232061c34b014f3474693806507f502860dc8c6a804f001c1dc40259b36093401280cd000e03dc15680c50186041c05080a70192106c0e8848717ba06ec0c981971c1a009a064c32f0652120470e40c58aca136c3508aad08be35d4197816d03e603fc06481288187030c10382470e2e330c1268159004a033400380f7055a137c2998d750a560b6c209824309f20914077845501821c7422e80c48187001c07b8025019a0ab4194812b09be0422053c54303a900966cd81270206033400380f7055a009405384d90211029e083845f136e08fc2414025820e117c2b2842119d200940d980a7183e030c0a382011bbe0572093c007049a03dc081845f031a091c0848d6b09b21c5c20e841b040e07bc364876110161894209871d17c621bc0774103800e03dc1568103020e06944db82c90f2a049c0eb4103849a0634123810303de05642af871707ce1074209820701de0c4c147410982c215f438b41038836093207bc103032102866ba80f70912120c0dd80a081ef0cbc190810901ed09362bf83e2825735d40958489090636e40dd824c848f1c4c3de423f9812049a0f7c3f1109903be0778dd68257120c231812a82b305643e4885a82c305841fe41d7814e121a0ccc1d719a20214196414b9b720b3a099c14b175502862a48463014104ae24184890a8606ec09540a18ace03f4050801c82130424099820103ad052e4a18345172d011e51e8aa71352052c5ce80470331074623281b3090d072618e832c8267159c13140cd9bb20332077c739057a07ba068c299133903366cd80cc80db1d841898132804b346408382b7066201b459181d100490336066823f01de330a066c23f055a03342b38107039226dc0ea8cc31c920342066cd07047e0334661828d031a1ef420e841b040e091c426428d88aa23d42098249987e310c22342478e2e1d841f386251a0a0ec431883d508263442066c23f1a0e330c0cb81930f7a104406682ad083a39341038065048e310c5f08c67188a30d415084df022a0634199841b07ce2132123c41100ca06243de871711ea063420d884d075a0c4c12383a912a5091e3d7823112f908163ad87790ea61d74062877282f70814668817b03ad091607687c301d508fe003819083870bfc4a9419f86fe05520c8c7670f8a0aec42a418d8e1a043e3a787b3057620ba081c23f05820afc3d340ef8aca35ac26c8d1912da00ec6fe40d18592121c3ca8126819b0d9c3bd40b183360bd2036c323066203f2003c06d000e0a32036c36f08e206441b78d07000e0ab403680b117de038406b80e301de03cc635801b034e033448a8cc3021e1074065cce5182a092468e40b180da1594683836f04ae11c415683d702e638ec59b81c71a920a8c0cf81030162344c17840b18aca02c2036c36f19be341c12b8007055a0f5c0d380cb17de06c406b80f300da330c2098915083a070c068818d095e30d429581bf04b60bc41ad8111054106360c682471a3901b60368cc281970f5c0d3836f1a0e001c238817307de03bc079837d0196024404a841d0826070c19d84470489032e23880cb0a3a0e7420e81c3067609166d68454819711c406582450a5d0df62388e3b02e6104c20e81a11ca20df21f7c36f07d30ab45f741c3838633921ebc36f071b0ab4635418d916223cc0c6889a819712c4065424799ca2fe415940cb89c2032c123838c876f10343a2438d8a2a13ec5a0436f800e0dbc1c2c6910d360aec35b436f9a0a341c20f836f095e341c1c28717000e0ab46618581083a1d1429582070826))) (q (q (ReplayFast.packedGroup 6 0x17c209841b08aa008405b8045047214a4631812b036e0d546dd86bb154600540d0835b000600a4090800716d50116294833f1ca6012a010c41f083a017c20d84550a66008419f8e5306f2010619f83350799008620f841d00be14cc25781a70826106c11c88f5004215ec3aa87690eb236243af4021847223d420f841d00be14cc021804100420112020c41f083a017c00f8455016600b4090811b18e62fbc3ec8c5d02ce00a2010c41f083a017c299804308aa02bc209851f08920104051805503ca26040108b3e80ab115420e841f00be02bc224851f082601040518af312f200861c78020808324ac484894f123a027c10b804100aa0e3c1d38619055216a4488817519e22432022caf1167207944a54043893608ac6654027800e08ea010c3a70c3a167404d401f804e008400f8238804f115400f841f083a008402f8e530836009c22a841d083e008400f809900bd009e19a84810095008601381a7003e107c20d841d08aa0084238807d1a0a010c36186f7111e353c060889a8087341420d841d003e0084238807d004e069c20f806900860114158853b1a4a11e2022c873008a193c2f9827104de001c12887f2808b32fc47288b10a1622ba021c62b0c5e192c2f9833c8043341420d8027034e007c209841f083a010c010804519ca036c37b83130de501160108311004e007c20d8455008a21cc04cce530799011620e841b0826007c0108073062235ac0138099110a0114330841d10da1afc22a80c1111221d44464099883a106c209801f004201cc1888d6b004e115427c83130d862264022862f0cae18dc1a380c11136227c22e8559091d01ce4538895062621e2010c413004221142c088d48043106c013801f083e107422a802100d334a46724021834e104c20f8189008a18bc6f086f910e6223c0f78bf304e2205c2f885c702a20554097806308322f547298757009614a424084d9033205641a488d7004207940344045834e17cc0a38270808701f438088d1115a0eac06d83c90c5e17cc138826f000e09443fe4027803e104c20f841b083a11540c4802700fa010c38088970f8a234445683ab01b617144a98063041e1e3a021c455083a106c00f80271b3e01f420984f900861a6c38f87c10f6a133405d80c10f99010e22a841d0836107c00f80271b3e01f419a84130312051c02181ad15762b14563834d0242245a021c7570dae1d7406d83ab0b8a018c1078232807f010c01f4027883a106c4558d191ada007c209841f08aa13e40398529008a009c63c8c0915a60844033809903ba1c7a04cc0990eae1b5c119830c8133077403340618ea61ed40d48788804f13e422a841d0836107c209801f115634646b680730a52011461d848711ae152c67a83cd016630a40288211024200240a3802716ae086c06280cc808b06243d9810f0e9e21b4379887310f21e7c06d83ab1022026461d848700c2222422b836309d62b3c32e86610bda18a42e4819f00890266379886d03120c4463c895304221e1a039c4f90a66334c2448485062238b422b8cf5009624543d9886d0de621cc43c888901b609b41e4401f814e007c20e809908aa107c63c807300be052447a821102662b320a4c0a7003e115420f841d013231e40cb87d900e6017c20984f90a52318c0ec80f1018214441ad881d024204541ed814701422db456f81e11581029e22a841f083a026463c81970fb201cc02f8413083613e4053852918c60d6c0ec80f102420454060851107b620740a380a116d62afc0f08adc814f017c47a853304221aec2578b8b026605244b989c1156e08cc3d782310609007e20e8413013236ec22a841f18f2065c039841b014e017c28f844918c623d429986bb06a62e2c0998393122e007c56440a788aa107c20e809918f21f64039805f082613e40ec8211018214a4078851106b62074090811507b6051c0508b5915b6078455e409988aa065c20f841d00e6017c11a835706aa0b940a381210a5208440998abc80e7104c20e816b1b761f6422a816b02d2107c209841b083a112401d8073044e14a4117833f03122f840ff835b0002048408d811518b60f6c0a3806b000609cc2888099054224fc16c80a71356313c097815707ee1ebc4e641578602160430485c302ad02660a3803b05e615a404c81c5064205140a087d5130a347a035cb67139e2d84035899082d730f40b4c41f083a115447a81c90381007e00f803c82c3103c425415f869a2dea0abc703154a1f4a099c1330ed505263da87b90f8236243e2413382661d8c6d4877a82671d9c3b1878e80230054008816a825706e403d40fd9c6e0142033cacb15920d3448b406198763542023c4df0471009626f823c801f04ac033815706e239540308035037603f42a684df1b360524240800f1bb63664161400f8a9a0b440ff815f1922069c003800f004a0f3443c888d0f661bcc408813117d500964228869105e21042178132801f394c61480250522047c22a800f07222e344dc8046804b001c1508111001e11541f5802482bf08e41e68e530ffd0576446882f05ba20420abc12b09be12040438c1307da02161e68d9e80cf314c0af4035806a05841638157025600d46cd802900ce34b40ac406782560abc01a848109be366c5a180850106021c1b680191356090c11b806713a5055e09580350902) (ReplayFast.packedGroup 6 0x25c4012813f07be12e41c4834900ce0bec377403b88fa12046db806119c200a43ea83891b3d00466b58d1909b210ec20e80eb0a6602d41ad841b0076117c19b8c990e160bbc554801080b710e421d800f01e2016c40384d90a65016e21c843b01e2366c20e832c80430084044808d088e008427c852f09f234e427c8d9b001e016c0148dd50a561a8c20d807c80b71b3c36a85010da1008627c841d001e34f403b852b095e13641d88021003f007c04a40219a7a107404d8439087603c427c80771b36008429584d90762003c46080090a3e112427c8b55150a2d4c29183f700b602a410a898906f6226c36086f70a06062c1d2402189f234f403b852b09b20ec46288427083a003c053810900aa00b415983b1021201ec20d83bf00420f9c4d9863300e6189c09b40558a56314402a80b51826047c2fb812680ab10ec1628cb900aa044c03d80690501015600482c5024a09d40688054814f13e429582c70836026c6cd807c813713e469e8077083614ac26c83b118a2109c20e800f02120efc01682b307ce26cc1898d1c810b088c0bd407d80120b2408381a50f2a049c092407b98b20de203bcc51005e14ac240802f18b20fb2033c00f005200bc0048d9b088e106c70181070249018609a8446808f0b3c169826700ed002603080090902137c72983cd008e367a030c4530097000c29540378816209a00fc3b7000e029c15a81cd10c20fdc0ad40098012064c00f845300060bf429584df00f6269c6cf83cf15a6012a00fc00900f638d417e87d48013064c0ca800f08a6007c297841b083a104c04d8dc5001207641cf80f0801334146e281470a56137c2978d191c9a002406781210436018455e400997c2088c6378e4d1b8a346401b8117023a0b1c5e982e71a3e0edc08680cd0012036c03389d1035202ba01bc147006e33c41698019076d00de0a3823f006b086c68e401f88a6007a019c3bb176500b62ac855f119500661b9815d082d003e20e84611c3e0064278800f01de00cc0168037006a196c21b83ca806f11840078019001a13c470f836d19260304230800f01de00ec006801909e20db46498085005a00dc01988f508aa02e46cd8e1f00fa03b42bd823906920f7c25c838905f61bc2042c00f01de00ec00c802d11ea0212047c41b079a0022013c1ed076d003e00c88f5004e01440078325004e02ec2308003024d002643687870de601944398009011e1eca013c01911ea009c11e40358032387c0964027803214bc20d8413003223d41e68dbb077a0cda00cce550175003e2d98413001e11841d9836d1caa33e2007c41f004e118427885b3001e104c1b6800d18a633e403a8158801f1a1c2d9800f004e14cc06484130cda00d2004c00900323224697406d8db61b9c38186df0dae15e433f88a0801f003c230825f0f2e24c41b4400f8d8e1184062850f0a1a373c03682650ace121c05880271c3e16cc5ef810b0a9e025c5fb800e80db118406284871b9e02c401382ed082600d427b402788c216cc01384df0a56327c2098dba804f02dc07781b90b660d7c6e784610162387c09a841f1a7604a4240841b00da394c12e84550826050421380270faa039c07083b505c207a42bd895115d20ffc0e687f8804f0bb40dc8d3b079e0d44729828b023e0bac0138095102221cc166887880db02dc07784611c3e04d42d982ed0252120403680e1071207c2036c41f016e03bc0dc8d3b08c2387c09a8dcf016216cc176812909023954278841b01ea09e4209836d0032050c096810301ce01b2081c10307120a2c61b8ce5105e1e1c11883c281eb0bb40f180e7071203d4013882f056a1fba07acadb052624b2077c461090e0316209814e81771184209814f090502de209841f08c20c52059cd4d113d02be3c0879305ba1e0a04ac0071b55021e0498087012a0234075824a814f200c15a88688147060c0b8409f89ba0d6a04dc41d083e017a04ccadb03fa2d6a03ec18102c2059c649406d89760b82020c0dd01e900fe13b897080430f9c5274003800600fc0108d9e807f00fc0208043055a00fc001801f0826107c20d841d09f214cc47a84af09ba1f64162807d00da356203ec25905aa01f409f406d8faa0ec422c806d10061de410f882a80db116407785810e8a087c406406b8ac215644014043807e007c20f841b083a1154021806b00d901f635d835680db23d40e4827b04fa00dc0b98dae80d700fc00f806b06ea0d5a035c01f04ae010c2998a230a8e09642a688f5007e000c20f845505da1f54035866b03d60eda035c41d0391010e01f80418a520d6a01fc003003e115408d8121022a2fbc13e8dc90c820bb43ea803f0565008600f841b083a115419f80210082394c08d81210505008619f8003003e11540108043016638ac09089b08087010c034c25904ae0bb402ac7d500972df40af8934808709ec08e82808043007c19f841b08aa394c0dc81bd0042012a001c01f083e106c20e845500be000c19f8e530082012c09581bd067e00860f383cc8007000c2998055083e107402f801f0086008420d8dbf0529015620f8183047223d4143404584b20dda001c0030471005612c806c800702dc2948455083a107c02f80af003e104c20d844918c607fc09581b706aa1aec5518dbb002a06841ad80030052048408d800700d5008600f841f083a)) (q (ReplayFast.packedGroup 6 0xa9200dc0090826107c10c40178ef206ac478400b80123302003c57b0b0e1614427804f000e002c2c38261005e15ca005ccc10012161c2bd8857001626dc41e83f5020e08e420f801710ba1164061801a801726dc2c3804f000e15ec2b9855310ba330400488570016159c004800104ae13746d2841d18be0d6200dcd071986107c2c3800910ae341414482130e8d005e0048601083a36941838aa300bd002e6828d23006900060008d9f0472000616280070016274c635800b04ae000400b8bef022235241a184e30012139200bc03f18d600046df80d504ae001c13e811101e62e345ab400b80160b1412b8017022209f200bc007058a0dca005c257000e0b1400b85650016006c5fb803f04f60e2c187401b858a0a8400b856504ae001c13d838b00020c3a005c0170aca0b1412b800b0036052c150401b802e15941628bd1071600dc003829d0132006c01f8e2d0a66126200dc2c5000e0c3a005c01b0015005e162825703ee0a9c082801717a20c240cd81c6802f07dc1628257054e08a40828bf7180200fc09180f3007219f40718309066e009c06e801d01f2153c00f802b09c9002e00b800b19460b1466f8be91b9200b419c4021852e0eda00accc3028e008415c82b5055a341c20d883b002a09640688dc8802b008415a82b91a0e0054021880d000e1f5420f86ef059a0152021c41301a5005601082b9002a341c20f82b5101a001c3ea82ed0dde21a4156841b0826097441d8d0d028204c41668427008615d453140159ae2051c015802105720ad442a882f10760c5c2668007055a015c68384131a1a0eac02d82591b92005406b8d8d10c1016e41d83ab10aa20bc18b88690aba0bb43ea880d04aa0bdc430841d066a00ce0198b7480af00ac01082b9056a2154417883b0f063654322864d0bfa171c6838021056a0ae43c1814710d20ab420f86ef00ae203412c8dc9083a035c41a82d500ca054a02bc021183204c402ac4131a1900ae0048d0680430254010802b000e0024181402b812a05940154021812a0b04003839900410146185871e808f0c6465287288083080c4b5403f982603f201bc3b10b0e0a141d84035809e001c2b9826b0a6a11d2014c2210411004621083af084600dc64d841515fa004401f802918ba01040b781d1006200d47114041808e01c4108803580820b92014c3af11fa10842118e1b006e326c20a8011007e2bf44db8357023e00a40a38034807f23041ab811107b500461d7803715fa105464d88fd0846108401f8cc300220714018403f803600fa01bc3af11fa108c21089b7063e00dc20a803f00a20f6c4258a8309ed01460808cf1003a04f407b821c807f11bc1b44037875e108c210803711fa387201bc03f063e0ebc47e81451c520c7c1d788fd006e2f3c052801c806f108c01b810101ca379c31c83da806f158c21084151afa26dc01f8e29063e0cac18883af11fa00740d8802907621f540a382c71a0a2d141b2840707ee02fc01b403f807e04ec2118421136e19b465c820a807f04ec4db803f08361054028403f875e0f6c1ec854702020c7c1d788fd084626dc20a82ed197a00fc00e4051878e110a023c46311b501060568356807f06742018bd480770c646ae82b08067139c271850b070100be6b88294805b0104165402b800e028a013c45f03450096063803e8047154c0164021800e0c9a00fc54d11f500661168e4e800b008c002401586ee143c727401188c237e2004c4130011003e60a8d1d06c63432004c00f00121152007c0150032003c26c81bf0a5e005400c800909b2003c0df8185030202440088021083a230403b83b10142106c0bd8a9d175e2bac5388a310a4602a40e581cd00ad0066008801509b2137c0108427083a003c6cc807f004a01dc20d891500322ebc5d98033068238ac5cd401987622224436829f10f100560088e290032005420e800f0012020c0498181030e061420f8533187234646b58db101d20b4c013841b0aca007c0b6809e804f051c01482c70faa0bac68f401f982630240924015801e0044124801f09b20052012c07f0a5d007e00882490a6500666cc80ea802b14bc0df807e802310740078e2900b6004421c8c39095e00946e580770762007c0158021001e1074714805b002200946e5843b087230e46cd807900ee005400c84871362152c541811305010066012800f1c52016c20d841d004210ec21c80111872366c03c8dcb00ee0ec421380270056005426f8bd7003208944d589a68033003c20d841d1b9610e461c808509be10ec02383b703be00646d9805506950056460848108fa018465c80150faa347407f8b768057109c010843b087238a402d800f083a004461c8d9b00f200946e580770762009c20d84df028e3414015848108fa023a015c00f083a0ec46e580850056011c1128cb9059226aa015c3b703be36cc60a85811b421174276880c804f366c26f8009016a304c093805118ce0694718854b150600ac0134025883a003c714805b002210e461c8d9b00f2137c21d8021084e002429788071b6e00946098e2b00a200bc24381a51c6200ac1d8854b1506009e035813f1a2604643ea827f051601b2012c52f001e38a402d8011087214741158025005e009a012c439083a003c714805b002214bc6db8c391b3601e426f843b0012120420d803b1912) (q (ReplayFast.packedGroup 6 0x18bc1dc85f3000a206c0038d9b011a00cc01640059a0e00241dc8a5d00410006006800319ca018466b800500d600040428d070752156c00483b900161894129845908b60062005cd07000202140058d5a800b33940038029004e0ea4033800319ae003468380090772366c0d780771a4a00141e4400d99ca341c00483b9063200e2001c00d000e341c6728d0b00fe000c2c0881b001e305402a8d0b00fe0d8c683800907720c6400080850752107c693813111c2355c023400f9a0e00241dc8001000e015420f80151a4e38e4405813100fa0272001c00d19ca342c03f8d0700120ee40008085000e01840358003182a015420f80151a4e38e44058131011e0272001c009077201542178002801b342c0108d9b00560ee4672800d00d2019c0278001010a341c00d83a90356019418c806b002230540078014802307ec020400f901638e41af834f004500362c08d9b004217e421880b300ca306c03082310b1a017c00483b9002e004c06f85e30bbe14ec22c845b0002021431483c5006e305471c802e8017036c01e4007807e330c0038ce1001a04bc00f83b9001630546618d9b1ae2003c685800100e6339403f82b117ca22fa007c0770b0200d2006ccc3000e0b4a005ccc3000e360c00f8d9b0016022c0408df3059e0b4c286854d0a8e099c012800d001e05dc0be801d00220b5c5f68d7e802301c4024400f9be614346c1816701e20044106400d8a1a082402e820f0486003400740259986001c04582cf1b36009402e8030804b35c4012400d80ea00340244011859e099c1698081010601bc705801101f500d60198c1a8003000401d8d068053007c00083b8804733940478035078900566cd8037005200fc022801500420c641d58459096e014c1e986451a4e000404280d717c604c4011840107ca10bc127825504fa0b1402d403f80aa341a01ec3a9079100ee00483b88067015c06d8430803b04e4686401186d63432007c4091a19002e0038ce080070eac22d8599003a18ea000ccc31a0e000460a8d2b1a1a342c03f800f07c2000c0088cbf0c9a116c6a1862d1a0e3784005814d1ab500060018d0708260002001cd07000608f418b83e08003000400acd7119c9000668680111a0e0004682804d002900a640d806a802b34946f0800588f218bc29e8d3280030f04683800308e20004010800511da00dc2718961083a0cd457281cd00a100466838003047a11c40d380110052023420d841f083a01ec19a817f002a3414000800500f20bb40194011834e00a4008808c802b06b401040119a0e104c20d8ce5000608f418b8c150042133420e807f001e083c0318d408007341c66184710826343420d8ce50756107403f8003006e23b426e8355182a012c62f833b08b6109c02c8e088007330c20d8ce50022104c6868043083a01fc18c80210076005419f83d1096e014c32785d9007a109c00184550a5e08bc0fa81cd007e014670089ae807b008418c80530c9e17643228be3096e36241d580150892147c636840106c2107c69380d9029a01b41c1860d007a18740fc80ab074d00ee67283ab083a339403f8089007638e425b80368087330c2098d0d00223414028841d083633941d5804280a3106c672804d81b6356a021cce500fe0c64692808908f238e422c80368023330c008808d005306ac01040119a0e104c6868043005219140d3801103b233941d58021035a341402684dd006e116402880610ab21504127828101ae0f4c01c40519a0e069c0ec804d09ba00dc01081ad1a0a00542098d0d002233941d580290c9e182c326862d0c8a19442c080510a5e13e41718e3500b501460ec822f00a2107422a807f03120ac418080d71abe0a0c162807880a310ec21c80f0809b012c299843b048603aa021cd07095e11c4021402988e2330c01484af1a0e010e025843b087209cc04681ab002e160402140299ae233946618029008b341c01cc41d00fd00a66da8537003300dc4768c1480170eac1ee40079a0e001c005841f0032002420982090052096c6898cd9121e0112014c54d0a8e0964014400b800e10741554007800e061c3ec40078486104c20f801900160bcc4b38097009a104c686841f083a00241dc841b012a00e40038d04807312bc0438454801705e401c8cb90122002c683841f08263414026c2e9121d002e0bc80390482024468382690012107420f841308360ee42298d0d009612bc04a8007982a024c00381ad009a002c0288394812b104c20f841d001226ac66c817e812730546938ce51ac201fa01cc0391a0d02460bc89a68073114c001852e800f001c01c4017800e005a007c007001d01460038050811f001c3cd4013800e004a046c0071b41022600380ca810b001c159407f800e347203ec007167901ee00383a280f3001c3ea4077800e1eba039c007114901b600383f880d7001c4064069800e20d2033c0070f050186003886880bf001c471405b800e200a02bc0070fa5013e00386ee809b001c3a94043800e1d12005c757000f341c005828705f2001c684841f0305001e672804f000e19c43238043034e0c6c2c38d0b0179010e685816500bd00fe1628001192a00fc082804c807f0b146df87a302c632545e881cf180100e636586de806b0c4c11e402f87ce08f2016c1af04e1009e3d08840803f00ac661401d89f2) (ReplayFast.packedGroup 0 0x1a0e106c6618001001a000c6828d0719ca160400580090e2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18994 : (runProg 6 (evenMask 217) (s18994,get4 s18994 0) p18994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h35 h64 h76 h84 h85 h96 h99 h104 h108 h110 h118 h124 h127
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s18994 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5506 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,(R (R Z7233 u85 85) u104 104),Z1079,Z1079⟩,(R (R Z2318 u46 46) u61 61),Z3595⟩,⟨⟨(R u71 Z318 71),Z5695,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7443,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2602,Z3881⟩,⟨⟨(R u76 Z523 76),(R Z6719 u85 85),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1627 u30 30),(R (R (R Z7653 u35 35) u85 85) u99 99),(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2836,(R Z5045 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z6988 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7780 u35 35) u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 (R u62 Z3268 62) 64),(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R (R Z7265 u35 35) u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 (R u110 Z2391 110) 126),Z3694⟩,⟨⟨(R u7 Z338 7),Z5754,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z7480 u104 104),Z1388,Z1388⟩,Z2657,(R Z4368 u127 127)⟩,⟨⟨(R u76 Z589 76),Z6829,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1741,(R Z7701 u108 108),Z1741,Z1741⟩,Z2884,(R (R Z5087 u84 84) u127 127)⟩,⟨⟨(R u65 Z851 65),Z7025,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2052,(R (R (R Z7819 u35 35) u99 99) u108 108),Z2052,Z2052⟩,Z3373,(R Z5343 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5623 u96 96) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1212,Z7291,Z1212,Z1212⟩,(R Z2450 u127 127),Z3757⟩,⟨⟨(R u1 Z398 1),(R Z5800 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1412,Z7528,Z1412,Z1412⟩,Z2676,(R Z4545 u124 124)⟩,⟨⟨Z649,(R (R (R Z6865 u35 35) u99 99) u108 108),Z649,Z649⟩,⟨Z1829,Z7732,Z1829,Z1829⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5123 u84 84) u96 96)⟩,⟨⟨(R Z912 u84 84),(R Z7091 u108 108),(R Z912 u84 84),(R Z912 u84 84)⟩,Z2136,Z3443,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5648 u96 96) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R Z7366 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2538 121),Z3809⟩,⟨⟨(R u76 Z467 76),(R Z5851 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1566,(R Z7601 u108 108),Z1566,Z1566⟩,(R (R Z2714 u84 84) u124 124),(R Z4951 u127 127)⟩,⟨⟨(R u110 Z693 110),(R Z6912 u104 104),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1873,Z7757,Z1873,Z1873⟩,(R u57 Z3033 57),(R (R Z5176 u84 84) u124 124)⟩,⟨⟨Z974,(R (R Z7157 u35 35) u99 99),Z974,Z974⟩,(R (R Z2240 u99 99) u108 108),Z3531,(R Z5433 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5514 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z7244 u108 108),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,(R u110 Z2330 110),Z3615⟩,⟨⟨(R u71 Z324 71),(R Z5703 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1363,(R (R Z7454 u35 35) u99 99),Z1363,Z1363⟩,(R (R Z2612 u118 118) u122 122),(R Z4128 u84 84)⟩,⟨⟨Z535,(R Z6727 u108 108),Z535,Z535⟩,⟨(R u65 Z1695 65),(R (R (R Z7671 u35 35) u85 85) u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2850,(R Z5073 u84 84)⟩,⟨⟨Z758,(R (R Z6994 u35 35) u99 99),Z758,Z758⟩,⟨(R u110 Z1968 110),(R Z7788 u104 104),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u64 (R u62 Z3278 62) 64),(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5585 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z7273 u35 35) u99 99) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2402,Z3710⟩,⟨⟨(R u7 Z343 7),Z5771,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z7491,Z1392,Z1392⟩,(R Z2663 u99 99),(R Z4428 u96 96)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z6834 u104 104),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1750,(R Z7707 u104 104),Z1750,Z1750⟩,Z2911,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨Z875,(R Z7031 u108 108),Z875,Z875⟩,⟨(R u57 Z2086 57),(R (R (R (R Z7823 u35 35) u99 99) u104 104) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382,(R Z5347 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5632 u96 96),Z141,Z141⟩,⟨(R Z1231 u84 84),Z7304,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2454,Z3778⟩,⟨⟨(R u65 Z422 65),(R Z5815 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R (R Z7547 u35 35) u99 99) u104 104),Z1447,Z1447⟩,Z2680,(R Z4668 u124 124)⟩,⟨⟨Z653,(R Z6869 u104 104),Z653,Z653⟩,⟨Z1833,(R Z7737 u108 108),Z1833,Z1833⟩,(R u121 Z2961 121),(R Z5132 u84 84)⟩,⟨⟨Z917,(R Z7123 u104 104),Z917,Z917⟩,(R (R Z2161 u46 46) u58 58),Z3458,(R Z5410 u124 124)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5652 u96 96) u124 124) u127 127),Z269,Z269⟩,⟨Z1288,(R (R (R Z7378 u35 35) u99 99) u104 104),Z1288,Z1288⟩,(R u121 Z2547 121),Z3830⟩,⟨⟨(R u76 Z477 76),(R Z5856 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1591,(R (R (R Z7614 u35 35) u99 99) u108 108),Z1591,Z1591⟩,Z2735,(R Z4965 u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z6927 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1905,(R Z7763 u108 108),Z1905,Z1905⟩,(R (R Z3069 u124 124) u127 127),(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z980,(R (R Z7181 u35 35) u99 99),Z980,Z980⟩,Z2245,Z3563,(R Z5440 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5530 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7252 u104 104),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2347 u125 125),Z3665⟩,⟨⟨(R u71 Z330 71),(R Z5716 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R (R Z7461 u35 35) u99 99),Z1370,Z1370⟩,Z2635,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u76 Z574 76),(R Z6775 u108 108),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1712,(R (R Z7680 u85 85) u104 104),Z1712,Z1712⟩,Z2857,(R Z5078 u84 84)⟩,⟨⟨(R Z783 u12 12),Z6999,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1987 7),Z7795,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5597 u96 96) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,(R (R Z7277 u35 35) u99 99),Z1193,Z1193⟩,Z2417,Z3716⟩,⟨⟨(R u71 Z363 71),(R Z5784 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1396,Z7512,Z1396,Z1396⟩,Z2667,(R Z4448 u96 96)⟩,⟨⟨Z609,Z6842,Z609,Z609⟩,⟨Z1757,(R (R Z7715 u35 35) u99 99),Z1757,Z1757⟩,(R (R Z2929 u104 104) u128 128),(R (R Z5115 u84 84) u96 96)⟩,⟨⟨Z895,Z7059,Z895,Z895⟩,⟨(R u121 Z2117 121),(R (R (R Z7828 u35 35) u99 99) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5638 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1239 57),(R (R (R Z7336 u35 35) u85 85) u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2472,Z3784⟩,⟨⟨(R u65 Z430 65),(R Z5826 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7577 u85 85),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2684,(R Z4716 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6879 u108 108),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1838,(R Z7743 u104 104),Z1838,Z1838⟩,(R u57 Z3019 57),(R (R Z5137 u84 84) u127 127)⟩,⟨⟨Z958,(R (R Z7138 u35 35) u99 99),Z958,Z958⟩,Z2189,Z3472,(R Z5416 u127 127)⟩⟩,⟨⟨⟨Z292,Z5665,Z292,Z292⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z7382 u35 35) u99 99),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2560,Z3859⟩,⟨⟨(R u76 Z481 76),(R (R Z5862 u124 124) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z7623 u104 104) u108 108),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6942 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1921,(R (R Z7769 u35 35) u99 99),Z1921,Z1921⟩,Z3091,(R Z5187 u84 84)⟩,⟨⟨Z987,Z7191,Z987,Z987⟩,Z2253,Z3569,(R Z5453 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5550 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z7260 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u110 Z2384 110) 126),Z3689⟩,⟨⟨Z334,(R Z5745 u124 124),Z334,Z334⟩,⟨Z1381,(R (R Z7471 u35 35) u99 99),Z1381,Z1381⟩,Z2644,(R Z4264 u96 96)⟩,⟨⟨(R u76 Z580 76),Z6808,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1729,(R Z7693 u108 108),Z1729,Z1729⟩,(R Z2875 u127 127),(R Z5082 u84 84)⟩,⟨⟨(R Z808 u96 96),(R (R (R Z7017 u35 35) u99 99) u104 104),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u71 Z2018 71),(R (R Z7801 u35 35) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3341,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5614 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z7285 u104 104),Z1203,Z1203⟩,Z2432,Z3737⟩,⟨⟨(R Z386 u104 104),Z5793,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1403,Z7522,Z1403,Z1403⟩,Z2671,(R (R Z4466 u96 96) u127 127)⟩,⟨⟨Z641,(R (R Z6856 u35 35) u99 99),Z641,Z641⟩,⟨Z1762,(R (R Z7723 u104 104) u108 108),Z1762,Z1762⟩,(R u57 Z2941 57),(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z908,Z7073,Z908,Z908⟩,⟨(R u121 Z2125 121),(R (R Z7832 u35 35) u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3425,(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5644 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),Z7353,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2509 57),Z3795⟩,⟨⟨Z458,Z5844,Z458,Z458⟩,⟨Z1553,Z7588,Z1553,Z1553⟩,Z2693,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z680,Z6902,Z680,Z680⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z7752 u35 35) u99 99),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u57 Z3029 57),(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R Z967 u84 84),(R (R Z7145 u35 35) u99 99),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2236 u99 99) u108 108),Z3515,Z5424⟩⟩,⟨⟨⟨Z297,(R Z5685 u124 124),Z297,Z297⟩,⟨Z1328,(R (R Z7437 u35 35) u99 99),Z1328,Z1328⟩,(R (R Z2585 u54 54) u58 58),Z3866⟩,⟨⟨(R Z514 u12 12),(R (R Z5868 u124 124) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u64 Z1613 64),(R (R Z7639 u85 85) u108 108),(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2825,(R Z5019 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z6967 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1925,(R (R Z7776 u35 35) u99 99),Z1925,Z1925⟩,(R Z3237 u61 61),(R (R (R Z5192 u84 84) u124 124) u127 127)⟩,⟨⟨Z996,(R Z7198 u108 108),Z996,Z996⟩,(R Z2267 u12 12),Z3579,(R Z5487 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5508 u124 124) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7239,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2320 u46 46) u61 61),Z3609⟩,⟨⟨(R u71 Z320 71),(R Z5696 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7444,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2607 u118 118) u122 122),(R Z3922 u96 96)⟩,⟨⟨(R u76 Z525 76),Z6723,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z7660 u35 35) u85 85) u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2838,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u71 Z748 71),Z6991,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7781 u35 35) u99 99),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z5245 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5580 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),Z7266,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 (R u110 Z2393 110) 126),Z3696⟩,⟨⟨(R u7 Z340 7),Z5758,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z7481 u104 104),Z1389,Z1389⟩,(R Z2660 u99 99),(R Z4372 u96 96)⟩,⟨⟨(R u76 Z593 76),Z6830,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1744,Z7702,Z1744,Z1744⟩,Z2885,(R Z5088 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z7027 u104 104) u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2053,(R (R Z7820 u35 35) u99 99),Z2053,Z2053⟩,Z3375,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5624 u96 96) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1224,Z7298,Z1224,Z1224⟩,(R Z2451 u127 127),Z3763⟩,⟨⟨(R u65 Z415 65),Z5808,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u12 12),Z7529,(R Z1419 u12 12),(R Z1419 u12 12)⟩,Z2677,(R Z4548 u124 124)⟩,⟨⟨Z650,(R (R Z6866 u35 35) u99 99),Z650,Z650⟩,⟨Z1830,(R (R Z7734 u35 35) u99 99),Z1830,Z1830⟩,(R u121 Z2955 121),(R (R Z5124 u84 84) u96 96)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z7111 u35 35) u85 85) u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2151,Z3452,(R Z5401 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5649 u96 96) u127 127),Z247,Z247⟩,⟨(R u121 Z1277 121),Z7369,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨(R u76 Z469 76),(R (R Z5852 u124 124) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1574,(R (R Z7605 u35 35) u99 99),Z1574,Z1574⟩,(R (R Z2716 u84 84) u124 124),Z4952⟩,⟨⟨(R Z699 u94 94),(R Z6920 u85 85),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1879,(R (R Z7759 u104 104) u108 108),Z1879,Z1879⟩,(R u121 Z3058 121),(R Z5178 u84 84)⟩,⟨⟨Z975,(R (R Z7163 u104 104) u108 108),Z975,Z975⟩,(R Z2241 u99 99),Z3534,(R Z5436 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5516 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1125 u85 85) u118 118),Z7245,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,Z2332,Z3619⟩,⟨⟨(R u71 Z325 71),(R Z5705 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1364,(R Z7456 u104 104),Z1364,Z1364⟩,Z2613,(R (R Z4140 u84 84) u96 96)⟩,⟨⟨Z538,(R Z6744 u108 108),Z538,Z538⟩,⟨(R u65 Z1703 65),(R (R (R Z7672 u35 35) u85 85) u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2852,(R (R Z5075 u84 84) u96 96)⟩,⟨⟨Z761,Z6995,Z761,Z761⟩,⟨Z1977,(R Z7789 u104 104),Z1977,Z1977⟩,(R u64 (R u62 Z3279 62) 64),(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5586 u124 124) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z7274 u35 35) u99 99) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2404,Z3712⟩,⟨⟨(R u7 Z344 7),(R Z5772 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z7492,Z1393,Z1393⟩,(R Z2664 u99 99),(R Z4432 u96 96)⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z6835 u108 108),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1752,(R Z7708 u108 108),Z1752,Z1752⟩,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z877,Z7036,Z877,Z877⟩,⟨(R u57 Z2089 57),(R (R (R Z7824 u35 35) u99 99) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386,(R Z5348 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5635 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),Z7306,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2459,Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z5816 u124 124) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R (R Z7548 u35 35) u99 99) u108 108),Z1461,Z1461⟩,Z2681,(R Z4672 u127 127)⟩,⟨⟨Z654,(R (R Z6874 u104 104) u108 108),Z654,Z654⟩,⟨Z1835,Z7740,Z1835,Z1835⟩,(R u121 Z2962 121),(R Z5133 u84 84)⟩,⟨⟨Z924,Z7128,Z924,Z924⟩,(R (R Z2162 u46 46) u58 58),Z3469,(R Z5413 u124 124)⟩⟩,⟨⟨⟨Z270,Z5660,Z270,Z270⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z7379 u35 35) u99 99) u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2548 121),Z3833⟩,⟨⟨(R u76 Z478 76),(R Z5858 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1600 u96 96),(R (R Z7617 u35 35) u99 99),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2740 u54 54) u61 61),(R Z4966 u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z6928 u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1914,(R Z7764 u108 108),Z1914,Z1914⟩,(R u64 Z3088 64),(R Z5184 u84 84)⟩,⟨⟨Z981,(R Z7183 u104 104),Z981,Z981⟩,Z2247,Z3564,(R (R Z5441 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5531 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z7253 u108 108),Z1129,Z1129⟩,(R u126 (R u110 Z2377 110) 126),Z3670⟩,⟨⟨(R u71 Z331 71),(R Z5723 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R Z7463 u104 104),Z1372,Z1372⟩,(R Z2637 u35 35),Z4212⟩,⟨⟨(R u76 Z575 76),(R (R Z6786 u35 35) u99 99),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1723,Z7688,Z1723,Z1723⟩,Z2858,(R Z5079 u84 84)⟩,⟨⟨(R u76 Z791 76),Z7003,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1992 7),(R (R (R Z7798 u35 35) u99 99) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3328,(R (R Z5312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5605 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1195,(R Z7278 u104 104),Z1195,Z1195⟩,Z2423,Z3718⟩,⟨⟨(R u71 Z365 71),(R Z5786 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1398,Z7513,Z1398,Z1398⟩,Z2668,(R Z4459 u96 96)⟩,⟨⟨Z620,(R Z6844 u108 108),Z620,Z620⟩,⟨Z1758,(R (R Z7716 u35 35) u99 99),Z1758,Z1758⟩,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R Z5116 u84 84) u96 96)⟩,⟨⟨Z897,(R (R Z7061 u35 35) u99 99),Z897,Z897⟩,⟨(R u121 Z2119 121),(R (R (R Z7829 u35 35) u99 99) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3415,(R Z5361 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5640 u96 96),Z194,Z194⟩,⟨(R u57 Z1242 57),(R (R Z7339 u85 85) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u110 Z2484 110),Z3787⟩,⟨⟨(R u65 Z431 65),(R Z5836 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z7578,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,Z2685,(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6892,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1860,(R (R Z7748 u35 35) u99 99),Z1860,Z1860⟩,(R u57 Z3020 57),(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z961,Z7139,Z961,Z961⟩,Z2196,Z3473,(R (R Z5417 u124 124) u127 127)⟩⟩,⟨⟨⟨Z294,(R Z5670 u124 124),Z294,Z294⟩,⟨Z1316,(R (R Z7388 u104 104) u108 108),Z1316,Z1316⟩,(R (R Z2581 u54 54) u58 58),Z3861⟩,⟨⟨(R u76 Z482 76),(R Z5864 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7627 u108 108),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z5000 u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z6955 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1922,(R Z7771 u104 104),Z1922,Z1922⟩,(R Z3095 u58 58),(R (R Z5188 u84 84) u124 124)⟩,⟨⟨Z988,Z7193,Z988,Z988⟩,Z2254,Z3570,(R Z5471 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5556,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z7261 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 (R u110 Z2386 110) 126),Z3690⟩,⟨⟨(R u7 Z335 7),(R Z5748 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R (R Z7472 u35 35) u99 99),Z1384,Z1384⟩,Z2646,(R Z4308 u124 124)⟩,⟨⟨(R u76 Z583 76),(R (R Z6811 u35 35) u99 99),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1730,Z7696,Z1730,Z1730⟩,(R Z2876 u127 127),(R Z5083 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7018 u35 35) u99 99) u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),(R (R Z7802 u35 35) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351,(R Z5340 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5615 u96 96) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,(R Z7286 u104 104),Z1205,Z1205⟩,Z2434,Z3738⟩,⟨⟨Z387,(R Z5794 u124 124),Z387,Z387⟩,⟨Z1405,Z7523,Z1405,Z1405⟩,Z2673,(R (R Z4468 u96 96) u127 127)⟩,⟨⟨Z644,Z6857,Z644,Z644⟩,⟨Z1763,(R Z7724 u104 104),Z1763,Z1763⟩,(R u57 Z2945 57),(R (R Z5120 u84 84) u96 96)⟩,⟨⟨Z909,(R (R Z7075 u35 35) u99 99),Z909,Z909⟩,⟨(R u121 Z2126 121),(R (R Z7833 u104 104) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5645 u96 96) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R Z7358 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2512 57),Z3801⟩,⟨⟨Z459,(R Z5846 u127 127),Z459,Z459⟩,⟨Z1554,(R (R Z7590 u35 35) u99 99),Z1554,Z1554⟩,Z2695,(R Z4935 u124 124)⟩,⟨⟨(R u110 Z682 110),Z6909,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R Z7753 u35 35) u99 99),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,(R u57 Z3030 57),(R (R Z5163 u84 84) u124 124)⟩,⟨⟨(R Z968 u84 84),(R (R (R Z7153 u35 35) u99 99) u104 104),(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R Z2237 u99 99) u108 108),Z3524,Z5426⟩⟩,⟨⟨⟨Z298,Z5690,Z298,Z298⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7439 u104 104),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R (R Z2586 u54 54) u58 58),Z3868⟩,⟨⟨(R Z515 u12 12),(R Z5869 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,(R Z7642 u85 85),Z1614,Z1614⟩,Z2826,(R Z5020 u127 127)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z6975 u35 35) u85 85) u99 99),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1928,(R (R (R Z7777 u35 35) u99 99) u104 104),Z1928,Z1928⟩,(R u64 (R u62 Z3265 62) 64),(R Z5206 u124 124)⟩,⟨⟨Z1032,Z7199,Z1032,Z1032⟩,Z2295,Z3583,(R Z5493 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5509 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z7241 u35 35) u99 99),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u110 Z2323 110),Z3611⟩,⟨⟨(R u71 Z321 71),(R Z5700 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R Z7446 u35 35) u99 99),Z1341,Z1341⟩,(R (R Z2608 u118 118) u122 122),Z4056⟩,⟨⟨(R u76 Z526 76),Z6725,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z7668 u35 35) u85 85) u99 99) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2848,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u71 Z749 71),Z6992,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1957,(R Z7782 u104 104),Z1957,Z1957⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z5246 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5581,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z7267 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 (R u110 Z2394 110) 126),Z3707⟩,⟨⟨(R u7 Z341 7),(R Z5759 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z7482 u104 104),Z1390,Z1390⟩,Z2661,(R Z4416 u124 124)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z6831,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1746,Z7704,Z1746,Z1746⟩,Z2888,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R Z859 u85 85),(R Z7029 u104 104),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z2054,(R (R Z7821 u35 35) u99 99),Z2054,Z2054⟩,Z3376,(R Z5345 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5630 u96 96) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z7300 u35 35) u99 99),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2452 u127 127),Z3775⟩,⟨⟨(R u65 Z418 65),(R Z5810 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1423 76),(R Z7541 u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2678,(R Z4584 u124 124)⟩,⟨⟨Z651,(R (R Z6867 u35 35) u99 99),Z651,Z651⟩,⟨Z1831,Z7735,Z1831,Z1831⟩,(R u121 Z2956 121),(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨⟨(R Z914 u84 84),Z7119,(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R Z2157 u46 46) u58 58),Z3454,(R Z5406 u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z5650 u96 96) u124 124),Z267,Z267⟩,⟨(R u121 Z1279 121),(R (R Z7370 u35 35) u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2542 121),Z3824⟩,⟨⟨(R u76 Z470 76),Z5854,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1578,Z7610,Z1578,Z1578⟩,(R (R Z2717 u84 84) u124 124),(R Z4953 u96 96)⟩,⟨⟨(R u7 Z707 7),Z6923,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1894,(R Z7760 u104 104),Z1894,Z1894⟩,(R u121 Z3059 121),(R Z5180 u84 84)⟩,⟨⟨Z976,Z7173,Z976,Z976⟩,Z2243,Z3548,(R Z5437 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5519 u96 96) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),Z7247,(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,Z2334,Z3620⟩,⟨⟨(R u71 Z326 71),(R (R Z5707 u124 124) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1367,(R Z7457 u108 108),Z1367,Z1367⟩,Z2620,(R Z4168 u84 84)⟩,⟨⟨Z545,(R Z6760 u108 108),Z545,Z545⟩,⟨(R u65 Z1704 65),(R (R Z7674 u85 85) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2854,(R Z5076 u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z6996 u104 104),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1981 7),(R Z7791 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u64 (R u62 Z3280 62) 64),(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5592 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R (R Z7275 u35 35) u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2407,Z3713⟩,⟨⟨(R u71 Z361 71),(R Z5777 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1394,(R (R Z7494 u35 35) u99 99),Z1394,Z1394⟩,(R Z2665 u99 99),(R Z4440 u96 96)⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z6839,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1753,(R (R (R Z7713 u35 35) u99 99) u104 104),Z1753,Z1753⟩,(R (R Z2926 u118 118) u128 128),(R (R Z5102 u84 84) u96 96)⟩,⟨⟨Z879,(R Z7048 u104 104),Z879,Z879⟩,⟨(R u57 Z2095 57),(R (R (R Z7825 u35 35) u99 99) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388,(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5636 u96 96) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z7333 u85 85),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2461,Z3782⟩,⟨⟨(R u65 Z427 65),Z5820,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7549 u35 35) u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2682,(R Z4688 u124 124)⟩,⟨⟨Z657,(R Z6876 u104 104),Z657,Z657⟩,⟨Z1836,(R (R Z7741 u35 35) u99 99),Z1836,Z1836⟩,(R u121 Z2963 121),(R Z5135 u84 84)⟩,⟨⟨Z926,Z7131,Z926,Z926⟩,(R u110 Z2180 110),Z3470,(R Z5414 u127 127)⟩⟩,⟨⟨⟨Z271,(R Z5661 u124 124),Z271,Z271⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z7380 u35 35) u99 99),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨(R u76 Z479 76),(R Z5860 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7618 u104 104),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R Z2741 u54 54) u61 61),(R Z4978 u127 127)⟩,⟨⟨(R u7 Z716 7),Z6937,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1919,Z7766,Z1919,Z1919⟩,(R u64 Z3089 64),(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z982,(R Z7184 u108 108),Z982,Z982⟩,Z2248,Z3566,(R (R Z5442 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5540 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z7256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 (R u110 Z2380 110) 126),Z3675⟩,⟨⟨(R u71 Z332 71),(R Z5730 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R (R (R Z7469 u35 35) u99 99) u104 104),Z1376,Z1376⟩,Z2640,(R Z4248 u124 124)⟩,⟨⟨(R u76 Z577 76),Z6796,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1724,(R (R Z7690 u35 35) u99 99),Z1724,Z1724⟩,(R Z2872 u127 127),(R Z5080 u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z7004 u104 104),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1993 7),(R (R (R Z7799 u35 35) u99 99) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3337,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5606 u96 96) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,(R (R Z7283 u104 104) u108 108),Z1197,Z1197⟩,Z2428,Z3727⟩,⟨⟨(R u71 Z366 71),(R Z5787 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1399,(R (R Z7515 u35 35) u99 99),Z1399,Z1399⟩,Z2669,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z625,(R (R Z6849 u35 35) u99 99),Z625,Z625⟩,⟨Z1759,(R (R Z7717 u35 35) u99 99),Z1759,Z1759⟩,(R u57 Z2939 57),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z899,(R Z7063 u104 104),Z899,Z899⟩,⟨(R u121 Z2121 121),(R (R Z7830 u35 35) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422,(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5641 u96 96) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z7340 u85 85),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3789⟩,⟨⟨Z436,(R (R Z5837 u124 124) u127 127),Z436,Z436⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R Z7581 u35 35) u99 99),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,Z2686,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z6894 u35 35) u99 99),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z7749 u35 35) u99 99) u104 104),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,(R u57 Z3021 57),(R (R Z5147 u84 84) u127 127)⟩,⟨⟨(R Z964 u84 84),(R Z7140 u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2210 u35 35),Z3475,Z5419⟩⟩,⟨⟨⟨Z295,Z5673,Z295,Z295⟩,⟨Z1317,(R Z7390 u104 104),Z1317,Z1317⟩,(R (R Z2582 u54 54) u58 58),Z3862⟩,⟨⟨Z491,(R Z5866 u124 124),Z491,Z491⟩,⟨Z1611,(R Z7634 u85 85),Z1611,Z1611⟩,(R (R (R Z2769 u85 85) u118 118) u125 125),(R Z5001 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z6959 u85 85),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1923,Z7774,Z1923,Z1923⟩,(R u64 Z3219 64),(R (R Z5190 u84 84) u124 124)⟩,⟨⟨Z992,(R (R Z7195 u35 35) u99 99),Z992,Z992⟩,Z2256,Z3572,(R Z5472 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5558 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),Z7262,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 (R u110 Z2388 110) 126),Z3691⟩,⟨⟨(R u7 Z336 7),(R Z5750 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1385,(R (R Z7473 u35 35) u99 99),Z1385,Z1385⟩,Z2648,(R Z4320 u96 96)⟩,⟨⟨(R u76 Z584 76),(R Z6814 u108 108),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1739,Z7697,Z1739,Z1739⟩,(R Z2877 u127 127),(R Z5084 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z7020 u35 35) u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),(R Z7812 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5616 u96 96) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1206,(R Z7287 u108 108),Z1206,Z1206⟩,(R Z2448 u127 127),Z3739⟩,⟨⟨(R u1 Z389 1),(R Z5795 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1407,(R (R Z7524 u35 35) u99 99),Z1407,Z1407⟩,Z2674,Z4501⟩,⟨⟨Z646,(R Z6858 u104 104),Z646,Z646⟩,⟨Z1764,(R Z7725 u104 104),Z1764,Z1764⟩,(R u57 Z2946 57),(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z910,(R Z7077 u104 104),Z910,Z910⟩,⟨(R u121 Z2128 121),(R (R Z7843 u104 104) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430,(R Z5388 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5646 u96 96) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),Z7364,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨(R Z461 u12 12),Z5847,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1557,(R Z7593 u108 108),Z1557,Z1557⟩,Z2698,(R Z4936 u127 127)⟩,⟨⟨Z683,(R (R Z6910 u35 35) u99 99),Z683,Z683⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7754 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u57 Z3031 57),(R (R Z5170 u84 84) u124 124)⟩,⟨⟨Z971,(R (R (R Z7154 u35 35) u99 99) u108 108),Z971,Z971⟩,(R Z2238 u108 108),Z3525,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5691 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7440 u108 108),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2590,Z3875⟩,⟨⟨(R Z518 u12 12),(R (R Z5871 u124 124) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1623,(R Z7646 u85 85),Z1623,Z1623⟩,Z2827,Z5022⟩,⟨⟨(R u71 Z742 71),(R (R Z6985 u35 35) u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,(R (R (R Z7778 u35 35) u99 99) u108 108),Z1931,Z1931⟩,(R u64 (R u62 Z3266 62) 64),(R Z5207 u127 127)⟩,⟨⟨Z1046,Z7201,Z1046,Z1046⟩,Z2310,Z3589,(R Z5497 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5511 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z7243 u104 104),Z1114,Z1114⟩,(R u110 Z2325 110),Z3613⟩,⟨⟨(R u71 Z322 71),(R Z5701 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1347,(R Z7449 u108 108),Z1347,Z1347⟩,(R (R Z2611 u118 118) u122 122),(R Z4072 u96 96)⟩,⟨⟨(R u76 Z529 76),(R Z6726 u104 104),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z7669 u35 35) u85 85) u99 99) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2849,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u71 Z751 71),Z6993,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u110 Z1959 110),(R (R Z7787 u104 104) u108 108),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u64 (R u62 Z3277 62) 64),(R Z5256 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5582 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R (R Z7272 u35 35) u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2401,Z3708⟩,⟨⟨(R u7 Z342 7),(R Z5766 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R Z7483 u108 108),Z1391,Z1391⟩,(R Z2662 u99 99),(R Z4420 u127 127)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z6832 u35 35) u99 99),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1749,(R (R Z7705 u35 35) u99 99),Z1749,Z1749⟩,Z2897,(R Z5096 u84 84)⟩,⟨⟨Z864,(R Z7030 u104 104),Z864,Z864⟩,⟨Z2055,(R (R Z7822 u35 35) u99 99),Z2055,Z2055⟩,Z3380,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5631 u96 96) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z7303 u108 108),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R Z2453 u127 127),Z3776⟩,⟨⟨(R u65 Z421 65),(R Z5814 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z7542 u108 108),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,Z2679,(R Z4644 u124 124)⟩,⟨⟨Z652,(R (R Z6868 u35 35) u99 99),Z652,Z652⟩,⟨Z1832,(R Z7736 u104 104),Z1832,Z1832⟩,(R u121 Z2957 121),(R (R (R Z5126 u84 84) u96 96) u127 127)⟩,⟨⟨(R Z916 u84 84),(R (R Z7121 u35 35) u99 99),(R Z916 u84 84),(R Z916 u84 84)⟩,(R (R Z2159 u46 46) u58 58),Z3456,Z5409⟩⟩,⟨⟨⟨Z268,(R (R Z5651 u96 96) u127 127),Z268,Z268⟩,⟨(R u121 Z1280 121),(R (R Z7377 u35 35) u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2544 121),Z3825⟩,⟨⟨Z476,(R Z5855 u124 124),Z476,Z476⟩,⟨Z1590,(R (R (R Z7613 u35 35) u99 99) u104 104),Z1590,Z1590⟩,(R (R Z2718 u84 84) u124 124),(R Z4964 u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z6925 u35 35) u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1903,(R Z7761 u104 104),Z1903,Z1903⟩,(R u121 Z3060 121),(R (R Z5181 u84 84) u124 124)⟩,⟨⟨Z978,Z7179,Z978,Z978⟩,Z2244,Z3550,(R Z5438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5520 u96 96) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R Z7250 u35 35) u99 99),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,Z2336,Z3663⟩,⟨⟨(R u71 Z327 71),(R Z5715 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z7458,Z1369,Z1369⟩,(R Z2634 u35 35),(R Z4179 u84 84)⟩,⟨⟨(R u76 Z573 76),Z6770,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1706 u99 99),(R (R (R Z7678 u85 85) u104 104) u108 108),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2855,(R Z5077 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z6997 u108 108),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1986 7),(R Z7793 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3324,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5596 u96 96) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R (R Z7276 u35 35) u99 99),Z1182,Z1182⟩,Z2413,Z3715⟩,⟨⟨(R u71 Z362 71),(R Z5781 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1395,(R Z7511 u85 85),Z1395,Z1395⟩,Z2666,(R Z4444 u96 96)⟩,⟨⟨Z599,(R (R Z6841 u35 35) u99 99),Z599,Z599⟩,⟨Z1754,(R (R (R Z7714 u35 35) u99 99) u108 108),Z1754,Z1754⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z5114 u84 84) u127 127)⟩,⟨⟨Z882,(R Z7049 u108 108),Z882,Z882⟩,⟨(R u121 Z2112 121),(R (R (R Z7826 u35 35) u99 99) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3390,(R (R Z5350 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5637 u96 96) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1235,(R Z7334 u85 85),Z1235,Z1235⟩,Z2463,Z3783⟩,⟨⟨(R u65 Z428 65),(R Z5821 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z7552 u104 104),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,Z2683,(R Z4704 u124 124)⟩,⟨⟨Z663,(R Z6878 u108 108),Z663,Z663⟩,⟨Z1837,Z7742,Z1837,Z1837⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5136 u84 84) u124 124)⟩,⟨⟨Z954,Z7135,Z954,Z954⟩,(R (R Z2186 u108 108) u122 122),Z3471,(R Z5415 u124 124)⟩⟩,⟨⟨⟨Z285,Z5663,Z285,Z285⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z7381 u35 35) u99 99),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2551 121),Z3858⟩,⟨⟨(R u76 Z480 76),(R Z5861 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7619 u108 108),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2757,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u7 Z719 7),(R (R Z6939 u35 35) u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1920,Z7767,Z1920,Z1920⟩,(R u64 Z3090 64),(R (R Z5186 u84 84) u127 127)⟩,⟨⟨Z984,Z7187,Z984,Z984⟩,Z2250,Z3568,(R Z5452 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5549 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R (R Z7258 u35 35) u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 (R u110 Z2382 110) 126),Z3677⟩,⟨⟨(R u71 Z333 71),(R Z5741 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1378,(R (R (R Z7470 u35 35) u99 99) u108 108),Z1378,Z1378⟩,Z2643,Z4256⟩,⟨⟨(R u76 Z578 76),(R (R Z6799 u35 35) u99 99),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1726,(R Z7692 u104 104),Z1726,Z1726⟩,(R Z2873 u127 127),(R Z5081 u84 84)⟩,⟨⟨(R u76 Z802 76),(R (R Z7009 u35 35) u99 99),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1997 7),(R (R Z7800 u35 35) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3339,(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5607 u96 96) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R Z7284 u104 104),Z1200,Z1200⟩,Z2431,Z3733⟩,⟨⟨(R u71 Z368 71),(R (R Z5788 u124 124) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1401,(R Z7518 u108 108),Z1401,Z1401⟩,Z2670,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨Z637,(R Z6852 u108 108),Z637,Z637⟩,⟨Z1760,(R Z7718 u104 104),Z1760,Z1760⟩,(R u57 Z2940 57),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z907,(R Z7064 u108 108),Z907,Z907⟩,⟨(R u121 Z2123 121),(R (R Z7831 u35 35) u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3424,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5642 u96 96) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z7346 u35 35) u99 99),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2507,Z3792⟩,⟨⟨Z440,(R Z5842 u127 127),Z440,Z440⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z7584 u108 108),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,Z2687,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z679,(R Z6897 u108 108),Z679,Z679⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z7750 u35 35) u99 99) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,(R u57 Z3022 57),(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z7141 u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2228,Z3509,Z5421⟩⟩,⟨⟨⟨Z296,(R Z5678 u124 124),Z296,Z296⟩,⟨Z1322,(R Z7392 u108 108),Z1322,Z1322⟩,(R Z2584 u58 58),Z3863⟩,⟨⟨Z493,(R Z5867 u127 127),Z493,Z493⟩,⟨Z1612,(R (R (R Z7636 u35 35) u85 85) u99 99),Z1612,Z1612⟩,(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z5010 u124 124)⟩,⟨⟨(R u71 Z733 71),Z6962,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1924,Z7775,Z1924,Z1924⟩,Z3231,(R (R Z5191 u84 84) u127 127)⟩,⟨⟨Z994,(R Z7197 u104 104),Z994,Z994⟩,Z2259,Z3575,(R Z5480 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5564 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z7264,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 (R u110 Z2390 110) 126),Z3692⟩,⟨⟨(R u7 Z337 7),(R (R Z5752 u124 124) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,(R (R Z7479 u104 104) u108 108),Z1387,Z1387⟩,Z2652,(R Z4364 u124 124)⟩,⟨⟨(R u76 Z586 76),(R Z6828 u85 85),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1740,(R (R Z7698 u35 35) u99 99),Z1740,Z1740⟩,Z2878,(R (R Z5086 u84 84) u124 124)⟩,⟨⟨(R u65 Z847 65),(R (R Z7021 u35 35) u99 99),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R (R Z7818 u35 35) u99 99) u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3372,(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5622 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1207,(R Z7289 u108 108),Z1207,Z1207⟩,Z2449,Z3756⟩,⟨⟨(R u1 Z392 1),Z5799,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1409,(R Z7527 u108 108),Z1409,Z1409⟩,Z2675,(R Z4508 u124 124)⟩,⟨⟨Z647,(R (R (R Z6864 u35 35) u99 99) u104 104),Z647,Z647⟩,⟨Z1818,(R Z7727 u108 108),Z1818,Z1818⟩,(R u57 Z2947 57),(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R Z911 u84 84),(R Z7078 u108 108),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2131,(R (R Z7845 u104 104) u108 108),Z2131,Z2131⟩,Z3441,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5647 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R Z7365 u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨(R Z464 u12 12),(R Z5850 u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1560,Z7594,Z1560,Z1560⟩,Z2704,(R Z4950 u124 124)⟩,⟨⟨(R u110 Z685 110),Z6911,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1871,(R Z7755 u108 108),Z1871,Z1871⟩,(R u57 Z3032 57),(R (R Z5171 u84 84) u127 127)⟩,⟨⟨Z973,(R (R Z7156 u35 35) u99 99),Z973,Z973⟩,(R (R Z2239 u99 99) u108 108),Z3530,(R Z5431 u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5693,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1338 u122 122),Z7441,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2596,Z3880⟩,⟨⟨(R u76 Z522 76),(R (R Z5872 u124 124) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u64 Z1625 64),(R Z7649 u85 85),(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2830,(R Z5028 u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z6987 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1937,(R (R Z7779 u35 35) u99 99),Z1937,Z1937⟩,(R u64 (R u62 Z3267 62) 64),(R Z5221 u127 127)⟩,⟨⟨Z1076,(R (R (R Z7231 u35 35) u85 85) u99 99),Z1076,Z1076⟩,(R (R Z2316 u46 46) u61 61),Z3593,(R Z5502 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18994 ok18994)
