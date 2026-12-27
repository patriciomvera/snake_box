import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301927012) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 9150639028225121796196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 891820483057057800) (lf 17248821441) (lf 17248821441))) (node (node (lf 42334217805837) (lf 1080947480969297944) (lf 42334217805837) (lf 42334217805837)) (node (lf 169328347856916) (lf 8855473083357955145782) (lf 169328347856916) (lf 169328347856916)) (node (lf 1004422578034032798) (lf 1130525562193559572) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309867) (lf 891794095985967124) (lf 3309867) (lf 3309867))) (node (node (lf 29138736029715) (lf 900805692481929244) (lf 29138736029715) (lf 29138736029715)) (node (lf 15235375299) (lf 1035933474257207360) (lf 15235375299) (lf 15235375299)) (node (lf 1974501) (lf 134703328296996) (lf 1974501) (lf 1974501)) (node (lf 3391845) (lf 909820589123387434) (lf 3391845) (lf 3391845))) (node (node (lf 981870491076804746) (lf 1008900880974053420) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 44535388921869) (lf 1117010363385823308) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 1103496271069052996) (lf 974947) (lf 974947)) (lf 900814488306286599))) (node (node (node (lf 1335429) (lf 1053962166686400519) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1053941277307781172) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 137998775795720) (lf 66526426882073) (lf 66526426882073)) (node (lf 3547567) (lf 666609713215078412) (lf 3547567) (lf 3547567))) (node (node (lf 647215) (lf 10201579544) (lf 647215) (lf 647215)) (node (lf 2039991) (lf 1080973869248479290) (lf 2039991) (lf 2039991)) (node (lf 140752589668560) (lf 134700241453078) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522871) (lf 8191246163922941165590) (lf 3522871) (lf 3522871))) (node (node (lf 47830433718291) (lf 136349911810076) (lf 47830433718291) (lf 47830433718291)) (node (lf 56630687948871) (lf 8634058116775067467840) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234498250) (lf 16845881382) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3375473) (lf 1071964476205285444) (lf 3375473) (lf 3375473))) (node (node (lf 1302559) (lf 963864886713696300) (lf 1302559) (lf 1302559)) (node (lf 7449862223) (lf 126458467762266) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 1130534361910591562) (lf 1859763) (lf 1859763)) (lf 12080021515))) (node (node (node (lf 4630585349) (lf 126452897923174) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 8486367065097252634678) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 138001997414408) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7453178237092054122508) (lf 3178773) (lf 3178773))) (node (node (lf 7600842271574581133446) (lf 8486276978811053899804) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12685058205) (lf 1032250) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 1103490770692259866) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 93464394285088) (lf 3162439) (lf 3162439))) (node (node (lf 7895918115861830975622) (lf 810742499382820908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 40136939708425) (lf 13422395464) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897103) (lf 1130512369530224682) (lf 62129856897103) (lf 62129856897103)) (node (lf 3187075) (lf 999913472794493008) (lf 3187075) (lf 3187075))) (node (node (lf 35736342749209) (lf 1035922480751755308) (lf 35736342749209) (lf 35736342749209)) (node (lf 62128917192777) (lf 128658296356966) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 104463536914440) (lf 16712130775) (lf 16712130775)) (lf 136348770959418))) (node (node (node (lf 1237127) (lf 8855211858086892765208) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 137998104821772) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 675621310113693716) (lf 3277089) (lf 3277089))) (node (node (lf 5570207763) (lf 8855256896282189807644) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 126452293746746) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 134703328296992) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 108857557303332) (lf 3342673) (lf 3342673))) (node (node (lf 10330573011789929414664) (lf 94566456180780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 58829174317131) (lf 9150593976835685220424) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411994799) (lf 138003608223792) (lf 131407411994799) (lf 131407411994799)) (lf 702645113813434392)) (node (node (lf 124256760709283) (lf 1035926877187293236) (lf 124256760709283) (lf 124256760709283)) (node (lf 5839151171) (lf 8855464095949909688410) (lf 5839151171) (lf 5839151171)) (node (lf 2056381) (lf 5905874952) (lf 2056381) (lf 2056381)) (lf 1105996)))) (node (node (node (node (lf 548869) (lf 16107044871) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 126455917625396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135804653068439) (lf 8855491124144743727206) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 936857579513495560) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 8855301930079440338968) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1080963974583681078) (lf 1499191) (lf 1499191)) (node (lf 6510338081) (lf 137998775910422) (lf 6510338081) (lf 6510338081)) (node (lf 3260721) (lf 693636811892932630) (lf 3260721) (lf 3260721))) (node (node (lf 29139004465157) (lf 9150485866255372320796) (lf 29139004465157) (lf 29139004465157)) (node (lf 55530505150531) (lf 117660629778496) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040049) (lf 134703730999332) (lf 2040049) (lf 2040049)) (node (lf 3359079) (lf 130854635290672) (lf 3359079) (lf 3359079))) (node (node (lf 18143888236557) (lf 119858310889516) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388872717) (lf 123153758814284) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 1130534361507938372) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008900880973791239))) (node (node (node (lf 1597575) (lf 1117015860944044039) (lf 1597575) (lf 1597575)) (node (lf 103365704237196) (lf 12214288438) (lf 103365704237196) (lf 103365704237196)) (node (lf 66526426767385) (lf 16844587016) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 1302673) (lf 9150593950447406153752) (lf 1302673) (lf 1302673)) (node (lf 2039989) (lf 123151745384506) (lf 2039989) (lf 2039989)) (node (lf 7181475939) (lf 134700509429786) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 84668301180954) (lf 3473723) (lf 3473723))) (node (node (lf 30238650327059) (lf 9150566931048665137180) (lf 30238650327059) (lf 30238650327059)) (node (lf 98531217821735768226848774) (lf 8855464081656258527296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444022773874507946) (lf 134703730999334) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3482023) (lf 1071965575716913222) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 8855419034664868462636) (lf 2080595991) (lf 2080595991)) (node (lf 16040730831) (lf 14630764634) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 1130534362313244752) (lf 2007269) (lf 2007269)) (lf 1008906378532012039))) (node (node (node (lf 2483200005) (lf 1117024658043895920) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622125) (lf 864791192469504054) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126020317460381850) (lf 138002668584968) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 76971719786508) (lf 3227927) (lf 3227927))) (node (node (lf 3288473613) (lf 7379508363183486566428) (lf 3288473613) (lf 3288473613)) (node (lf 105565935550638) (lf 1026940568519524410) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542276) (lf 134700509888538) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293511) (lf 107758045659168) (lf 3293511) (lf 3293511))) (node (node (lf 1253401) (lf 8412535047308448284716) (lf 1253401) (lf 1253401)) (node (lf 48933703852101) (lf 117661166649416) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833871) (lf 1130525563669954602) (lf 61030076833871) (lf 61030076833871)) (lf 3383707)) (node (node (lf 87045020344130017658339344) (lf 9150666019036560490540) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 123709085573321) (lf 131957099724906) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 82465519747080) (lf 16577650871) (lf 16577650871)) (lf 1080969471201902599))) (node (node (node (lf 9740205138888510980100) (lf 98966247473176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187603) (lf 136351656640566) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195735) (lf 138001461116940) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260709) (lf 104463537012756) (lf 3260709) (lf 3260709))) (node (node (lf 5570256915) (lf 85767007715356) (lf 5570256915) (lf 5570256915)) (node (lf 5033746499) (lf 131949851967546) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 134704133701664) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178841) (lf 12751405094) (lf 3178841) (lf 3178841))) (node (node (lf 1269787) (lf 8486367059599694495788) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 1053952272424058952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 138001864179780) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 963853892201398296)) (node (node (lf 10773132750418740527108) (lf 7379562419573154644020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430134467) (lf 8855491117547673960538) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 909820588183601160) (lf 2007277) (lf 2007277)) (lf 131948912148487)))) (node (node (node (node (lf 548875) (lf 16644104312) (lf 548875) (lf 548875)) (node (lf 129204227498147) (lf 12080627764) (lf 129204227498147) (lf 129204227498147)) (node (lf 1108007568553951382) (lf 1080990362862747750) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 114355115524104) (lf 3260675) (lf 3260675))) (node (node (lf 774704907479523466) (lf 117657945423896) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1396180759362289686) (lf 1008911876090232890) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6510288929) (lf 134702926315542) (lf 6510288929) (lf 6510288929)) (node (lf 3391797) (lf 82469277974550) (lf 3391797) (lf 3391797))) (node (node (lf 99516339658901) (lf 85770363306012) (lf 99516339658901) (lf 99516339658901)) (node (lf 109964384813188) (lf 126456722931776) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925227) (lf 134705073340452) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 936857579513495600) (lf 3359083) (lf 3359083))) (node (node (lf 18143888187405) (lf 128654404042796) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465223) (lf 125358687682646) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 134703462678598) (lf 2007251) (lf 2007251)) (lf 1053936877918584843))) (node (node (node (lf 1335443) (lf 1080989262411497479) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 1116992771199549494) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1794139) (lf 16844636168) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 666609716570521612) (lf 3195149) (lf 3195149))) (node (node (lf 1433739) (lf 8634112137980363456536) (lf 1433739) (lf 1433739)) (node (lf 1116998272919437464) (lf 14362001466) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6913024067) (lf 134700509478938) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 8781415875692177211418) (lf 3408193) (lf 3408193))) (node (node (lf 84023517438318590189256710) (lf 1026906485403975708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127008023109831) (lf 8855473088855513284672) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 16845045798) (lf 16175177957) (lf 16175177957)) (node (lf 3252619) (lf 130854635290712) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 9150593961442522431532) (lf 12819095707) (lf 12819095707)) (node (lf 14966972615) (lf 131956428636256) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 1130534363252768862) (lf 8121147479) (lf 8121147479)) (lf 109960223064122))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672337) (lf 12214435894) (lf 62125695672337) (lf 62125695672337)) (node (lf 745501) (lf 134706147213320) (lf 745501) (lf 745501)) (node (lf 3490073) (lf 76971719917580) (lf 3490073) (lf 3490073))) (node (node (lf 3288604689) (lf 9150395794262824747036) (lf 3288604689) (lf 3288604689)) (node (lf 105015575691422) (lf 1035951066443415610) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820260036) (lf 1130534358689366042) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457353) (lf 130849266401312) (lf 3457353) (lf 3457353))) (node (node (lf 18143619768329) (lf 900814488306401324) (lf 18143619768329) (lf 18143619768329)) (node (lf 12101460473106039095364) (lf 126457259802696) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438291535) (lf 16845881392) (lf 69826438291535) (lf 69826438291535)) (lf 3539327)) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (node (lf 1080987069898670280) (lf 16107159664) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 25233924214) (lf 936831191234035720) (lf 25233924214) (lf 25233924214)) (lf 963880280480464968))) (node (node (node (lf 221195) (lf 8043600154838469885976) (lf 221195) (lf 221195)) (node (lf 12148170915) (lf 9150566945342316298294) (lf 12148170915) (lf 12148170915)) (node (lf 123710025162911) (lf 134699570364428) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227943) (lf 7453250299084138692628) (lf 3227943) (lf 3227943))) (node (node (lf 14161191059) (lf 1035913683047759900) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 8043681241621995257920) (lf 13356277955) (lf 13356277955)) (node (lf 1892581) (lf 134705073340448) (lf 1892581) (lf 1892581)) (node (lf 3162463) (lf 936857579513495590) (lf 3162463) (lf 3162463))) (node (node (lf 50031738740763) (lf 900814488574951468) (lf 50031738740763) (lf 50031738740763)) (node (lf 1053962173398212802) (lf 14630469708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856716849) (lf 138002266832970) (lf 62129856716849) (lf 62129856716849)) (lf 85765799510027)) (node (node (lf 10773348927599370608644) (lf 900818886621462580) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 981902380672499858) (lf 1080983765792981082) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1720444884563640414) (lf 108856349163528) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 14362001415)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923973335646294) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 9150566944242804670516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332287348809) (lf 1117024657439916144) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 5534689831825006821388) (lf 3326211) (lf 3326211))) (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (node (lf 1499317) (lf 105561572507706) (lf 1499317) (lf 1499317)) (node (lf 141302345490641) (lf 1103490770423824406) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 7305793441184017317910) (lf 3359031) (lf 3359031))) (node (node (lf 810731505810817156) (lf 125354795368476) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 125357748953220) (lf 12885934144) (lf 125357748953220) (lf 125357748953220)) (node (lf 1630361895557480490) (lf 138000118136870) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3244399) (lf 122052099637296) (lf 3244399) (lf 3244399))) (node (node (lf 103364630364308) (lf 8043744281021662281772) (lf 103364630364308) (lf 103364630364308)) (node (lf 6375989323) (lf 136353804124246) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 1130517869235929162) (lf 2023603) (lf 2023603)) (lf 94566456066055))) (node (node (node (lf 1089541) (lf 1053968763756265483) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 6107521051) (lf 16443228168) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 675616915825278988) (lf 3244303) (lf 3244303))) (node (node (lf 1695879) (lf 1080947481909264408) (lf 1695879) (lf 1695879)) (node (lf 1414162721943142426) (lf 15435874362) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 137999044444186) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 909811793030365210) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 7379508371979579588652) (lf 118209782161559) (lf 118209782161559)) (node (lf 8486466157489704943750) (lf 1053947874377547840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 138004682096678) (lf 62129856929895) (lf 62129856929895)) (node (lf 3449251) (lf 8781587035567761784900) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 1026915281496997932) (lf 14966841503) (lf 14966841503)) (node (lf 62127843434569) (lf 128658162139236) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 891789696731021320) (lf 8523800631) (lf 8523800631)) (lf 123151745237003))) (node (node (node (lf 73735) (lf 7084324427007554584600) (lf 73735) (lf 73735)) (node (lf 11216124826914795126800) (lf 100064014467126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 1103466580496564236) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 104463000600588) (lf 3293467) (lf 3293467))) (node (node (lf 13959831692) (lf 7379517370382741323804) (lf 13959831692) (lf 13959831692)) (node (lf 21475368992) (lf 1080989262411497530) (lf 21475368992) (lf 21475368992)) (node (lf 65428391780391) (lf 16442064928) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 12751405092) (lf 3342667) (lf 3342667))) (node (node (lf 48930482233365) (lf 1035922479140782124) (lf 48930482233365) (lf 48930482233365)) (node (lf 14027399367) (lf 13422805064) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090855) (lf 138002265882672) (lf 132507192090855) (lf 132507192090855)) (lf 123154362793995)) (node (node (lf 6644097059) (lf 900818886352912436) (lf 6644097059) (lf 6644097059)) (node (lf 8855446076609906933904) (lf 8634112172065223917654) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056427) (lf 114354578259976) (lf 2056427) (lf 2056427)) (lf 1053952273028038728))) (node (node (node (lf 1269899) (lf 819738703521300504) (lf 1269899) (lf 1269899)) (node (lf 819754100241744018) (lf 1008906380545622070) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8265145767599913156766) (lf 134700106825748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162411) (lf 104463537471508) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 12885524544) (lf 13624729795) (lf 13624729795)) (node (lf 16711999689) (lf 138000118136868) (lf 16711999689) (lf 16711999689)) (node (lf 3342687) (lf 122052099637286) (lf 3342687) (lf 3342687))) (node (node (lf 120407060603027) (lf 9150485875051465343020) (lf 120407060603027) (lf 120407060603027)) (node (lf 1053962173196812426) (lf 15704342604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194321) (lf 138003609010270) (lf 16175194321) (lf 16175194321)) (lf 981870490002604060)) (node (node (lf 10847144907794593103878) (lf 900818889976905780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48934106488855) (lf 9150621011627589025888) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018097) (lf 108864402407432) (lf 17249018097) (lf 17249018097)) (lf 15033171975))))) (node (node (node (node (node (lf 90117) (lf 15301640203) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 119858847760436) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511405016791359471638) (lf 9150666049822886068324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1157561459784024256) (lf 936856480001851400) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 80999653353768227677749252) (lf 83571339903000) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170901) (lf 9150620988537844842550) (lf 12148170901) (lf 12148170901)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7674755343157132083220) (lf 3178801) (lf 3178801))) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (node (lf 8338874188302428700867) (lf 1080969471202000960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711983305) (lf 138001863180324) (lf 16711983305) (lf 16711983305)) (node (lf 3424613) (lf 107764890763312) (lf 3424613) (lf 3424613))) (node (node (lf 981871590588432522) (lf 1026915279751970860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5167996997) (lf 1026940568519524428) (lf 5167996997) (lf 5167996997)) (node (lf 974899) (lf 134703328460868) (lf 974899) (lf 974899)) (lf 11543085067))) (node (node (node (lf 1597573) (lf 1117012563684425818) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1080962875072053300) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769417) (lf 134700509380616) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 6272559594774731063308) (lf 3383707) (lf 3383707))) (node (node (lf 81605370723245044590002182) (lf 8634058094784834912280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581237) (lf 1117002666804314170) (lf 1581237) (lf 1581237)) (node (lf 17181712592) (lf 137998776336406) (lf 17181712592) (lf 17181712592)) (node (lf 3359035) (lf 936831191771381782) (lf 3359035) (lf 3359035))) (node (node (lf 30238650343447) (lf 10470015004) (lf 30238650343447) (lf 30238650343447)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498218) (lf 134703328296998) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3408241) (lf 936857586895552582) (lf 3408241) (lf 3408241))) (node (node (lf 2214846491) (lf 8412697176895033917484) (lf 2214846491) (lf 2214846491)) (node (lf 14027448523) (lf 128657491050586) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 134704133767248) (lf 1728691) (lf 1728691)) (lf 12080734260))) (node (node (node (lf 1409392645) (lf 1080992560946429959) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 8633941017687197483062) (lf 12819226795) (lf 12819226795)) (node (lf 1126021967331868874) (lf 134703730999304) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195157) (lf 693631314334793740) (lf 3195157) (lf 3195157))) (node (node (lf 1187857) (lf 9150359765465805717532) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 981902372551442490) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 1130512368456482842) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 108856349163552) (lf 3211591) (lf 3211591))) (node (node (lf 7896026202252887867526) (lf 819749694074175532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933703852103) (lf 981894675969966152) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574799) (lf 1130514568553513002) (lf 69826572574799) (lf 69826572574799)) (node (lf 3219847) (lf 1071971067906162768) (lf 3219847) (lf 3219847))) (node (node (lf 35736342732825) (lf 8855491092258906521644) (lf 35736342732825) (lf 35736342732825)) (node (lf 101553310987325458780586000) (lf 131956831289446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 882786895388639240) (lf 16712130743) (lf 16712130743)) (lf 900825487650652224))) (node (node (node (lf 1630343) (lf 9150359763266782461976) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418591) (lf 137998104838156) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178789) (lf 675621313871790100) (lf 3178789) (lf 3178789))) (node (node (lf 1812127763) (lf 9150404801462079504412) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 1080992560946430010) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 134703462531104) (lf 15504007367) (lf 15504007367)) (node (lf 3277139) (lf 114355115524132) (lf 3277139) (lf 3277139))) (node (node (lf 10330573015638421454856) (lf 7379562415175108132908) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 58829979623499) (lf 1008916276150272072) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796814) (lf 134706147213360) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 900803497418096664)) (node (node (lf 55528894275619) (lf 1080962874132086836) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839151123) (lf 8634112174264247173210) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 107756703236104) (lf 2105589) (lf 2105589)) (lf 1138764)))) (node (node (node (node (lf 286727) (lf 16107233392) (lf 286727) (lf 286727)) (node (lf 90068884478223274941366282) (lf 128654940913716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116066455) (lf 9150639029324633423974) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 108857557303304) (lf 3219847) (lf 3219847))) (node (node (lf 6346382602072256233604) (lf 864774699795087384) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 1116992771602710582) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690018385) (lf 137998775926806) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 891795194289324054) (lf 3309873) (lf 3309873))) (node (node (lf 10182728842672787832836) (lf 10469605404) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 55530505183301) (lf 119859653066816) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974473) (lf 138002265882660) (lf 1974473) (lf 1974473)) (node (lf 3408231) (lf 891820483057057840) (lf 3408231) (lf 3408231))) (node (node (lf 2214830107) (lf 123156845821996) (lf 2214830107) (lf 2214830107)) (node (lf 12248998395249496195084) (lf 131949851967564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023669) (lf 1130514570432561222) (lf 2023669) (lf 2023669)) (lf 1008900880973791243))) (node (node (node (lf 1204363) (lf 1117015861950873696) (lf 1204363) (lf 1204363)) (node (lf 129754989961386) (lf 981884780365168694) (lf 129754989961386) (lf 129754989961386)) (node (lf 12691900407449987498056) (lf 16441966600) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 7305577262904345001996) (lf 3260681) (lf 3260681))) (node (node (lf 1433745) (lf 1008889887871205400) (lf 1433745) (lf 1433745)) (node (lf 1581209) (lf 126450682921018) (lf 1581209) (lf 1581209)) (node (lf 6778806339) (lf 137999044313114) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 84668301213722) (lf 3522875) (lf 3522875))) (node (node (lf 47832446984211) (lf 8412724189696705167388) (lf 47832446984211) (lf 47832446984211)) (node (lf 98531217821735768159698950) (lf 9150611986836148224064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 138002265882662) (lf 16175177963) (lf 16175177963)) (node (lf 3359091) (lf 111063425810506) (lf 3359091) (lf 3359091))) (node (node (lf 6375596059) (lf 9150566939844758159404) (lf 6375596059) (lf 6375596059)) (node (lf 13893198023) (lf 125359358771296) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 134705073340504) (lf 2007221) (lf 2007221)) (lf 1035927976698888199))) (node (node (node (lf 4630683653) (lf 131950456062064) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446959) (lf 109963377180726) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956382669815962) (lf 16442392584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 76971719819276) (lf 3277079) (lf 3277079))) (node (node (lf 2214731785) (lf 810733699934355484) (lf 2214731785) (lf 2214731785)) (node (lf 105565935550622) (lf 1053962166686400570) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848542244) (lf 137999044771866) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342663) (lf 108857557303328) (lf 3342663) (lf 3342663))) (node (node (lf 18143619768341) (lf 8486322023603420708908) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120437257) (lf 119860189937736) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 1103512761998884906) (lf 61030076833839) (lf 61030076833839)) (lf 3408255)) (node (node (lf 87046200935750735069642768) (lf 1080958477025542188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 132506252353737) (lf 136355146301546) (lf 132506252353737) (lf 132506252353737)) (node (lf 1117028512710705334) (lf 82466593488904) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1080969471201902603))) (node (node (node (lf 9740205143286557491204) (lf 819738698957897752) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959873587) (lf 12214845494) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 1103489670241091596) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309861) (lf 891794094777696276) (lf 3309861) (lf 3309861))) (node (node (lf 10134659219) (lf 10469457948) (lf 10134659219) (lf 10134659219)) (node (lf 5570617411) (lf 136347898544186) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 138002668584992) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211609) (lf 130854635290662) (lf 3211609) (lf 3211609))) (node (node (lf 32437673631771) (lf 8855301941074556616748) (lf 32437673631771) (lf 32437673631771)) (node (lf 99740291233317385788735498) (lf 1080973870188331080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 134703463514182) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035911486239457304)) (node (node (lf 10773348927599370608674) (lf 105565196386356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14430134419) (lf 9150639022727563657306) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 93464394285064) (lf 2007229) (lf 2007229)) (lf 131950455947340)))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 8412697181293080428596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1108003719927611542) (lf 1117019159881777254) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3285391) (lf 999913472794427400) (lf 3285391) (lf 3285391))) (node (node (lf 774704907278172292) (lf 119856968712216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11437512780695877238806) (lf 1035933474257109050) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510223393) (lf 138001461198870) (lf 6510223393) (lf 6510223393)) (node (lf 3424565) (lf 82469278056470) (lf 3424565) (lf 3424565))) (node (node (lf 99516339626117) (lf 117658213859356) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026930679425286276) (lf 128655746220096) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 138003608223780) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 108857557303344) (lf 3391851) (lf 3391851))) (node (node (lf 2214830101) (lf 131952938975276) (lf 2214830101) (lf 2214830101)) (node (lf 6376005711) (lf 126458199326806) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 1130525565549002822) (lf 2056439) (lf 2056439)) (lf 1053936880133685292))) (node (node (node (lf 1597587) (lf 1080989262411497483) (lf 1597587) (lf 1597587)) (node (lf 129754989961356) (lf 100064014319670) (lf 129754989961356) (lf 129754989961356)) (node (lf 6376087579) (lf 138000118136840) (lf 6376087579) (lf 6376087579)) (node (lf 3244301) (lf 8191020978444014092300) (lf 3244301) (lf 3244301))) (node (node (lf 1695883) (lf 1035911485635477528) (lf 1695883) (lf 1695883)) (node (lf 172627285393450) (lf 14630469690) (lf 172627285393450) (lf 172627285393450)) (node (lf 6913024035) (lf 137999044362266) (lf 6913024035) (lf 6913024035)) (node (lf 3440961) (lf 84668301312026) (lf 3440961) (lf 3440961))) (node (node (lf 84023517546404981246148614) (lf 1035913684658733084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7896134315035445444742) (lf 9150620994035402981440) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177901) (lf 134705073340454) (lf 16175177901) (lf 16175177901)) (node (lf 3375481) (lf 7674737355146901635140) (lf 3375481) (lf 3375481))) (node (node (lf 14966579355) (lf 1008900882987483180) (lf 14966579355) (lf 14966579355)) (node (lf 16040714439) (lf 136354475212896) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 666609712007053320) (lf 8121147447) (lf 8121147447)) (lf 5100748811))) (node (node (node (lf 13221666949) (lf 702645113209454616) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446929) (lf 1026920777310109750) (lf 62126769446929) (lf 62126769446929)) (node (lf 794701) (lf 138004682096648) (lf 794701) (lf 794701)) (node (lf 3195163) (lf 882809989965053964) (lf 3195163) (lf 3195163))) (node (node (lf 5436088337) (lf 810733703289798684) (lf 5436088337) (lf 5436088337)) (node (lf 1581121) (lf 1117015860944044090) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 16844619808) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 93464394285092) (lf 3162443) (lf 3162443))) (node (node (lf 48930482233367) (lf 11543199788) (lf 48930482233367) (lf 48930482233367)) (node (lf 12101460473106039078920) (lf 128656283091016) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438291503) (lf 134703328297008) (lf 69826438291503) (lf 69826438291503)) (lf 83571943604235)) (node (node (lf 2617548835) (lf 8043600170231632674868) (lf 2617548835) (lf 2617548835)) (node (lf 1008921229322158224) (lf 16644030584) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161176) (lf 82469277843464) (lf 206716307161176) (lf 206716307161176)) (lf 1008916276754251848))) (node (node (node (lf 352267) (lf 8264961083723387158552) (lf 352267) (lf 352267)) (node (lf 12148170899) (lf 981884782781349942) (lf 12148170899) (lf 12148170899)) (node (lf 122610245099727) (lf 1130525561656688652) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260711) (lf 765693306419363860) (lf 3260711) (lf 3260711))) (node (node (lf 10403111059) (lf 1080949679992553500) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 8265042170506912530496) (lf 13624713411) (lf 13624713411)) (node (lf 16712081639) (lf 138003608223776) (lf 16712081639) (lf 16712081639)) (node (lf 3211615) (lf 108857557303334) (lf 3211615) (lf 3211615))) (node (node (lf 85232590831888008332066826) (lf 109962706092076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 981897982089117834) (lf 15033172044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317723713616) (lf 138002669486160) (lf 202317723713616) (lf 202317723713616)) (lf 10469212167)) (node (node (lf 56628540137507) (lf 109963242962996) (lf 56628540137507) (lf 56628540137507)) (node (lf 1761367) (lf 1117012562812010586) (lf 1761367) (lf 1761367)) (node (lf 210015244697710) (lf 114354578391048) (lf 210015244697710) (lf 210015244697710)) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 1008923970718318603) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 981883683269722164) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 134699569741832) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 5682263784414951669772) (lf 3449251) (lf 3449251))) (node (node (lf 253963) (lf 128653061865496) (lf 253963) (lf 253963)) (node (lf 1581239) (lf 109956263641146) (lf 1581239) (lf 1581239)) (node (lf 140752589668560) (lf 1130512368188047382) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 882787996242837526) (lf 3408183) (lf 3408183))) (node (node (lf 810733704834072708) (lf 126454307012636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630279) (lf 963875881829974080) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 16442064934) (lf 131407411962059) (lf 131407411962059)) (node (lf 3285391) (lf 891820491110137924) (lf 3285391) (lf 3285391))) (node (node (lf 103364630364300) (lf 8265105209906579554348) (lf 103364630364300) (lf 103364630364300)) (node (lf 7449731147) (lf 14362329174) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 134703731114058) (lf 2056419) (lf 2056419)) (lf 94567329153068))) (node (node (node (lf 872488965) (lf 1080990361923141639) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 7896071254737473241142) (lf 7449485359) (lf 7449485359)) (node (lf 52232909905947) (lf 16845881352) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 1116976278928293912) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 15704342586) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 134702926348314) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 1071941381092212762) (lf 3178821) (lf 3178821))) (node (node (lf 118209782145171) (lf 98967589650476) (lf 118209782145171) (lf 118209782145171)) (node (lf 1646665) (lf 9150666030031676768320) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 138000118186026) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473785) (lf 1071964470836396100) (lf 3473785) (lf 3473785))) (node (node (lf 999903581552459926) (lf 8634112148975479734316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 53331750395977) (lf 131956697071716) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 76971719622664) (lf 7986798679) (lf 7986798679)) (lf 126452897726522))) (node (node (node (lf 188423) (lf 94568200896536) (lf 188423) (lf 188423)) (node (lf 91882494649641645491191824) (lf 117659958689846) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332690034775) (lf 1130488178260787212) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 7305793435686459179020) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 819740899189112860) (lf 1204243) (lf 1204243)) (node (lf 175926222913568) (lf 1053968763756265530) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 16844718112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 130854635290660) (lf 3391821) (lf 3391821))) (node (node (lf 48929945329673) (lf 1053936877918699564) (lf 48929945329673) (lf 48929945329673)) (node (lf 14027399365) (lf 8265105225299742343240) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090831) (lf 138002668585008) (lf 132507192090831) (lf 132507192090831)) (lf 131950455947275)) (node (node (lf 3422904355) (lf 98961147248692) (lf 3422904355) (lf 3422904355)) (node (lf 1080987069898621072) (lf 1035945570495938646) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056411) (lf 5905842184) (lf 2056411) (lf 2056411)) (lf 1080973870792310856))) (node (node (node (lf 1400971) (lf 83567984459800) (lf 1400971) (lf 1400971)) (node (lf 1482805) (lf 9150611981338590085174) (lf 1482805) (lf 1482805)) (node (lf 1008928926708973726) (lf 134700106907668) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195179) (lf 999903580813770772) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 7896071240443822080028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 963875879145537600) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 16844718116) (lf 2040039) (lf 2040039)) (node (lf 3490145) (lf 93464394334250) (lf 3490145) (lf 3490145))) (node (node (lf 711654513434574986) (lf 900814491930394668) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8634058124478159274122) (lf 16107044940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177937) (lf 138004682752110) (lf 16175177937) (lf 16175177937)) (lf 1116978478823964700)) (node (node (lf 10847144912192639614982) (lf 12080218164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 52232641470487) (lf 1035951068054077536) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018081) (lf 114361960628232) (lf 17249018081) (lf 17249018081)) (lf 15033491552))))) (node (node (node (node (node (lf 155653) (lf 15435874311) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 123157382692916) (lf 58827831894059) (lf 58827831894059)) (node (lf 122609976631495) (lf 1080989263351119972) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 107758045659144) (lf 3162371) (lf 3162371))) (node (node (lf 81000834017446539126980612) (lf 105563317338136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058197) (lf 1035927978309894198) (lf 12685058197) (lf 12685058197)) (node (lf 6510338137) (lf 1130488178931875862) (lf 6510338137) (lf 6510338137)) (node (lf 3211569) (lf 909808494495481876) (lf 3211569) (lf 3211569))) (node (node (lf 29139004497941) (lf 8043681221830785957916) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 1116998268757835840) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 134703462531108) (lf 2040037) (lf 2040037)) (node (lf 3457381) (lf 108864402407472) (lf 3457381) (lf 3457381))) (node (node (lf 1286173) (lf 94566456328236) (lf 1286173) (lf 1286173)) (node (lf 42336231399437) (lf 1026943867054456908) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1103503967650562116) (lf 811059) (lf 811059)) (lf 981879282806915079))) (node (node (node (lf 1204359) (lf 1026943867054456839) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 1116991672091082804) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287234073) (lf 137999044263944) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 666609713886167052) (lf 3178761) (lf 3178761))) (node (node (lf 1187979) (lf 981868290106933272) (lf 1187979) (lf 1187979)) (node (lf 12953493657) (lf 109959619084346) (lf 12953493657) (lf 12953493657)) (node (lf 1859683) (lf 1130525562327777302) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 104463939665946) (lf 3391803) (lf 3391803))) (node (node (lf 47830836387863) (lf 8412679153700431380508) (lf 47830836387863) (lf 47830836387863)) (node (lf 98531217785703672605851654) (lf 1008911878103760960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 134703462531110) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441009) (lf 108864402554950) (lf 3441009) (lf 3441009))) (node (node (lf 2214846487) (lf 8486484153190006341676) (lf 2214846487) (lf 2214846487)) (node (lf 14027448519) (lf 131956025983066) (lf 14027448519) (lf 14027448519)) (node (lf 9224480056518695862450) (lf 1103503968455868496) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 900819990092513334))) (node (node (node (lf 2483134469) (lf 1080992560946429963) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 8855301946572114755638) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331868826) (lf 138002265882632) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277077) (lf 104463000141836) (lf 3277077) (lf 3277077))) (node (node (lf 1140957193) (lf 774704906270769180) (lf 1140957193) (lf 1140957193)) (node (lf 864795044384964764) (lf 117656200593466) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15772442787) (lf 1103492969715548186) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 12751405088) (lf 3227975) (lf 3227975))) (node (node (lf 7896026205551489900678) (lf 7379517379178834346028) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 44535120453641) (lf 1008916274136842312) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574767) (lf 1130517867088445482) (lf 69826572574767) (lf 69826572574767)) (lf 3416479)) (node (node (lf 35736342700049) (lf 9150638997438796218412) (lf 35736342700049) (lf 35736342700049)) (node (lf 101553901283135817486237712) (lf 136354877866086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781975) (lf 891794094777597960) (lf 16577781975) (lf 16577781975)) (lf 12885426183))) (node (node (node (lf 9739988966106397196292) (lf 774702707247513624) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959857203) (lf 128655075131446) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 1130496974353940492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 855768601528057876) (lf 3195173) (lf 3195173))) (node (node (lf 5570224147) (lf 819740902544556060) (lf 5570224147) (lf 5570224147)) (node (lf 5033730115) (lf 128651317035066) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 138001997414432) (lf 16040911047) (lf 16040911047)) (node (lf 3342675) (lf 12751077414) (lf 3342675) (lf 3342675))) (node (node (lf 10268893333) (lf 105564659515436) (lf 10268893333) (lf 10268893333)) (node (lf 58829979639883) (lf 1026930674659786824) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796782) (lf 138004682096688) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10201653272)) (node (node (lf 55528894341157) (lf 1116991671687921716) (lf 55528894341157) (lf 55528894341157)) (node (lf 12470404365078690807826) (lf 8855473103149164445786) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105581) (lf 108856349081608) (lf 2105581) (lf 2105581)) (lf 123151745384455)))) (node (node (node (node (lf 155659) (lf 16107044875) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 131953475846196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1108007568553951430) (lf 1053968765098475622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227907) (lf 999907975236206600) (lf 3227907) (lf 3227907))) (node (node (lf 702640716170477700) (lf 109961363914776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633159703) (lf 105558217064506) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690018337) (lf 1130496975025029142) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326257) (lf 82469277925398) (lf 3326257) (lf 3326257))) (node (node (lf 99516339626131) (lf 1026906483658948636) (lf 99516339626131) (lf 99516339626131)) (node (lf 11953832472922519257092) (lf 123158187999296) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2040009) (lf 138002668584996) (lf 2040009) (lf 2040009)) (node (lf 3424615) (lf 936856480001851440) (lf 3424615) (lf 3424615))) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 1695823) (lf 136347898544204) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1103496271203270726) (lf 2056437) (lf 2056437)) (lf 1035922481355735084))) (node (node (node (lf 1335435) (lf 1117015860944044043) (lf 1335435) (lf 1335435)) (node (lf 129753983303820) (lf 1008906378532044854) (lf 129753983303820) (lf 129753983303820)) (node (lf 12691792317210438467608) (lf 16844619784) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 1695889) (lf 8855464059666025971736) (lf 1695889) (lf 1695889)) (node (lf 2040001) (lf 131948912148538) (lf 2040001) (lf 2040001)) (node (lf 6778806307) (lf 134700509462554) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 9150593952646429409308) (lf 47832447049751) (lf 47832447049751)) (node (lf 127008023060679) (lf 1026926276613275712) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726117) (lf 138002668584998) (lf 15906726117) (lf 15906726117)) (node (lf 3391859) (lf 114361960693840) (lf 3391859) (lf 3391859))) (node (node (lf 6375596055) (lf 981879285223211052) (lf 6375596055) (lf 6375596055)) (node (lf 14966972619) (lf 126458870415456) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 134706147213400) (lf 8523817079) (lf 8523817079)) (lf 1080963973643681799))) (node (node (node (lf 4630814725) (lf 136348502573176) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605713) (lf 8043681236124437119030) (lf 35737416605713) (lf 35737416605713)) (node (lf 794715) (lf 16845045768) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 7453250294686092181516) (lf 3293463) (lf 3293463))) (node (node (lf 3288473609) (lf 98966515908636) (lf 3288473609) (lf 3288473609)) (node (lf 105565935485086) (lf 119855223881786) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848296484) (lf 1130525562596212762) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408201) (lf 111056580591648) (lf 3408201) (lf 3408201))) (node (node (lf 13745439023113) (lf 8633895976193365557292) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166948361) (lf 123158724870216) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324303) (lf 1130534359763107882) (lf 69826438324303) (lf 69826438324303)) (lf 3441023)) (node (node (lf 87046201075363972919820304) (lf 1116987274044571692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 123709085524113) (lf 15704506474) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 882787994900283400) (lf 2039929) (lf 2039929)) (lf 109960223096904))) (node (node (node (lf 9740205143287027277830) (lf 819738700165857304) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959840803) (lf 963870384271835190) (lf 3959840803) (lf 3959840803)) (node (lf 123710025195679) (lf 1103490769752735756) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 81369766297620) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 1008892084880883740) (lf 10403094675) (lf 10403094675)) (node (lf 5570650179) (lf 109964048269376) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720846534) (lf 16442392608) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277145) (lf 891820483057057830) (lf 3277145) (lf 3277145))) (node (node (lf 32437539397651) (lf 9150449846254446313516) (lf 32437539397651) (lf 32437539397651)) (node (lf 129207314800843) (lf 1117002667207360584) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 138001998397510) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116976279532273688)) (node (node (lf 10773348923200854310916) (lf 8043645206227906461748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698569923) (lf 1053962168028708954) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 12751077384) (lf 1941693) (lf 1941693)) (lf 136348770959436)))) (node (node (node (node (lf 548883) (lf 1106046) (lf 548883) (lf 548883)) (node (lf 1053937981860438154) (lf 8486484157588052852788) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1108007568553853078) (lf 9150666053121420951658) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 122052099637256) (lf 3293443) (lf 3293443))) (node (node (lf 139271) (lf 123155503644696) (lf 139271) (lf 139271)) (node (lf 12819292311) (lf 1080969471201902650) (lf 12819292311) (lf 12819292311)) (node (lf 53332287299617) (lf 1103489670912180246) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 891817189890899990) (lf 3473717) (lf 3473717))) (node (node (lf 702645114753925252) (lf 119857237147676) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545429098570) (lf 134706147213348) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 999907975236206640) (lf 3441003) (lf 3441003))) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 7449747535) (lf 128657222615126) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 1130534361642156102) (lf 2023651) (lf 2023651)) (lf 1116987274648551468))) (node (node (node (lf 1597603) (lf 1053968763756265479) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 6107586635) (lf 16442064904) (lf 6107586635) (lf 6107586635)) (node (lf 3162383) (lf 8781316788803793485836) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 9150638986443679940632) (lf 1302663) (lf 1302663)) (node (lf 172627285393434) (lf 15033172026) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504023779) (lf 1130496975293464602) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 104463940124698) (lf 3473729) (lf 3473729))) (node (node (lf 84023517546408279848181766) (lf 9150666010240467468316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8486430125394151096454) (lf 1035933475868033088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 138003608223782) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 891820484265033796) (lf 3408249) (lf 3408249))) (node (node (lf 12819095703) (lf 8634103141776224976940) (lf 12819095703) (lf 12819095703)) (node (lf 16040845519) (lf 15033417824) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 76967961526280) (lf 8523800679) (lf 8523800679)) (lf 475147))) (node (node (node (lf 107762072780933) (lf 6715389545532692463640) (lf 107762072780933) (lf 107762072780933)) (node (lf 11215908654132681342992) (lf 1080963973643862070) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794653) (lf 1103463281961631756) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 891817189219811340) (lf 3244315) (lf 3244315))) (node (node (lf 5436219409) (lf 819740897981153308) (lf 5436219409) (lf 5436219409)) (node (lf 175926222913568) (lf 123153758814266) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365639) (lf 16844636192) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 5905973284) (lf 3195211) (lf 3195211))) (node (node (lf 48929945346057) (lf 981879282807029804) (lf 48929945346057) (lf 48929945346057)) (node (lf 114912455614661) (lf 131954818023496) (lf 114912455614661) (lf 114912455614661)) (node (lf 110620845065368920025317422) (lf 134703462531120) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 109960223064075)) (node (node (lf 2885984291) (lf 9150404814656219037748) (lf 2885984291) (lf 2885984291)) (node (lf 1080978823360086160) (lf 9150566962934502342742) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 25233924184) (lf 107756703186952) (lf 25233924184) (lf 25233924184)) (lf 1026930675263766600))) (node (node (node (lf 614411) (lf 8412535036313332006936) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 8412724203990356328502) (lf 12282388643) (lf 12282388643)) (node (lf 122610245099679) (lf 1130534357749841932) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309863) (lf 81369766428692) (lf 3309863) (lf 3309863))) (node (node (lf 12013723795) (lf 85770363158556) (lf 12013723795) (lf 12013723795)) (node (lf 14161584323) (lf 8855337980866691924032) (lf 14161584323) (lf 14161584323)) (node (lf 16175128777) (lf 138004682096672) (lf 16175128777) (lf 16175128777)) (node (lf 3277151) (lf 999907975236206630) (lf 3277151) (lf 3277151))) (node (node (lf 85232590957989897410068490) (lf 8043681230626878980140) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1053955576127045770) (lf 15301640268) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317723713584) (lf 16443228248) (lf 202317723713584) (lf 202317723713584)) (lf 10469212171)) (node (node (lf 56628540203047) (lf 8043681235024925491252) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232775721031) (lf 9150612004428334268512) (lf 52232775721031) (lf 52232775721031)) (node (lf 210015244697694) (lf 5905973256) (lf 210015244697694) (lf 210015244697694)) (lf 14362001419)))) (node (node (node (node (lf 1138821) (lf 1035945571099918422) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1026919679543509044) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882121) (lf 137998104625160) (lf 66526426882121) (lf 66526426882121)) (node (lf 3482023) (lf 666609712812425228) (lf 3482023) (lf 3482023))) (node (node (lf 385055) (lf 131951596797976) (lf 385055) (lf 385055)) (node (lf 16711688375) (lf 13422362682) (lf 16711688375) (lf 16711688375)) (node (lf 15101313232) (lf 1130514567211335702) (lf 15101313232) (lf 15101313232)) (node (lf 3424567) (lf 7674737329858134196246) (lf 3424567) (lf 3424567))) (node (node (lf 810733705035423876) (lf 128653330300956) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 56630151028807) (lf 8265123235300205346880) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 16844718118) (lf 131407411962027) (lf 131407411962027)) (node (lf 3309935) (lf 936856487383924804) (lf 3309935) (lf 3309935))) (node (node (lf 846763051944411276) (lf 8412679162496524402732) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6375989319) (lf 123159932829786) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 138002265997386) (lf 2056403) (lf 2056403)) (lf 12080021511))) (node (node (node (lf 1409359877) (lf 1080990363466727526) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 8265006136212335362102) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 134703328296968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 855768600991186956) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 12953559197) (lf 16107044922) (lf 12953559197) (lf 12953559197)) (node (lf 15772475619) (lf 138001461231642) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 108856349081632) (lf 3195205) (lf 3195205))) (node (node (lf 118209782210711) (lf 8043591158634331406380) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120453701) (lf 1080969472141819968) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929871) (lf 138001461362730) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506553) (lf 936857580050448454) (lf 3506553) (lf 3506553))) (node (node (lf 18144022470681) (lf 8855473077860397006892) (lf 18144022470681) (lf 18144022470681)) (node (lf 62127843418185) (lf 136354743648356) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 675621309442588680) (lf 7986798647) (lf 7986798647)) (lf 128652189450298))) (node (node (node (lf 319495) (lf 8043555118842196099096) (lf 319495) (lf 319495)) (node (lf 11216124835161333678096) (lf 119858981978166) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701915) (lf 134699569905676) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 891789697939456012) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (node (lf 12953575613) (lf 1080990361923141690) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012121219142) (lf 16443228192) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 107758045659172) (lf 3178833) (lf 3178833))) (node (node (lf 48930482233353) (lf 1080958476085575724) (lf 48930482233353) (lf 48930482233353)) (node (lf 114362699792580) (lf 9150566955237920948296) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507192090799) (lf 16442392624) (lf 132507192090799) (lf 132507192090799)) (lf 136348502523915)) (node (node (lf 12013887651) (lf 12080070708) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 9150639020528540401750) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 12750979080) (lf 2105595) (lf 2105595)) (lf 1117002667811340360))) (node (node (node (lf 1663115) (lf 10201022488) (lf 1663115) (lf 1663115)) (node (lf 29140480991253) (lf 1026920779055136822) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008928926708908190) (lf 134702926299156) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 8043645193033766928412) (lf 1220629) (lf 1220629)) (node (lf 15235342531) (lf 981890277923455040) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 16443228196) (lf 1892553) (lf 1892553)) (node (lf 3514795) (lf 104465013866538) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 11543347244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535388921925) (lf 16643981388) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952529) (lf 1103490773510832196) (lf 17248952529) (lf 17248952529)) (lf 85770362912779)) (node (node (lf 10847144912193109417990) (lf 1008905279020564532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834326425623) (lf 1117015861346893920) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952545) (lf 12751405064) (lf 17248952545) (lf 17248952545)) (lf 15033171979))))) (node (node (node (node (node (lf 286725) (lf 15435874315) (lf 286725) (lf 286725)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (node (lf 122609976533143) (lf 1117018060370149476) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 1071964470836232200) (lf 3187075) (lf 3187075))) (node (node (lf 95118293082253) (lf 8265006119719660945432) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098981675319574676) (lf 9150666024534118629430) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510338129) (lf 137998775877654) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 1071938082557329428) (lf 3244337) (lf 3244337))) (node (node (lf 29138736029701) (lf 8265042150715703230492) (lf 29138736029701) (lf 29138736029701)) (node (lf 55530236715075) (lf 105561572606016) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876169) (lf 138001997414436) (lf 1876169) (lf 1876169)) (node (lf 3539301) (lf 12751405104) (lf 3539301) (lf 3539301))) (node (node (lf 18143888236565) (lf 117659287601196) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436448837) (lf 1117015860944044108) (lf 5436448837) (lf 5436448837)) (node (lf 679987) (lf 1103512763743715396) (lf 679987) (lf 679987)) (lf 981879286095626284))) (node (node (node (lf 1335431) (lf 1026943867054456843) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 900819985864540214) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769369) (lf 16441933832) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 855765302456254476) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 8412724187497681911832) (lf 1187975) (lf 1187975)) (node (lf 1482905) (lf 622650) (lf 1482905) (lf 1482905)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 891797393312579610) (lf 3440955) (lf 3440955))) (node (node (lf 47832447000599) (lf 8412697168098940895260) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217821732469624815622) (lf 8634103152771341254720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224435015574619766954) (lf 138001997414438) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3457393) (lf 999907981678854214) (lf 3457393) (lf 3457393))) (node (node (lf 6375612447) (lf 8634058105779951190060) (lf 6375612447) (lf 6375612447)) (node (lf 14966989007) (lf 136354072559706) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 1130525566220091472) (lf 2040053) (lf 2040053)) (lf 12214919222))) (node (node (node (lf 4630618117) (lf 1117021359777448042) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 9150449851752004452406) (lf 16040583343) (lf 16040583343)) (node (lf 1126021967331803290) (lf 134704133701640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162391) (lf 891789696731185164) (lf 3162391) (lf 3162391))) (node (node (lf 2214731789) (lf 6715425576528734748700) (lf 2214731789) (lf 2214731789)) (node (lf 864796144030826654) (lf 1008926169741606970) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 1130514567479771162) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 891820483057057824) (lf 3260743) (lf 3260743))) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 48933166964745) (lf 109959619117128) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 138000118513706) (lf 69826438324327) (lf 69826438324327)) (lf 3359103)) (node (node (lf 53330676293657) (lf 1053936879261270060) (lf 53330676293657) (lf 53330676293657)) (node (lf 101553901350691461298454544) (lf 15436071014) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 81369766199304) (lf 16577781943) (lf 16577781943)) (lf 12886007872))) (node (node (node (lf 79791760533807327459983364) (lf 810731499703140376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557187619) (lf 131953610063926) (lf 3557187619) (lf 3557187619)) (node (lf 105785658223678075989245982) (lf 137998104920076) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227941) (lf 693635712381304852) (lf 3227941) (lf 3227941))) (node (node (lf 3422773267) (lf 900805692213379100) (lf 3422773267) (lf 3422773267)) (node (lf 5570601027) (lf 1117024657037197370) (lf 5570601027) (lf 5570601027)) (node (lf 16577781959) (lf 138002265882656) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 107764890763302) (lf 3359063) (lf 3359063))) (node (node (lf 10268885140) (lf 8043645201829859950636) (lf 10268885140) (lf 10268885140)) (node (lf 99739700883462732043010058) (lf 8855473093253559795784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 134703329296452) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10201686040)) (node (node (lf 55528894275589) (lf 98964502691892) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698602707) (lf 1035947769519194202) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 5905891336) (lf 2105533) (lf 2105533)) (lf 123151745384459)))) (node (node (node (node (lf 286731) (lf 16643981319) (lf 286731) (lf 286731)) (node (lf 129204361732267) (lf 136351522422836) (lf 129204361732267) (lf 129204361732267)) (node (lf 999917328870719638) (lf 9150666050922397696102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3252619) (lf 111056580591624) (lf 3252619) (lf 3252619))) (node (node (lf 774698310208405636) (lf 10201169944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759362289702) (lf 12885426234) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332689952801) (lf 137998776008726) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 82469277958166) (lf 3375413) (lf 3375413))) (node (node (lf 86321931657349) (lf 1116978477548535836) (lf 86321931657349) (lf 86321931657349)) (node (lf 125357748953282) (lf 125357211287616) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117024664420122824) (lf 16442392612) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3457383) (lf 107758045659184) (lf 3457383) (lf 3457383))) (node (node (lf 1946378261) (lf 126455380754476) (lf 1946378261) (lf 1946378261)) (node (lf 5436465227) (lf 123159664394326) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1130517868967493702) (lf 2007267) (lf 2007267)) (lf 1035922481624170540))) (node (node (node (lf 1597579) (lf 1035953267681312868) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 1026920777309962294) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12691900407449987498008) (lf 16441982984) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217))) (node (node (lf 1302667) (lf 1026904286380720152) (lf 1302667) (lf 1302667)) (node (lf 2039961) (lf 8456339514) (lf 2039961) (lf 2039961)) (node (lf 7181492323) (lf 137999044345882) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 765696604954247194) (lf 3375425) (lf 3375425))) (node (node (lf 84022336846697872777953286) (lf 1008892086894460956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 127008023044291) (lf 8634112159970596012096) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726061) (lf 16442392614) (lf 15906726061) (lf 15906726061)) (node (lf 3424627) (lf 1071971073275052112) (lf 3424627) (lf 3424627))) (node (node (lf 10671579287) (lf 8412724198492798189612) (lf 10671579287) (lf 10671579287)) (node (lf 16040714443) (lf 128657893703776) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 138004682096728) (lf 8121147495) (lf 8121147495)) (lf 1080963973643681803))) (node (node (node (lf 10000375941) (lf 702645108646051864) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 8855337975369133785142) (lf 62126769446957) (lf 62126769446957)) (node (lf 745549) (lf 134705073340424) (lf 745549) (lf 745549)) (node (lf 3326231) (lf 765688908372852748) (lf 3326231) (lf 3326231))) (node (node (lf 5435957257) (lf 8264952078723155656732) (lf 5435957257) (lf 5435957257)) (node (lf 864796144030826654) (lf 1026943867054456890) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676933) (lf 1103512760925143066) (lf 15906676933) (lf 15906676933)) (node (lf 3424585) (lf 114355115524128) (lf 3424585) (lf 3424585))) (node (node (lf 48929945346069) (lf 819749698637578284) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852041) (lf 125357748158536) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324271) (lf 16443228208) (lf 69826438324271) (lf 69826438324271)) (lf 3473791)) (node (node (lf 87046201075363972919787536) (lf 7379517383576880857140) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 132506252353681) (lf 136355548954736) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 891795194289242120) (lf 206716307161176) (lf 206716307161176)) (lf 13422878792))) (node (node (node (lf 106507) (lf 100065759117336) (lf 106507) (lf 106507)) (node (lf 3959840787) (lf 8412697182392592056374) (lf 3959840787) (lf 3959840787)) (node (lf 123710025162959) (lf 1130512367516958732) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211559) (lf 81369766330388) (lf 3211559) (lf 3211559))) (node (node (lf 12013707411) (lf 1026906483658801180) (lf 12013707411) (lf 12013707411)) (node (lf 6644392003) (lf 7896107289032050409536) (lf 6644392003) (lf 6644392003)) (node (lf 16711999717) (lf 16845045792) (lf 16711999717) (lf 16711999717)) (node (lf 3342681) (lf 107758045659174) (lf 3342681) (lf 3342681))) (node (node (lf 50031738724379) (lf 864785694911365164) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314768067) (lf 14362001484) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 134703731949642) (lf 1974385) (lf 1974385)) (lf 83571944439832)) (node (node (lf 10773348927598900822020) (lf 864790092957876276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698569875) (lf 9150666044325327929434) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936815292) (lf 107756703318024) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 8456339467)))) (node (node (node (node (lf 548899) (lf 1032203) (lf 548899) (lf 548899)) (node (lf 1053936882281627786) (lf 8634058110177997701172) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076798001593970114710) (lf 1117021358905032810) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 130849266401288) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (node (lf 135802505322647) (lf 1116998268757737530) (lf 135802505322647) (lf 135802505322647)) (node (lf 12986944728738332016672) (lf 1130511268676403222) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522869) (lf 104463671689238) (lf 3522869) (lf 3522869))) (node (node (lf 810733705035423890) (lf 123155772080156) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 125357547602052) (lf 136352327729216) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630363545429098538) (lf 138004682096676) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 114355115524144) (lf 3457387) (lf 3457387))) (node (node (lf 86321998758028) (lf 11543756844) (lf 86321998758028) (lf 86321998758028)) (node (lf 5302214727) (lf 131955757547606) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 1103496271471706186) (lf 2023635) (lf 2023635)) (lf 1116987274916986924))) (node (node (node (lf 7158066364012550996100) (lf 1053968765702455398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 864791189114060854) (lf 3288719403) (lf 3288719403)) (node (lf 6107586587) (lf 16844718088) (lf 6107586587) (lf 6107586587)) (node (lf 3211535) (lf 7305586270103599759372) (lf 3211535) (lf 3211535))) (node (node (lf 1433735) (lf 9150666008041444212760) (lf 1433735) (lf 1433735)) (node (lf 172627285327898) (lf 15301640250) (lf 172627285327898) (lf 172627285327898)) (node (lf 15772459235) (lf 134700509560858) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 891797394520850458) (lf 3522881) (lf 3522881))) (node (node (lf 84023517546408279781031942) (lf 1116978477951549468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8486466157489772093574) (lf 9150639008433912496192) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 134706147213350) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 936856480538820676) (lf 3424633) (lf 3424633))) (node (node (lf 14966579351) (lf 9150611975841031946284) (lf 14966579351) (lf 14966579351)) (node (lf 1712209) (lf 126459138850916) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 882782497342062600) (lf 8523800663) (lf 8523800663)) (lf 123151745236999))) (node (node (node (lf 1105927) (lf 774702702684110872) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678124) (lf 1116992771199696950) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 630813) (lf 1130484879725854732) (lf 630813) (lf 630813)) (node (lf 3277083) (lf 909831587729326092) (lf 3277083) (lf 3277083))) (node (node (lf 14026940557) (lf 7084369465202851627036) (lf 14026940557) (lf 14026940557)) (node (lf 21475369008) (lf 1053967664244621370) (lf 21475369008) (lf 21475369008)) (node (lf 61029808365607) (lf 138000118136864) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 107764890763300) (lf 3244363) (lf 3244363))) (node (node (lf 18143619751945) (lf 1026915279751823404) (lf 18143619751945) (lf 18143619751945)) (node (lf 13490512069) (lf 136352864600136) (lf 13490512069) (lf 13490512069)) (node (lf 110621361574202983892762670) (lf 138001997414448) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 117656804573195)) (node (node (lf 2886000675) (lf 819754096684089396) (lf 2886000675) (lf 2886000675)) (node (lf 1080987069898670224) (lf 8855464093750886432854) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2040055) (lf 108856349032456) (lf 2040055) (lf 2040055)) (lf 1035937874518523976))) (node (node (node (lf 1155211) (lf 8855256894083166552088) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926708973774) (lf 134700106809364) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326247) (lf 882809990501924884) (lf 3326247) (lf 3326247))) (node (node (lf 14161207443) (lf 864776895462899740) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 16844636196) (lf 1974503) (lf 1974503)) (node (lf 3318163) (lf 114355115524134) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 8486403088396713525292) (lf 120407194837147) (lf 120407194837147)) (node (lf 1053962173398212746) (lf 15435874380) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 202317723467824) (lf 16845881432) (lf 202317723467824) (lf 202317723467824)) (lf 10470121500)) (node (node (lf 10846928735012479320070) (lf 8486403092794760036404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 52232775720983) (lf 1026943868799320160) (lf 52232775720983) (lf 52232775720983)) (node (lf 210015244632158) (lf 107764890763272) (lf 210015244632158) (lf 210015244632158)) (lf 14630871130)))) (node (node (node (node (lf 1204357) (lf 1117010364392734806) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1035926878798266420) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106505241) (lf 134700240912392) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 666609713080860684) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (node (lf 1499289) (lf 1008916274136809530) (lf 1499289) (lf 1499289)) (node (lf 17181712606) (lf 1130517865746268182) (lf 17181712606) (lf 17181712606)) (node (lf 3473719) (lf 891795195497594902) (lf 3473719) (lf 3473719))) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 56630687899719) (lf 8412697187890150195264) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 16443228198) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342703) (lf 107764890927172) (lf 3342703) (lf 3342703))) (node (node (lf 103364630315148) (lf 9150548925446248644652) (lf 103364630315148) (lf 103364630315148)) (node (lf 7449731143) (lf 125358956118106) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 1130525565817438282) (lf 1859795) (lf 1859795)) (lf 12080701492))) (node (node (node (lf 2483101701) (lf 1117019160485757030) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 8412580088802280210486) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 134703462531080) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223))) (node (node (lf 1695919) (lf 8043555121041219354652) (lf 1695919) (lf 1695919)) (node (lf 12685058221) (lf 16643981370) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 1103489671180615706) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 909820588183601184) (lf 3342661) (lf 3342661))) (node (node (lf 6715326495144419672198) (lf 8855247897879028072492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 48933166964805) (lf 1116998269160849472) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 1130511270018580522) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539321) (lf 999907975236354118) (lf 3539321) (lf 3539321))) (node (node (lf 35736342749213) (lf 9150620983040286703660) (lf 35736342749213) (lf 35736342749213)) (node (lf 62128917192781) (lf 15301853284) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 81366008102920) (lf 7986667575) (lf 7986667575)) (lf 136347495383051))) (node (node (node (lf 581639) (lf 8412490000317058220056) (lf 581639) (lf 581639)) (node (lf 11216124835161333661712) (lf 123157516910646) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 69825498701911) (lf 137998104789004) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 8191246158425383026700) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 8043600157037493141532) (lf 1812111379) (lf 1812111379)) (node (lf 140750441922748) (lf 1117019159478976570) (lf 140750441922748) (lf 140750441922748)) (node (lf 13208400242012121219110) (lf 16845881376) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244369) (lf 936857579513495588) (lf 3244369) (lf 3244369))) (node (node (lf 10330573015638421454868) (lf 1116987273641410604) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1663051) (lf 981894678385999944) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 16845045808) (lf 131407411994831) (lf 131407411994831)) (lf 9060728843)) (node (node (lf 15235113123) (lf 981883680853540916) (lf 15235113123) (lf 15235113123)) (node (lf 6107619411) (lf 8634103167064992415834) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 108856349065224) (lf 2056429) (lf 2056429)) (lf 109960223506504))) (node (node (node (lf 1155085) (lf 1035911484024504344) (lf 1155085) (lf 1155085)) (node (lf 169328347856932) (lf 8634112154473037873206) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008928926440472734) (lf 138001461182484) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260715) (lf 882786896731209748) (lf 3260715) (lf 3260715))) (node (node (lf 15944596496403) (lf 8265006121918684200988) (lf 15944596496403) (lf 15944596496403)) (node (lf 14161633475) (lf 1008911876090331200) (lf 14161633475) (lf 14161633475)) (node (lf 16175112393) (lf 16845881380) (lf 16175112393) (lf 16175112393)) (node (lf 3375461) (lf 882798991359115306) (lf 3375461) (lf 3375461))) (node (node (lf 981871590655615114) (lf 981879282807177260) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5436448843) (lf 1032268) (lf 5436448843) (lf 5436448843)) (node (lf 1153054011731837136) (lf 1103492972534120516) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 819749693805658119)) (node (node (lf 88859811120685952352403462) (lf 98964502839348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232641372183) (lf 8855473108646722584676) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 130854635290632) (lf 17248952513) (lf 17248952513)) (lf 15301640199))))))
set_option maxRecDepth 524288 in
private def p27894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177c2ec822b04860864018879519a201c4052899b1f59029612185d918a601dc10c8027014a0e3439380c1037236c27d6c23900ba028c4e2863905a6183c1648671051207da7abc58d05a60a241644f5180ee0232230c4610cd936a612a8f7703ed36263a0866c9a9b0b4414d82cc98a725e40e649ab8e86194a4bcc5e10bbe08ca052c1cd0bc2177c11981cd015202ac1668d6505a602b4052821b0bb6176406b83771b5233d46298da11ea2016403a8d39047225e24d0c7410d8126660b980a30ca622fe3a1863690bb196c0e5417f80f205fa0e6cd650d4235340e6821d1a2d1e6607180a30c6a18dc31c86070c16183c32d86530c92072c0b9845b02611e560d889828c2703447a8805d0392196c32f86610c0e183c30986350cda18a434480a303f201b4032825d09a60c741dc80411b2a36a423d8d888f0f04bc03285038c8e11863a0862487bf1974165c7430c85073616583df039a0b2414a85db059626b41ef81cd05923e743508d4d194e1e54150829f0b6e26ac42e85f31e9e3d2a1efc5db0f0e17642ce8593015206e40da81b11b62329c45f8da11ef20f7a0e6c2d30d4207346a643df9b2a105c1ff899885973e743508d4d00e6176423087990f3625844e3820513420b2c1698fad015602fc7de42cb85920a543508d4d08c2268416485d9138e25847ce85030596329c3ca82a105320a7c1ef89cd128221942d88f4b04ca3d5c39987490e5526862ed85d90b3a164c0dc81b5036236c46538cd1087a36847bc89a11b293eb63508d4d08c20b4c3508d4d12c217644e382050f323e740398d651f8206e46d88cf50e4e03444e249a1882e0ffc4d046a18bb201ec7d6446188c20b4c35081cd9f3a01cc7d780ab016202fc11a8d391aca01740e64faf85a60b441448d3900ba075c11e81f70cda181c3418d6504aa35944cdc0cd18a511867d886a11f3a176c65384611b62266c16680bf048612046a683f30f2b3eec06d80e30f29266e653805b0d423e74169899b015602c405f8235048635946a680730399266e3508fc088c3329c02d86a11f3a176c230899b00ea10f4668807903063ebc06d8d4d1f760b4c7df8fc185360b427dfc0791f3a02ac05f82351f7b07346b24fbb80b60b241668289046a04dc69c864d03ae07dc7dcc6170ce9266e22e846108b21a842ee85db0bb216742c98da100fa3de420b899b086633440c1803306f63ede1d184a09f6b1d2c389c7450e253ece33a80a30c2e18f27d8c295059136be2ed8dae9f5f17647d6c24304293e7667a8f518342176c0d181a519a2329c641c0791b5d16360eb81f68a07140c16486230b1a02c405d80bf046a090c69c8d651a9a01740398c831ea233440d18cf49ea3176c0c180f319ea06946534daf81e6060a641c2d3039b073467a49c584aa26c6051899f8d0626763a0863492f3176c2ec80d504aa1a0c303863501460e3c1c88710839b176c06882550d061a2430386130c6a198405187271b6211f424181cd030a25e40bf8cd08b1b140c31185df0bb617642cd858d05a202bc05e81b9036236c445f8da106f60bcc26848bf99a233d44bc85e10bb610f445f819b0332013c0474979830a061c0c48c8318ea2526027808a8e4f176c2ec839d07321c466ca8f791b41188e054861d81560b4230dc61d0e4d17de2d68f9d0be5140e4a485d90a0a27144a485030a022722281c5db129226ac4e685030b3a164c30d85730e42188c38887470bee17cc22c84610b02267c28a8411087a06d409d87959306334230dc79512f236bc1a18349078236546c489b109e2186a281c5031329260e2ed895780f2060a4a4c99710bf16b47a8461b85e2177423d83350762126a165c2cb052a186a165c5db134617644da82cb1ef236841b189828597329c6d7859d0b26104c6ca83f913390b2616580bb0591186e2ed89a310be02ec30d82ca90bf0b44350c1b9036236c42198cd08c3725244dc85b90be6255c1358daf0e9a186c34e82ab052233d40a9885e8c4318843504f8d9f1a1a8a7d5cf971f3b3e743a34fa98b5e173a7d3c5ad0be93e267c486a29f4b09942e98fa385023e8639a86918e8a1a427cfc7370c361acc16b4f9d8c461ccc2e94f9b8b5a174a7ccc6230d5d3e5e2dc85f49f2b188c35782d89f270b641488f918d5e1a663a486988d271a4c16c861b0d653e3e3a38f8d8e921a3a7c5c26305011cbe09382908ca31cbc2c4461f8c3e19427c4c7490e653e1e1e784a29f0b186c34e82908dcf1d243734f838e721a4a7c0c30d00321aec3a086049eff17c42b983db8e8e1d2439043d187a202b41ed4f7d8b720a3a7bdc01f00660c4207dc407080a03ea2cbc2f90b2d3de603e83ab05f20dea7bbc66d0e821a0a23cc3b1036e101c23c4f75857617ba7b9c71b0c953dc619a8f6f89c6139c2d24f6d816602e401b440f8b8a103c03183ab06693dae03183ab06653da61da80c09ecf16542cf84108de31d043784f65874e0f627b1c6c10e821b722cbc07d07560dca20ac4150b2e103a7b0c4990bdd3d7e03e82f31ebd11ee1d2806306aa0bc419a447788f602f423b4f5f87460dca7aec2bd0bdd3d6e2e884cb1eb31cd4380c7450e013d5e25485889eab0f241e680c09ea716b427685371ea317442f98f4f8e663d363a487469e9716c421085d29e9316cc2e94f47849e15da7a2c26b0565) (q (ReplayFast.packedGroup 6 0x1a0c338825103ee0a2416482d304ba14fc29c8bec84a3074c67c4207836a26f4052879b0476176c2ec82071ef226ec1288fdf1a32352465a8d43074201d462d805d036a26ec6a481ab1386028c4e2863905a6183c1648671051207f24e1c1b51376352421e81ab00ea01744e180a318b7033461949c3843601d402e86370c72182c30786530daa19c40fe81f90512004c00b862305a205cc1b380b1030a02040488c6484a306d410389bb137a02943cd823b04a21e3c2898c0d1966270c69a4c0d80e601740eb8c37041619bc604c7430cf5270e052879b040e06d4128878f0a2608042f085df0bb6176421e88218456269a3c7c073036a26ec2ec85db1ef226f46638d2b1b3e06ac0eb83a118bd094603989bb0bb2176c7bc89bd047608743c782511042331c6958d9f0356017461b83a11f6520d67d786709043176c2ec85131a2620d402e8c09104120d61cd8d1300e6270c31c80a30356069c655408f81ae023a3c7c9bb137a08ec3c7839b0a26155438c860f0ce220d469a884380ba30da41ac5db0bb2210c27b8835181a2f8a421c5db0bb2210c5f48c0d986e302621e8cb28f1f01cc4dd85d90bb63de44de823b198e34ac6cf805d186e0e840d586710c1e18e405180d50f1e36624ddc3b11fa91e3e2ec85db1ef226f4663823b074a3f546cf83a10356316c0514207836a26f4052879b0476177c2ee859b0b2613b46a3878f040e087460489bb0afe3f1460685131a1530367ce8fd10bb617645f185550e32183c3388c37196610e46954c09843a01cc7e8823b0bb617647f68251040630345f185431812028c0b88cae98133f4431c89c38c1e19c461b8cf6937717644e18c08840f17842ef8d47040208ac10347938a762f9a103c78f1a8e01cc2c9859b09da06d44de879b014a177c2ee85db0bb226944ac89bb13821e4c10385130a9a15fc7e28d2b198e05c462fcfad18b70344673478f9a8e01cc7e885930b3613b40da89bd014a1e6c11d85e112f2066c7f78c5b043e03247e780bf0f1d316e0398c6318b6317c61b80d103463eca3c7c5db0bb21e3c4d2895913762304289816f06ee331a7f7c5db0bb20e347ce8fe180fa0dda3c9c5d91376270429d87929f9f08ec2ed85d9134a25644dd89c10a763f3a6a3cfd1014a1e6c11d8fdf1a323504619839f019a3f846328d471fd53f867f78fdf1866350403b8fe1068a0d046a28d3f01ae01440474fef9fbe30cc6a089791fc2351e1a38d469fdb1764570853b15b53fae01d861700d207e431280170c0e1b041924fe987460dda7e2c3a31f893f9e06880cd18513e761cd839f1b15185e33686750c0e185c31286c91f393f867ef80771fa2164c2cd84ed036a26f4052879b047634646a08c33073e03347f080d71fce02fc7e28d4305d20c9436086c90c0e185c312867500d2001c0fc4fe7836a26f465a8d6500c20b440608289074e07f46a4867103563f963078fe38c72028a7f0c5df0bba15fc7ed4fdf836a090c7eec29505a13f6e69c823b0bb6359465a8d411a8a30cc1cf857117ca2b740b880a30c6a18e4303860f0c4a1b147cecf9d00d13f6639886c49f9f06d44de82cd05a20b4c144825d0d06181c31a866d014607f47e74fd78cea1bdc3644fd38bb2302456e820304b13f4602e805f1a4d3f2e039823b0bb617647e583950ae230245f28add0406096434186070c6a19b40518c371f9f05c46594fcb8bb634b46c78c37073e19d430b86c9064a0ca417483f31b320eb42404fc783a2086261bc1d703f11e6e61b879a9abf0fd46af4fc580ee36be2ed85d906ed30de61b80cb19b5270e1018adc8f3702944e18d1d04821e6c0d081b5036232e40388fc48f371e6c03b8d1d014a3f447e98d3b1a9a02dc05f8daf1f8e3f2a6d7c1d71386090402e85db0bb226f465c8daf03f2134c26d8d571ef23f3c6ac80a30a2618dc30586d51faa358421e8bed06d614fc1708be90a160cd27eac5db1f9936be4e1824100ba19c430786391b5e028a7e9c2431a993f462ec807100e632e469d8983048600c410c4fcb938609047e24fc980ba17640fb858d03a234ec12182189f8f01dc6d7479b814a270c68e824100ba25e463386a100de34ec3cd8fc71f963f2405182d1016236be66d81a3034a32e46d78c8e9f9f176c4de8cb9035635847e6c40709013f2e0eb806f048201742ed85d90c6e18e4305860f0cf619c40fc84db1aae3de46ac85130416088467d4fc79f8e319a3cdcd1d12f21a8469d81d718ce02944e1824100ba0a240fb86710c1e18e43cd8fc980de06847e4479b9a3a25e43508d3b03ae090402e828903ee19c4307863918ce01bc4e1879b1f93028c7e3c0c719b5270e2ed85d907360e7c6ac8f791aad1e6e3cd89bd1972068c66d49bd80f236ba3cdcc8f034a336a3c9c5d9137a3f1c4e1478f8bb21e6c3c985470f1d3f1e2a389ca9f8b336c67d8c37133a323a7e1cf791b253f060328005025d096e12d80a29f7f1d0c3424fbd80fa0e8c0604fbb8e6219227d8c6491f5f1cc431c425b8c7a096c345c6170d153e7600483249acb01c40398cb49a7303540668c489a2f01dc0474d03996a06a46464c538e82191a3ccc05b0f31267602d803f019605444cdc0650146267431247278e36195a1aacd03185a0d0468341cd86aa0c4a052cf9d1aca345c69c81d318a601dc0e6821b0bc2) (ReplayFast.packedGroup 6 0x15440ff467b8416028c45f867a8cf31d0433c47198bb617646a18f791a811a8603d82430bb2085410c821b03a23eb2307c8350b19181e398867089ab197c1aac7310c51095e02e8820840f05440e4413780b6028c7d8813683b3076426a8d2b014a1e6c10383551a3201cc2ec85db1ef2349c1cf8c8b0476095c66a44d98e921a8a1aac07d0bb617641218219006a0dec05e8d4c83b3017426c84d5040e02943cd823b0bb617640ec8f79193a342c62281d3019a00fc1aa860f04b214e40fc866d0c0e1894350460f80ba1a1c30786290d4301940a88ce686ab086c10e86a11a85076602e84d5040e02943cd823b0bbe17742cd859309da1c6441c8d0b1a0e30b44bc839f09b60d542bf8d0d0ae20d145b386170a0e14340fc81fd17fe303c0ec828d1eb50d566168d0700ba176c7e28f5f18c20d547f54839814a1e6c26a805d0476074c41c8c4504a23e746c580cd03f2185c458c3471b3920e6052879b040e135438c8bed09b2177c2ee88b109b614e42a38c41136220e42bf49b1936222e2458c79b12f2074c2c9859b09da0174052823b03f219b430386251162310401f8065136305446724979819a032469c8fc5183922c6052839f0cda181c341807d0bb617644588fe9014a1e6c11d85df0bba15fc624857104b23f4c10d86a1186522c633686070c4a00fc30b8065068a0544675883980fa176c2ec8fe88e33017411d85db193a32246108c9b03a603341cf84db03f2185c1a28341193e3d7c64b44d98f361354458820709b202942ec89790e32350c695807b0486085410c82cd0436074467381a1037206c40688d9f198e0e840388fac8e33016c1648289014a08ec2ed85d90b36164c03e8f7909da26c405f824306f634646a08033073e136c3ca8b2f107207f468186710c1e18e438c80a304a615524d8c5d90bb63de403e859d0b260b3405e81b906f6105c01a8219136234624bcc5db0bb23274646807d048608641668035017a0dea458c4d5040e176c2ec84d911623274646807d17b122c626c84d5040e1e6c05285db0bb2166c2c9897900fa3de427688b11a322f661218219006a0dec14d8a7f817a0b42458c5d90bb63de403e805b04762fb414d8bd9017e090c1bd8d4119ae00cc170839f09b603440d2879514fe22c4093832b0d8a35947f24bd98bb2176c7bc807d0b3a164c16880bd03720dec20b8035043226c66a08d4909b60ffc5ec49798bb2350c695807b0486085410c821b006207446738795053603440d28cc705a201c40dc8fad0742367a305c5db0bb23f8226cc07309aa081c052879b0476176c2ec84d91a56322c66a8f7904ae0e7c69344d98f363f9c03984d5040e029411d85db0bb2182c10e8c891a16334c7bc81a51a0e0e7c26c44d58f363f9c05289790a2626c426a839b00ea1e6c11d84d9034a182c10e8cd28c17075c02e820b0cf219ec303860b0d0619bc7ab825497db0aac510c29f059113660eb805d047617647d680a3043a18d431c86070c1e1a0c3388c370b1a1364144828b05920b4c15682a304ba14fc5108c1704fe270e7d085d092f326c4052839b00ea1e6c11d89790d42335c61981a5133a33e24bcc5e10bbe08ac4bc8077043626c426a80a5073601d43cd85d90486086401881d10f2a270c7f38fac938706940d48caa93631354052839b00ea081c3cd85d91362323403d8243042a086410d803103a2321c3ca80d1190a068c7d649b180ea08ec2f085df0bb2080428981d71842322411580cd043a303410589c70a7e26b633d8fbf04b1208601e806489ab135466a478f9f46174226ac0a50f36081c645839b00ea08ec12bc1a51862267467b42079fbe081a128cd2b09b6362a103c207036a26f4052879b0476177c2ee85db0bb2359412884d51042095c695807d1ef23f44693839f135a1e3c29c854713623fa42bf46318e8618c24d8c5db17e22ba4101817112c326c412c478f8f3626b4052878f12c126b606a80c91a5a3f146314961814a1e6c11d896104b21a0c3038c5e92c3087467b478f8bb215c429f8d2d1f8a25e4631821f138d095e05281b5137a081c26a882104a235943cd85db0bb2095c7bc878f043a342a12bc0a509b6075c02e879b0476362c4e18961041619e433d86070c161a0c337858d05120b24169825704aa15c40648d8f1f8a31ba4b0c0a509b61e6c2ed85490a72151c6128fc512f231bc4d6896101922fb2612c79b0bbe17742ed857f1b1e2fc457480d517db05c47d649c3814a136c3cd821d1a0d20862ed85d91966331c26d8f791985135612881b5137a35943cd80a50a2613546598821043a32ba047c077011d20860da89bd03ae017411d820b0cf219ec303860b0d0619bc2c6828905920b4c12a80cd184913560528251036a081c3cd8c5b0a26270c69a89bb1a4e135428984390bc2177c2ed85d917da08744104c5f8cf2082c0ea8cf698b702941288513036a26f46b282070f36135c62d8c5f043a10e45f6c5db0bb22fb429f8be90a1214045f58bdf09963e9c6a3cf4d0dfd317e0eb805d0a2608ec2f085df0bb2082c33c867b0c0e182c341866f0b1a0a2416482d304ae14fc11589c698b702941288513138710f42ed85d9174509460da89bd1aca081c052879b0476176c2ec8d19196a017426d8d411ef226ec62d8d431a920e6c0d5843d014618d431c86070c1e))) (q (q (ReplayFast.packedGroup 6 0x323a344cfb303f10bbe04581c9194a30c464581bb0302321403881a1017a02ec02c85d9047a0bbc653856d09a6184e0fc86750dee18f4051845b819a323a177c08b191608f40e48ca5186206046428071034201646d78c9d087a144c64380cb014618dc3a186530daa0b561b58015031605ca0e4c08b036e06e464941bb817602bc2ec81d103ae0864646408d837607f2045c08d0116337a0ddcf7704b9023604581bb011a072405e80bb015e01642ec8cdb019a0a3467a856d0ad2134c2b7825d0d0e1cc433881f9186e334a146c53703b106ee0458181051a06ec655428d8372337a0ddc08b19e60b4c04681bb1b3a325c0718071034202f405d80b500b2176c2ec828d1ae6033c1c980a30c6a18dc31c87410e861cc431286090ca619c40fc84d30ada35ec26d8d6d1ef235c421e8173030a0b541708009066a0cec03442d5815202bc02c8c6900310a3622d828d0516325c071811f00b20bbc0fc86750dee1b243098d71073210f416a4613817a02bc2ed85d91ef20dec6b682e107fe0e7419542ef817a02ec05a85930bb21674269856d1af6136c6b6835908220cda16ac0710342016431e86150cb2028c0b980cd030a3f3c16a80190d620bb417785418e8a1cb42c4445b992e068402c8d9d03ee19d437b864d1f5a340a0ddc08d01160b2414481bb039308e466d41bb823e068402c8ca31a06192c38d86731ead023666a808b837606e4632808b017a02ec2ec81d90ada15a469a811f0b2617742ce8c2509ca13d469684a11a4e105c24783ff068a2d6a045c1510196016441c808d0cbe1984398871b0c5219c431d868900ca054467d803b000e000c01c80cb034202f405d80590bb208e4045825d014607e40c2856f0a8215a4309408d82a2032c0d080590392061422d86470c961d0438d86250d0618ec33980650072000c003803b011a022e0d080bd015202ec05785d90472095412e80a303f2086c2b78541011615a463a408d815202bc0468c6688b706840658151039e20e40dc818100b22fb4071813108b6344a5f6cccd091a332a41cc151019606040d080bb015e01642ec8faf0c4a18a43a087310c8e197c34381cf039220e465c823904aa086c10e8215196920e60c281b90342038c0c381890262116c6b08c73190208e412a821b1071116e2ed845b08be2fb44524faf80b23eba0ddc1a1037634846a28d508c930d5434341bb8bc217740dd82df0c9131961698c6505120b2432481bb9f8e060465e80e3023e06ec0a880cb034201642ed8fcf00ce18943a0864702620fcc23b84831f7d3f3e05480af18d300e401d808d18d13efe0c08cbd0196068402c80670c521cc432f8fbf0395325e05d80af0bb207440eb8c969f8f0cec7e78d731f8e35a47e8c34d1aed3f3e1a78d769f8f060465e80e302a2032c0d080bd015201647e381310c8e1d0432d8fbf0396120c1e94fbf815202bc0c3818918fe3efc6344fc7817a02d41f98d7707f23f446b6464983020a241648cbd01c6054406581a1017a02d402c81851f9e072c32f87310c5219247e3813106760fcc6bb83f9069a35b46b48fd185e20cca7e7c18105120b2465e80e3023e06ec0a881a100b2176c241847707e604c432387410c4a3f1c6bb833b090602f4054849507a635ca7e3c15101963f0602c806c9f7f013c0464c6582a2032c0c081a100b231946598d030c8e1d043128cf71f5f00fc0324d4582a2032c11c878699af134c2b64c6580b205440d08c651a06191c3a0862502a2032c0d080590f0e019411c803f19f531960a880cb030206843c38239197106060d881811a41206e2ed85930bba17642ce807300de01d466b8c651a861c647bc8fc507fe105c2508d45091e206a7d6c15119bd3e8e11b8d509b5f02f40578dae9f330d041924f95891e0f1a7abc0bb015e17642c681f719a73f1c66b478780b2334c37b867503ee004c003878699a70164316864d1f8120d641a81fc830306040d88cd29863176c2ec8399073a32747bc8c9a830306c402c8c3119be032c0a880650c4a1d0431a86470302367611c8d50830306c466f8151019606cc6bc81a100b2176c2ec818118fe037409883ff1ada3de46b880750732028a0c0c1b119be032c0d98d79034202f40578059030231a403780a3073236bc6b84d8f9f76195245fc019014622fc30446818dee1a026b2c0eb0f3534e635686ca9a1b18dc0514d0b98520b6a683c4d50391328e6108ca28c670d543194d0381c604ba104c073041133e63a586a58e8a1a92677c71b0cfd30a639b86b2984330a4643815d184130a60aa81531851328e6518cef02a23132675c35907a91a8e7ca86a28e6f1ce439b4ce78c7a028a672ccbd19a726f46494caf82960a0264fc2650501325e10c8d3c99130b5c7cc86a298df087467f4c638ade1592630c5b708be17d262fc26504fd316e6b8839b1af531260d882d0988b074410b4c338b5a17424dec1af1379060603c85db030130c603c85db007600f46348c7f030303b40ca8180985b09ac15a4c258bb2091c1d48c1d8af215a23a3c7490e8e3e9a5ffc265056a2f6635187490e6617425b3c4e50ad92cbe2ec882093630ea40604979846e08e468c4949836a3f7241cc0a9015e2522410c56d09ee15a23cdc061036a1e6a12dc5d90aca15b42b7838d04b51e6e14a813e83ff017431d86730146) (ReplayFast.packedGroup 6 0xd9463286348e5b0d1403880591a42354467f82390e591b2e6b983a51ad91b0e20984808d1b176c5668ac708be2b0a33fc1ab1af1196e31c87310d8a31a46b8460b906a028a23bc23d0b19116e2ed838d0bb23f8422d44398d860dde3a186d485ab176c2ec8393071e0b521b2c059014618d43a0862500d2001c344425184a20a3606580cd19b509461b2828d06ca14dc12885db0bb235b41bb8f7918b50d96640836519020dc6123808b1a990d9621c899f0bb6022c240847d04a2120c1f980710bb234846b68d511aee337c7bc89bb0c7a25e461081a31ae2324c69e837106ca038c0eb87190c8e192c3a0871b0cb619fc0e5816f04190dde177837184a210e42ed808b133e12041f9807100b235b44dd8c931aee038c0d481550303028c7d88130811b022c02c85d9048e0b3416885690ada0b4c144856f09a613940c0808d1a4d09464cf843900e201641b88c81073e094464e86c50e6218e405181a303b2337a1b8c371133e1b2c23b839706ee182c4584377933e0dc43658477072e10e42ed808b09020fcc2ec868d0162091c1bb8d708d1b1b2c04580590bb215a42b6856f09a615e46b98d5b190e0b3419382d30d191b2e2ec82350ad215e469682391ab511de1b884390bb6022c4cf848107e601642ec8477068e35dc12382cd0ad215b4169856f09a615e46438d5b06561a36365825d0d5a1a32643c2e105d2329c6cc44778872176c045899f09020fcc038805908ee2cbe05186350c721d0439886250d8a325c191447783462cbc1238cde86e30d141c885db0872022c4cf847d090612041f9807100b219d46408c9d190e05c4051847706e1321e2c9831b0b3613b46458c9a8ceb0d141c88059190e08d412382451a7a34840eb867506460b841748ca71ae119d62ec86c10d921d0437b86dd0cea0f1c0fc856f09a6158a643c3910bb215a42b6856f09a6321a128c39f0636176c045848107e6016465282e105d2329c12888b10651329e2ed85d906f701f41bd4ca5873e176c045848107e60164191832b068e136c6984c9b873e3fb4643c3291ec60f1a1b8c39f0636176c2ec86390e621b14191832905c20dc4128499f88720ec41da899f03b235b24cfc439076a0e9c4cf81d91ae5267e21c83b5074e17742ef857f1902267c11f8345075a0ec41c6807102d201642cd85930bb213b4643851308ee028c0b88ca515ca14fc5714c87811601646ac82511f9511de31c87310d8a18d43a086dd068a01642ed82e918d20c8c26d83f31a3a11dc2b88c86933f10e41da83a70bba177c2bf834519020eb41d8838d017e02cc0b4859b0b2617642768c9b042a086c4cf8171194a322e26d8c8b1a3932967f68adc933f32740388059133e35642b88960993b08ec1208d1c9937016469d8d1909b63f6a60ec0591839325e0048068990f120c1e34b5b80fa2d6a5b3c07d0bb617645adc3ad06ed267e03880590146267c31a87410c4a016467b803f00d20d1c698499f85d201ec02c80a30c721cc4362808b0bb6176426d832b07e6120405f821903a21a2231ec5d9048a2d9a21cc5db0bb22d6c21984391ef2364c31e899f190e36c469a823f073e01c402c81d709b61a224cfc0c5019e267a645c5dd0bbe17641db85710afe2ba42a38ae28c7b2d6c2198db10bb2176c21c8f791b260e7c6a48c8b0c7a35e2645c433019a358231ec071011601642ec807b048634d410c82d10482074414481f70cea1bdc31e80a3190f068c6794c8585120b42640c0a51af531d602c858c96b7176c2ec8b5b087310cc21c8d9e98d30e3c02c82e918d131ce02c8c69868a0c92336c58d0cda185c632c74109a61a0c6348564804f176403d8219004e17842ef85d900f6085463280c098d315bc12e4c679fc235c2632c0d7046530c603d85d9048a086401a85db075e0dea60ec4d30d112fb61d485d9048a30725adc07d075e0dda396c0a3007e1cb24cfcc731f8a369a31fc63f01451c462ed85d90e2120e6051872d8c6a1d0431280688e3301640a881308ca7144c1b5445b9f3a36541cb8da0837718d4051408b837606d40458d208393267c12e418189ca355a045c45b017a02ec2ec81810ada134c0dd81b50392022c0d0805919ca337c64b8d7900e2032c34484678bb617641cc839d1ae23de46b6445b837606d46ce81bb036a34820c0c1bb036a0604177cd7b048234820c0c1bb036a35ec0dd81b5039206046bc42d59f86367a0c0c2ef037606d40d0805907420b540c08071014618e439886c508b6348423381b5192d119e1d081a100b201c4051863b0e361bd431a87410d0606d434484db09a60e840d080bd017602d405785d91ae235b469e8d51087a086410a803504360ce412c83f30a7e119a0c0c1bb036a060465e42d5837606d40c082d51979116e05e80bb015e01642ed85d906be0dec01a82e105e6086469f8d1908b61c6216ac3a105de068402c8071014618dc3a186d50ca606ec0da80bd015e176c2ec837705a9184e26d8c3688b7136c7cc42d580e20e840d08cdf1ae210f428982d485df06ec0da80cb19bd06ee0e4808b0302068405d80af00b217646428c8b194a01c40dd8c3105de323410c803508b6329c1208613017a02d42c9859d09a6136c64d84110671116e0458181190a072465280bd0bb202ec6458c31037601c40d080590ada134c22d86890472)) (q (ReplayFast.packedGroup 6 0x185638d86148c731c6c37a46378e361bb231ac71b0cc118263a186088c531d0c35e46198e8619922c4c72b0b110f9637283e48c2b1b8c1f240198c320062309c6150031184630880188c1b183400c46098c120062302c60500310b56065805905a911de02e847686e701f41b9409380ee024a143c5ab050d0dd603e83748a471764291421980f60862109c07b0425085603d8214888b176c22245278bb2149a223c5db088d11262ed84488887176c221433580c60cd209fc061027d05160308144828f01840a3409180ee02420a1c06102850506030814089a316a426845258bb21492294c5d90a5114862ec852082fb01e40be417b80f205ea225c5db08950cde03183368667018c19945dd82ca3592233c2f91ed5116e0138c4c86f3009c6204371848e26c219cc6270e86190c08542ef82ba072a16acd0700c90a36261803684af033412b425f857608aa0bac07102e9096e031833882eb05d4106825199de195a10bc6ad0db107e603780c90446011404141d1804e30ea0e4c2450ad9028e05185710391060e02e81f8814b18ec051408b8bb6164c2ce86c2804f009c04581d8813b1c6c322408b86e2009e013808b0bb6176465e8079030600cc04e83791ae10276690802719ca02740d28cde813b35440138ce5197a176c03c808b030603b463f814d051a095c31287410c8e18d411c807501b601640518131071a0e641f984811af102362b883c480db26843124027851a01b40ec802700da17641c68247104101b604e806d004e027c050838d011601642ed80a508ce34846bc8d6d0902337c20383f31926328c07187190c8e192c3a0871b0c4a19cc0328c370082134c04640a5804e0e342ed85d9072e319a036c0270bb6176412d8c810736029422d4027804e07641b8802780da0b54128807100b2176c2ec825f05de028c31b86390e861cc436a86710bba009c6b98d6d1a4232047bc8d71186e194c26982e5011b11ec6b440278bba01b416a807100b2097c17780a30c6a1d04312808d011635cc6b686cb1a4234f401380ab03a211ec6b480411fa201a20e8c07b0bb2134c344835903a2085c10d89610c1f15bc1ea45dd85aa01c402c825f05de028c31c87310ce217746908613190117762c9825f0b360c6c27682ef05aa0234128807100b2176c2ec8d211a7a320403d84db17c61a245f381d10a76085c10d89608b1b0d6c1ea425f84be0b560d18cde84bf096c04e8fa300e201640518d210c721cc433883a900b2176461b84d30af2158a12dc09d17da34f204ec06d1ae502366a881d91aa201b46128d5a80db176c2ec806d071a02841c88395071e1c44046809d014b3de46b8409d87220e3c16a8b671b1501b605281d90c1e35441db85dd0bbe02942bf806d04a2022c2ed825f013a06a42c6867e813b02941778d51076e17742ef857f00da094403880590bb23204690825b0ae2027403d84d312c21a2410d8c4484b7176c2ec8c811ada34f42b88f7904b5183e6a883b70bba177c052857f00da094412f83b10cfe17642ed825100da02941db85dd0bbe15fc6a8825f1ef20bbc05f80b300e201646408d710ae22fa44b085130436085469e425f8b36164c6ca84ed0139029603680a504be183c0468979047218f4693460f8116091c168828900e201641da83b31a4e364c11c81ab0d42028c3078d4084bf355c1d9863d011a18a469d40a580da022c2ed80a504be06a433f8d6d0b1b3f34649425f80da3544052807100b217646b68d210c7a08e469e81d7183a158c2b78c6f12c102961d98d6c80db0edc12885db0b36164c2ee85df0bb20c6c036857f04be0294276809d0cda347426d879317c5097e1db85dd0bbe01b42bf831b04a2166c2c984ed1902354404ec5710cd901b604e834504a2176c2ec853700da091c2b4856d09ea13cc5af885f16b901b604e808b0bb601b433f848108fa0fcc241867480db02741a28071011601642ec825f1f46028c31a86390e821cc431286c50ce234841b2858d00d201b42698289001205242b68323016e0fcc09381451925097e6a8825f0472348212fc09d00e201642ec80a31a7a30c41228cd70cb5096e6b8851317d102761a2831b076e09442cd85930bba177c04e857f09da096c640866d0ae2097c6a8466d8bb617645f88be90a8e2f9212fc0591a3a22c426d861684b70bbc64e80a4813b02fc1a2808b00b217641da825b013a06ac33f8d351ac20b3416882d30512097c3368d4884bf02fc05985d9043208540e8821b1b51096e1da80bf00e2022c02c872d05a20a2412d8d351ac208e4051860f133d096e12f820104b625e4314c23d1a39096e12f808b017e1cb41688289059a0b4c1d7834500e2016405186390e621b14338862904b631d4695425b80e2016405186390e621b1431b87430daa18d43a086dd068a09442ec82e918d20dac19184d307e6159412d856f04060f1c241868c8c5302fc02c8d5905d20c8c1ff8949191d097e05f808b0e5a0b3416983af01660d1403880590bb220d410a821b133e26ec11c8d2b19ee00fc03486250c521d0439886c10d0e31a412f84d318c526ee02c8d5919f60ba401f80690c4a1d043608d5f0645267e2ec80bf01660d1404582cd05a620d410a821b00b2028c31c87310ce22714458c08b017e0b4414480b31f92347241ac0590bb234ec68c82390146) (ReplayFast.packedGroup 6 0x8e434446178c2e060a7b5c1a91f253da6171833f06453d8e0e98f578482060a785c3250142060a381c7030dbd3a967b683349c930ecc19a4e45897a14a271ec2f306e536d6022823f03aa0884306867d041510fe21f89569b63016c0d68ce69b5f11042cb47178352038c0c3814b0e2d36a661285d49b4f0b0c0cd819f01da255a180c3af0a360c041ba4da1974a113c5bd4d9f940e246408288969b3b00a400d8c670625366639a8701099136563008f749b2712a42644d8f861613224bcc5ed033625e40cc4c738b9210322fcc4a90bf21452410c539095e1452049c05101251c9603e807b10411a8635087248e0f31cc3834d8b80ee01ec29a82309af70ef42b94d7980fa01e42234d7785d222fa6b9c57907b135a67a685f29acb079462f4d618a6e17ca6afc4cb1a9b196c34a47a38e6a17420cec07700f206723bbc7350d22317a3b3c7770ece04143d145bf8b7e1cba117c533045d1aa633586a89a770a446b285d08ef312a426540af815e00ac0a38d5b1a9a02c46af8d610ef20b4469d4d3d8b6635a269dc0771a7a34ec734818d1c8934f603b80791a7935c67c2874c9a7b34f47524d6d9aca0a426b4c2910ba63596310873e9ac3353422887769abf00ac0578165027d356e03e807907ce11226a6c02b015e353409f4d59857a066a6a0c5b304d635026abc5ed033535462d9826b1f25353603b807902ca065a6a2c07700f2066a6a0c2810d1e34fe34c82909a7b39940c88e3c9a77061c0c48e269a6b063472441dd83ba077c2d24d3180e608dc6734d2d811e0b0c7a84d2b872e0ba4195843906d5349e02e81d30c09267e178899e9a430e6c17484db0655347626d83289a33038c0c04d13823a0dea683c075073206ea681c0c901a236d267fc1d303d104d60aa813499f706c40bd4cf78b6a17ca3a3c7470e6533d62668cf39eb21742319c0610c650e061c0837d1c5133be2278b7899cb2ffc28b4cdf8aea336e30d873a99af30947a44cd59c62055470c4cd386e614a2319c0630829020e3198082999b012c0854ccb80f6090c0604cbd819a019219cc34d0672019a65cc0dd01c6386a655c6090c4d060602d8180994b08dc0ea821d041532760d780f3028d326e1d883368e2b0eac38a4c978362090c1634c939f061aca647c4a70995322e26f86570dfd04761f38444822f047400f8116990f14ec2f94c7f8a5617ba38ac2f9066917e626486a10e290c662fc85ee861f0c3c011831898eb0144179831098e719c413f4c6f8c02126a634c5fd0bdd319e2fe83cb09453196131829098c71a9c7c18c9e98b711642224c4d896e1482624c5c902721042622c2430599310639a85d2987717fc2f74c37897612e401b4c2598520b62610c58f0a45307613282b8981b01d4039851897ff1cdc38a4bf18e6e174a28cc4a90a311b261218c48801f01743648fd91f723f8c007818297db01d41cd81ba97d3035c5f3c0511ea12f96192806d00d12f8e0c8808296cf12f42904b5f80da019a5aecacd1e260d347854acd86820d1c787447388e62b1e1f38442958706bc079817a8cbb020c32e81ca938b0f9c23484428e8714b43a149bb82f605fc07c8442936308740ea86f689d7189403444e980a2345a146c4c505190bf627484eb0b490bee17e82fb0b4926b60e98faf08c207da4cfc3570669267603081b5018125e60278d16929306dc09f48b180363d42384c23d03ae01cc02e8fe30c0e1c2242ec0c5007601923a4c1b90e911b560ea820b0daa07b241ac56b0ad2208625e852690370b8c19147998ab603021b8c1b500c20dc232ec6310cb91e4e1da87188e93091c7b447458762101c19b4743896e149a3a0c4d503951ce613282b28e630e94199472d84fe1cae34886b105ad15f67b986108af715f42bd85ee8e531124240471f815602a4166471d869e3f0238dc1bb10b91c66123856a8e2f04c46c781728e23042c387c09d0c211c36178825a8e1307dc382c289058d1c0e1aa80688dfb0ecc17883348df716ac2d382b08df3095c01e8338845b14bc1154229845a17b411446f7846e26b410546f585a60b1a377c35500c91bb617883148dcb035c1ea46e38cfe0b6217bc2f705ea1692370c1ab03751b6e12382ce8db31a6434746d58cce19f2369cfd706491b460d587988d130174344460b80ba182a367c5b317fd07fe12081fe8d97018c7b8461780be185a362c1a51339103e20784108d870e4c7ca46c188b2206a35fc1a50e311af60d28d448d730e4463946b7847a3032034c05900d1019602c806480d70164035406780b2019a0fbc05d03ed02160378084841701cc105417380e205ca193c05f064d0c9602f8324810701bc041436980ea0da2191c05f06450cae02f832a8653017c19441fb80ba07ea0fec05d03f904c602d81308267016c099413580b604d2097c05b025d0d9e03a8366841b01cc106436b80ea0daa328c7390ca11ab639c870c8d571ce4367469d8e721a72350c7390e051a5e3a286da8c1b1cc430646678e62199a0ddc741037518163a086048d1b1d04369467f8d721ada33ac6b90d5519c635c86968cdb1bf437d466b8e521c5a332c7290e1d198639486d08cb71ca438245898e92162232bc7490e110f9635683e48ca71ab438f464b8d5a1be2323c6ad0ddd191635686e08c871ab435f463d8dee1c7231dc6f70cd5)))) (q (q (ReplayFast.packedGroup 6 0xd1c1a08345004e0cec014801b1b46011c79b41ef8ff600341dc81ef09450a2e11e884283df0034030806309323a7c765815101960a2c0f78f350082019403080631d3e3b2c0d2815101963bcc05b80b50c5618d40e782d31e261af414482c683df018403184991d3e00347658ef3076e0c141a88ee10d9a1c0434881ef1e25133e05c80a71f8e0f5224cc00d069a1fec24084cf0932009c03180611d8e3a647768d7d0d7a15ec1448fb31e35133e0318b5d093314046ce4481814e0cec05c83d48773018c1dc8481099e126478a44cf80c63c441a78f1289030d141a38f1909323c5a1dcc5fd067602e405383b9068a0d1c24084cf07aa3d02267c601016e02d403084991d9e3a8c35e8289059e3cb2240cef909323bda1dcc06307723bd424c8dc287730ee426780631dc205541a785fb0c0202dc05a806309020b3c363808b053e1db2363c29f0edd0ee611c84cf019a17ec30080b7016a018c1dc86c71d9605541a7875a8d8f08e435e86c50eba1d7c6198f4f1f2d133e03180611d3e3a841a784991d390ee611c80cd0772133c30080b7016a018c3638ecb02aa1d6e4d6870509011b1e03180611d15133e11c80cd0c0202dc05a806300c2120416782890d7a26b40ae8e9e89033c8c24c8f26877317ec2fe83950772212c42f8848801b1fec0318061001a133c7058dcf094618042fd8dd702a6120403180b7016a37e414f82ce899f133c70883911bc2128c6f381d300c2374c05b80b500ae18042fe85fb1bb637d40d280d3047237f4167828903ee181c7f1875d0ebe1d6c2b885f6899f01841a18dd1094618042fd8dd902a6120405b80b5053e0b3c6fd44818ede1db4045c7471865011e26785ee801b1fec3638e0d05161204053833b01720f5424c808b00c600340238edf1f2636e419f8db6801b1204053833b01720f540318029003600346f2833f1f7e378a006c481014e0cec05c83d50cda0032342c6190d09011e0538fac801b022c0318edf0af215ec0068285008e380426d8e06808f018c19f80471be1003676f808b00c615e42bd8285001a37bc19f8df0801b01fc037806300c2015c11c8d03008e38046e68dd51c0e0fe40a981a5073e060400680150655011e03f8d0300c6018419f80471b9e375c0a981a51c2e19741118dde9c2f009400d818502351206053833b01720f542b78499011602d4031806100ae00a47058c4b1ba6379c6ed81a51f2636ec03780c71f86381417185791bea3e7470b8239073e3f8c686863f1fb20ddc329832b0aaa0fcc288848106ea10c4707838506cd3f0e053833b1f5b02e41ea802900363efa7c9c0a7003634b40478ee38a6617ba76fc063189630fc19f8c3c811702e405a806300c2022a70ac5b31c27270c7c543158052006c2d483149c1b0cec05c80a700c6385470683431c26127c2fe83d48fc31f8418588009cfb1d047d747fb85161fea6e2c7350d223e2a6e1c0631de63eb477846db9dc20d3c76f46c780c61b1c6e2833b1d020d342ca8e7c8d8f0cec3638341068e1b6a6b9c57b07a91b6e014801b062239fa363cdc7067e370c336c33b0b2b00a400d8310892f1624399400d8d8e3f647b98fe3001a04c2145c483051611f43f58fcd06763e4c70842d58b3e1654209428b8fd60cec7e183471ae6175439e873f0cda19fc24b84550172029c1e982d483df074c11c803f0196054435e80650516189431382811b1218640f78f9903050b5606580611d463bdc7718151034a00fc0e9806505aa18941698d8905ae3bdc0308ea304721af40c182890db535ce7e183470fd60cec23e80b9014e35cc1ec8ef71dc600fc0e98f17019a08e47e5876d00ca0aac14f86250db636240c14fcb80c23a8c0a88ece9ae73f0c1a383410fd60cec23e8029003613dc41f8fcb1f7e3cdc6b98f3a9f970d1c19d80b9014e136c1e98ef69f8711f47e687eb08fa018c7898fc31d96018c77980611d3e02dc05a81510d7a1db414482ab058f0b1c7924fc380c63bcc78980611d3e02dc05a85d50e761cf4330866d06a2125c0208151034a1af422a828905aa1bd47924ea79c3a069470c4e4786763e4a458c0a7116138fe71f8ea7031a391a71fc191030e38fa3f5cfcb06960d3c7e183bb07820cec0318f350052006c7df87ea9fa305447314e6b80c60184745814d1cd53f3e2d685f09f9711f47e58fcd884620427e5cfc300c6382a7e4c1d31ee13f0e1e08fc307761faa7e3c029003614c41894fc3867a0d141a18fc31c093f1617483669a3306a468c4fc38052006c19d8fbf8a020c527d9c0b7016a0b741674fb18d2209fa7ccc4a709913cfe0f284cc899f133c1894be58d26327a3e1c017000e2f923a9c5350bdd11f67cc87530f8611f40318e15068a3cfa3e1c50d055e3e64030802500361d8c15682a90f863a346ed814d023239b27ccc2af0a1a3e62396c2630e593eb60318343069e37923a9c2af0ea53e8e3838c8e9f3b018c70b84db1c153d0e32482588db702d40318f3d09b63cb436d8f428ea70ab405c80a700c6018428684fb0a120f647cc8e111d463bdc79e8ee31d9e3c5c0a887c304721d4c3b5831d0d893e663b287fb084a1f3a7cac5b50a7e3dfa23ec0b9016a018c030847f08fa17041f384129f2702e405383d29f0b3e5c7bac2d70fa719fc3a847c38fa61d8c0e387c29ae702e40538d729ee3) (q (ReplayFast.packedGroup 6 0x115448648ff925e2bfc22b88fe925f114c22a88f692572e1422b892a922324445c48457125d2446229845512213c4646589fd93fa115c46748cb88a611544654ef98a8e38dc7da8cf69deb113c4854ef194a2113c52e47598a661d62777ceef089a114448b4eef973a115448a4eed9f3e1742585cb0b089e2be2771c5370afd3b7e5d0844f16ed3b3e5d4844f16fd3b2e5cf844f16e933ce6798d929d93113c5be4ec79d8e113c2268b729d8f2dc42298b9c9d87280c22789fa9d7b3edc7f04ea38a8e16d42f84ea184c615046204e9d88ae25f274dc9fb08ae233274cc31f083a174c39d8e958cca1372745c4a70b5e3d6a735c2630b7a162272fcf751b6131ce1f38c729cbb03741f84e5b8b8a0cb42064d5f9abe38fa72ac45716e9391e2d785d09c87079471fc26304fd38de25785470a29385e706890b08a6245a706c45508ae2dca6f8c92108ae2df26f2caf908ae23e26f1c3a112c1377e0b4811c9bb30e8c1d7857e9baf0e8c1ba4dd585f20eac1ba4dd18dc61d426e7cc9f0502098c5174dcd8b8a13b26e2c2bb04652fc62d68bf09b8700343ee47d9801a1f626dcc0bd027d0dee0188033043202fc1bd4d4d817602f46a64db78b4e17ec2f74db587d200da685cd0b0ba536c62dc85f29b3b17142064497895e16bc24b4d999f1a1ce26c5cc331f121ce26b9cc9f1f4230ca6a6c219006a0dea69accff189b31343a64d318a7e17da696c2911a3b047c20a4d038e261c8c2b94cff8b6a14fc2f84cfb979214fc5e04cf18a76151c5e14cd18836108c5a443eb87d6169218cc5a70631331e2fe84a0998730747c68c5e997b14e45e347478e8e174a65ac31f09b932ce7a68026993314ec2fb4c8b9b8a3d22636c66b0e9e17ca626c737186530c63528f4497c700343e74b5d985a2b3667c85f29097212c245849519e122c61228568909733b42478daa908701bc6da465d8b723eaa177c0c70cb907be2da81ee810b032c1774045808a02123aec05d0eb920ae01f8cfe903f0e7c68e46c380862f8a069c0d30d851b0608f86c08eaf0e3c3ab479b81ae34b22c9c0710bb2176c03a8cc71ef2330c0398cb5196630c4668859b0b261e6a40cc52d189903e60d980f88ff70afc6c547eb89b6185a3e1c07100e630723cdc4db09da201a3b6c7370ba11da62bb8cdb0ba91d8628180668ebf0b8c193409181ae02422b3c3af048a147c2b346178f86185a23ec47d1a6a3aa221fc5bb0b6216dc60940838076020a07cc0f9087d130626080368eb70bc439847598bfe15fa3abc2e506fa0d9a062c4e51c91020e062808300c91d0614a86c88df303cc3cd46ef858617f47714565807a32f22b1c563017e159236dc53f0be61d3434e86ad051e161426f466d894e323c29f8c8a8b2b186433744cf8b5e129c6cc85d0892f125c2e840b589b63d5a006c00d016a01842678347068219b474d44cf80c20cec6e9833f0b2a37321f8c1a501a206021bcc2090d0234c216ec3f10b49003600682dd029a0de223ec191030e390a16ec00d05ba053c1bcc0fd00c21d6216ec00d01fa01843ac800d0296376a16dc63b03d9095e0d683ff026102de12782da816b018c05b8ec3001a018c05b875b016a009412b81850ed200343ad80b70eda095e03180611d16037407e8e6b0df23af205bc75b00c6018405b82dd04ae069474e834f1d3d095e3ad800d02ae032c01e806300c20de47788e9d1e22037412b86250e82314c24186bf08fa3cf21bcc75b001a055c065803d0db6120c3af42dd801a061401282dd0322018c4588cfb1ca90b760c28063014e006c7a88e3e816f02dc05a806300c21bbc0d28e9506f20b7416643798dde06940308063034e3a8464c875b001a055c1bc80fd0676391c7b084cf02ce1d5c0cf87608ddf0cec05c80a707a61d6c0068157019600f43f586ef0cbd1fae241875b001a055c06580b500c600940e581850eda1da60bd8e3e899f018c006875b0eda06440ab80fd06761da42678e5b069a39723b4c06100c638dc63683791ec2397c0b38e5d0c661da23b6c18511611da61fb87688eb7018c006875b1c151d7e24787ea8ebb01cc0eb86088eb7018c0308dcf029e03f43acc1670ec911f61fb8419083a11f441547578bca02e40538f9307a91d060a886db8e820192042c22301091b36232864b0c9d1b1e0e981f68903080c7a241ef8a7e1372013c53f19ed003600684590c66018424086c70db60e740f78df51c22374c6f380d504720ffc3ab8db11bc23ee40e981f7051237f401386cd093507be36d84590c660d0c1fa849d03de206236dc06308b218cc0308e091c16373c24583f7093a2062363c4590c66018c03086c70db60d3c74e815507ee1da4157881f093a108c40c46db80c6370c22c80611e7a3c4c74f839304721b6c24e8ecb091e1d6436246c788b218cc0308347068a3bdc7518f171f961b1a366c0b7016a180416746c7873a015c0d683ff0eae15ee066823903760604312800500c91206723800d08b2120424cc5fd093d0ee62f3849e862b180424f41ef891a3762013c4590c6601846ed8e111ba6123c1ff8818801b00343fd83b909461fec00681ef004e0d1c1a080611f863b2474d8eef159a1af41448fb31e3d0b1e0eb8688808f3534266402786760d041a382c70772009c02342c7862a360a013c027067602e40538d72808f) (ReplayFast.packedGroup 6 0x3d067a085d09e8703347a18068878b0e3c1e24bf188362fc285cc4591f0942de80f89948de711940b989ab0de542d629f885ea1670ef418586a18ae61a842644dd98a7633cc808837d0ae5156e6ec855b0a4142c62648cb30dfd42be332874ea15b0dbc22150ab8a6e1d626a3c0271a8e323a843c66b210d42a615d85ff05bd340e68185148db316e436c4d718b7235c47cb408d81aa0232853c2e5009a184241cc059107142961ce8f68842b0e5c174832283bf085410981df0a410ce601e8338a1470b8c19f830c9163147c45850a181ae0e8c7a8802306e5427e25b8522a13b424c358509b819a01a284ccf8f193d425e0fa84dea12b0e7c0e986d2a1271a94848c2650569423e0b48c2c99b7336c2e8508d82960b62845c2650b1113ae01f8d2709d532ae6558068a11309ac14750879fee420e100822a8cdb16d43364ed58296420a064c52b1da901160648044a10b17ec24f46c3818e1b0a7b5c1a31ed51b4603886d09cfb032c73e46d389b61b4c05a5083834a417a840c34b0082019a83fc6730c56019400381829a3301c468c507d80a63dec08a507b857e17ba83cc053062141de61285d09927324c16c5075a03211a45a98423175d41ce0438232a0e3014402981968ad302ec05e8568a0df01e403e8448a09304ec2099053082109de13b9048a0db10cc7d3506b912210a45a45069857a067a833c459093d11ce221844908e606cc0605057a0ae29a2831c05302313f961f4830297b717247f2443f887e2f6a802c46902393bee10e82d69dab156429143eb8b8a0faa769c5e7033d393e8028bb4844301f4831421f843e3bec72882211da9087e10f821d0446393a10fce4b043e3b4a832c45315f1105e0bc841697bb080c1594bd5835e03cc09f4b8197aa2e045ee506385e600da830d04d1569417622c808a9fa341747368fd11b8d417e06e8130a0bb05346e981571d1905360a5814d1bb5416e2ff822b05be416612182189a7f3efc7d88c3320ae1ccc1318d3e8f2b00c43ca81d085ff0bfc1b9505794be108c52546938d2609fa82ac6a50a8210ec15a456d848e15b2829c3b10669412e82589cc9e0f16e46324ee99dd23c1c6fe8ec50d7a3a5a7ebc3ef02f2414c7eb8448a0a7110c222837502f23db2828c0e307e11b6671f86d918c905de0bb84449cbb01d41cd8e5c9adb16b46b68f9aa09f171c13b85a4a09b108c54e504b982e080c57550498b920faa823c5270aba084a822c10d006d410e1388273006d09de13a8276a083110c4ab427784ee00da81fc88d084e2d322bdc05d0af5109644f8425176540ae8158b169f7f3efc5e94c498272312420a83e9066933466688b16a07b29ac7a28ac0a07705dc22450398d3a1d32077c0ef01e216926cccd9918bd1dde3bb8c32a06f14bc81ac2c3045540ce22e8ba69b4f03040438da6882f0fbc222413d88e204f420b4bdb8b5e2f6a818c52f0bb23652817c44f111d40b6210889ca0572c242108884a05314ec42f50278e02364a812c9730852216a811cb530852226a810c42911214036015900ca03f261c210885aa03b2e54210889aa037261c20e8972a0332d4c20e8b94a02f2bb420e8b0892eb32740b3441f9732227c20f8b56808f011c13f494988262524206497192e2113c4ba49f593ea113c4f850158952363a809c5ad0b662a22167c0ab01520b3a808c4a90a292e061b18b80a01f3ec42e749899312113c4be500d803a04640ce4cb58a7232d2677ccef1745402e1278f9c8fa71f4c2f950099ba236c2764cec9174d331e22c8cc6a00f106c5c84db996b636e2630c45314a1160e2c184ca898317142d284bf897e13023a3c5ad0e8d2fc66308bf10e9940162298b7e86f308dc1bc4ea18b663a827acc5cf1eb21de26b4c453111d1c866b48720a00714ec72f4639814a18e42324f75849e3dd2800c53b18d93fbe0f28fee9fff05a40cc4ffd80623faa7fdc1c7115d3fe67cb8f8f1c7d31b66368ff78952145a7fac24f1e8e3fce7f382d69927324c1404ff182ca06625bac45316e93fbe1318fa29fdb298444b812717213fae0cc819b1fd3013c08c4b8f8b622e3a212c42516ad3f9e30d86b49fcb0fa42d24fe18a7636c27efc24f0ae93f7622989fa9f9f3f6c5d945f18a7616e42f84c4d989a3f3a7edc45316f93f5e1d683749fab114c5bc4f938a763e4a7e9cf8d19b63ea27e6c53b0ae53f2e010803506213f1e5a0845316993f0e1278eec99cb33942e84fbf976a108c5ac4fb7976a109c45046db8b721b6a7dac2630b660a3a668ccd116193ece5078a05084627ca668c42315d92e3e25785391d311d8e006876288332e3c6688418971f2e3c5d9841d169910665cc841916ad3ec62d685b30b5e2a127d6c4af0a72145a51dc5b30b6228ea6dccf791fc236e420b4fab849e0b5a1efc10b07be072a7d0c2f306e93e7e29d8fce9f3b3dd42f94f93849e337c6194f8d8a7e15ca7bfc21d0ae9117e1e085b50a7e117c7bf4f5783ca16b47ab4f61849e07943964f5798663d067ad87350b0a3ec2383c1e519ea3cfc2c1c5830e0d3c9e09f8416963b114c52c444d889a2bfc2278b1c889b11342298afc9e2b3d642e74b8780a60c4a496c5c50b49243e5c3890f08a624b25c3c45708aa2e1a242cf150922121478cc2d90fa63e5a78acf4919ae1ccc244892f9e9a3e5a495c92b08a6))) (q (q (ReplayFast.packedGroup 6 0x17a42c8840d027a11642378469189a3a8c29b8bc90a46083c6d341918e663d3439d86650b1616440f78cff0636116420640939b1e223a022c0150b56024c022806b10d1024e428806b82b2056c6134045802a041422b888e802b0aac00a403986620f5200ac149008a005401c8d3f01260634035862b0c6e0a7c2d485eb0b4e17a42d58b5713e62d3c525842d0b6617444b7873512e61a94644904c831b0d341a78d80812700540228d3f063a05242d485a7012606341a6850f09ca134c6918d871a02354c7b184610ac906360a48045063a005401c806b0c5618dc216848307a1024e00a80451a7e0c7401c81490b52169c5fc806b0c4a26846c4850f09a6024c6928d051aaa02be0e980a18472060a049c75f06520c9c69180a1002e060a036c3910785012e1a3830f1af9011600a804b187a30ac18e85a90b4e143c26981490bd617a46178c350472074c0c1866f0ce619dc31886371a7201b40498349188e02bc60d823304460114185898c815f0e9437240938b52169c28784e518a230d45aa842d0ae2120c1e88c4680db30f461f8bf90ebd012e00a8d3e807316a401e804b21c1005600a803d009230aa00ac149063a03f40b3829f015e063401c801509fa0644049835d0b52014419d83170d860b2c24a8d8d188e0c8c036806a8597052418e80fd02ce0a7c057818d0072005427e81910b4e178c25182cb17650b860f18fa2859716a45d584cf1759024e2f184a306ae11e48198ce11a02361404981a71cf906462d385e3094603f40b385ab060a0d7423c8093122e297c5d98a051f623fc455a40939096064467440158676035c1ac835b0126012c00a4093987a33846918d531afa032c11c87eb1b0e0dc46b34015812630fc671806b0196189c31583390c5218dc00a830d08a610b2049c0d7012601ac6178c2b03a61b4c62883711871024e312862b134218dc7b4842d071a120c1eb403981fa063427e829f02ce0cec18e81490596024c1ad803919c63384613804b00d6189c3148457214500e60c2833b030e035c2f585e901223d441158039158632fc6588cad03a60b840358c2285c318944d08ca9042a33142b386d3199d024e18e829f031a13f41658185067605242d485eb0bd20d7402886c3030e2f9c0498317015602b411582e118b200f4035862513420c8c654ccc1192e35aa62ccc2f185630fc84a856b18a11b0e02885a919c6309c01e806b0c4a2684191831685970d6416544798b22101c23c8c9d217a1122165c5e3094638320c8c48d092a36920c6c18d0bd603f40cf85e9184e306c0c88c2b046630d411188bc831b03f40b3833b029200f403586270c6231640c686c3007a0cec03586270596037c0854c598bd603f40cf8ac28d8732a462c86c3195a088c65b4323842a0b8417983230722365a819c35718792fd625390b0863b142c18e85e317ea127a7d9c5e31e7f11c424f4bf597ea03f40b384070b520c3c22c8f3f17f2022c2d38b5697eb2fd45cd885f0a6e16a42f185e90afe13dc3df830f17f22d227c3c1b9093d3cfe27b87451a7e2fe45ac4d3f8b520c3a5fccbf91afa0d1c61e4bf9867e0d3461f4bf58b4e2e6218ec0fd0a160c740b34b618b6641da18ec5a70832162c2f185e90b22047c09c831d16c210341d283b30afd2d8622c8b60863b169c27b859117f21d1438a8443063a14dc69f8fbf10be169c8198bb2863b0c742f185e917e934fe2d384190272047c5b0c5a716c2415a5fcc5910b4e10642c5840d08b204e482b811f16c12fd61e9857e96c3169c2d58fb304c635c47df431d96c2142c18e4b618bc63e1a18ec5ab0b4e3ecc07e829f20ae098c1558cd10b52059c08f8b611f7e0b3c2dc8c65187233746b8869b09ee0d3424687010d4a34fc5fc8d1f17ea3cfc0f9831c96c303f40b3811f053e0aac2d585a71f66415c1318fbf059e33746b884f7091a34fc5b046ed8b521bb2870c30f1879437e86b85e3093e128c2388f54a1bb283c44f81051241436e07e85eb0b5606743b3509388a62dda7f8c2630bd6047c7f8829102d2424c34d50d996ea2eaa86bc58b0b22018403184128147035405150d58a5e12f42914ce5895e14e46724c89a1063d124b7c1e50b0525ae0668fae92d30d2c787427784ee00da342c3e705fd09564b78969004e25aa0f4c0cd046e075401f821d04aa1a140f446498c923eba1efc5db0bdd037606e81a507bd032625e80c8811b002406780690c5e19141ca83870119317622b80448ab315645b347eb873e1faa3dfc3a5066d1bde6448f44863b1a7435986210ea21a7c33285bd094e36c40138f9705b20b5c2a385510aa6069c06886f704b21ce434187bf12c20c7402e84e0831b0634654819118b106360c6818718b9434e7188e67031239b2369c39f05c60cfc3694cdb83ae0e7c369457799b615da6e5cdcb02ba05447494dcb9b96054c6fa431d80be0c740dd50d181c604c2867c0e302e543360ee82128c93192412a50cb85d20e5c19250c9815202f41ea4fa187463e82863c35f0885431603980711c75028e11d80a2a18700d4019827905ed237e46f844f11b54306161852f1b6d42fe2fd84a2a17b0eac17c825a8d13003c19280118022005c344509f8a5a427a149c05b00ba0a4a3abc5730eae404285dc53304bd3d067dd860d07c2417a075c0eb0285160e7a085810b05) (ReplayFast.packedGroup 6 0xdac1728e2906260cec402440b871a00c41d983b5075e38ac7198e2d087a0ba43fe430198ae31541808e33073a0e647158e2d101e123c2054301818a315c62a8ab11c560e447178301072e38b2180c56b079e0c042d2840908fd2ac6203880e8a3f147c10c49c38a22086471147fd8ffa0daa378c1a31c391b76710864b84723892247c3af0a36344a232c7e3001110b624583930c96165c21882f908c90d5e38a8db309160e4c3b083571c52420417c86250de21194218859685f3069c70e41b580b2018c24583930ec2031462b8c551fc606ec1aa86dd210206d40a48cd500fa0be41d58597086218e41f9825b085a0514271801f07de413a216c05909161d840628fe30c720d541fb90811c3205240a041b58ec20edc7168385071e0f0a0d0c0cb02ba019a062cdb303420314717834f1c6106860628e2f0342387471381b5036206e470c8cb91c66123c4e18e3107ee04c432786470859270e0a98e308ec3033c6d94257933e38a2062cdb31c4201740d08e27036a06c40dc89c31c3a386470d8cb91c66032c03882570ec238ac0628ab11ee61afc1f9875b1c4a38a411c804113352ac671389c31c3a032c3158faf1c3d03161d083991c6a031471647619c4e06c470d8071037238cc0da8e19138638840d0839d07fe15ec712425786760d6c1ac8e291c5601043b08256818b0be406245038a063f024e1c1b519a907760ee8218917f33546d9484b819a36ca41ace3102ba387240fc3f71c61203e1d9825a89e706d40a343d98ae2035411a82431c42388c70f828b1eee1d02196ce35017e02ac1ca839f07420e6c7178e2b1c6638b4197832d1c6213cc25e80c919a611a41ec44f3865a3de42348f6509e63efc2a690751795118623080688deb05240a8813f1c31192611b821d0dea1922402ce1d1b6638c40ae8fc08ffb144410c47f98026060a3fbc391071e0e547158e2d1c6a139485e47e3852a389a398c3590e611c9611c839100be03541da83af1c6638b403a8e1d034e3f8c7ec87430e4a08523e9c3f91c611ef606780688e870d0c7184741843a0962392c3f51c610b1e03982c68e17136c1cf8fd90c0e0c94381c01701691bfe06a8241068a1faa376c21d0d6d1bae6d986e9868e38c2004ce1d0342068c0d38e1b1c66389c7108c9d080e1d047118e2b17aa36cc718834707e605240048e35048e0b42004ccdb103e00245af46d389b60b8c1cf832a8d87318c84846bb86ae0312339c2c3010e067a336c66d1c0a0d1479b466d867a0d047084425884a40fc2148423112919a62288b828caf14cc16546379e9229f2314c15502b6057473042078196081a205c40b0b490e2642d88bd020a24ea1c2c3891d060e14717438987120df471643c5819e1c0c1e2460981a226c204ec09d0cd1046e027811a878b0df41e2460580a21bb22b2c45716ed125612786f686c73d247c48f448103080c03e807700f601e40408e4d1c760d8c0b787bc88fb11f486944798fee113c3f1423180ee01ec2f285e7046110ae2978724867301f403d8e44845f01dc03d822e866320d4292416d872e35da0b5c16b02da22fa194c18903950c66299831886473c546c9431d9566114447543098bb62b2a175c45308ae23b2170c07b00fa1d0a165c2bf045509a63e982d884cf09a408182808447427416c41fb8bc6128a0c8c1d303f501ae2d989c31c7d01162c2827e8073035c1d183d4802b00542d485a70b5600e44348a01141e281c21489f30a1613f45088a0d0322282201cc039002a35a401c84270b4e3f6c01cc045007200542d38bb3112a10a481f84fd175a041c0808e470e6a16a45d58b73094e169c5d985af0ff21ff42678f5b061209f40f186110a82113c30a4045a1ae1fca01cc045002a03f411182cb04ce01ac45088990b4e227c2d488970bd63d5c42d819f111a16a444b8087111e0c3c1858c3d031a2fe427b80388597169c8358b9884cf00542d485a700d6225c44f888d1142129c61987350e02024a111c0150b52169c28582231122225c44f889d09fa22644508191894e064461942238202041c111826709fa2e4a133c5a91722169c5cc8e470e6a1a9474581e304fa133c25385af002a25bc80f87f50fe217ac2f4822b04022dbc1848019156230742a0843707c9088e00a90db0a1616a42d384fd04462f445df8bc721be2f4c4b789970b5e17ac2f4822b0402083c6728bcc844713f40a7850b0676088c13385ad18661ccc34c82cb18ca298a165cc330e663d342d485e305962eec8338cfe859730cc0838101094e0644404880d0639099e08381010b52169c4098bbd179e10ac5e28a69101e1ba4133860503c607cc3364267894e16d429f82cb09921bfc32b8e6b05d61372111c50b0b4e13f40838101067616a41118813177a2f3c2158bc5101e1bac133860917ea0b2e25385b505c60b9c0f7870b0e02150413e8c8e84cf169c2d48bbd04ce0b82111c4fd0a1616a42c585e30b2230cc3998f4d04462edc5dd8cff08b210341ac849a8447005486d850b09fa041c080833b008a17ac2f48f570446201c4c78805063a12a45e082cb04550c7661987350e021ccc2d684c91eb609f40f1858905ce181400c86bb07ca113c186422398661cec33285ad0b1e17a425381911326088c18d84dd0a6e33c45e485230597083c86f422398661ccc7a6858f0b16)) (q (ReplayFast.packedGroup 6 0x38ac27283591d4900467128e1d1b66388406980c50d7a0a241688e26801f134c83f40098066026471580b51c3600241c6839d072e004471940098012386436e80db026203cc0078e3501ea38747128db302a20fc2008c12f1c59003e04c8e2b1c42136c0088e3301e600ac09880091c321b7404b800e81e704c471080991c5603cc0698e3509b6389c1218e251c460f641458e2f0cee34e469086d31c5a3d7c71440f381e602d470d80111c66110471684310262388404c8e2b09b634ac71385130486388a098c0991c5600243e98e18825f11041b9402b804a00ac06280c30ec203041d38e2e802338840088e2481eb00c403980751c46147c71640119b66212c0048e19035a026471583ff0dba00c400784db1c6a004403980751c4638b4122851e8023002470c86dd035a026471583ff01b633540c0400f801e004419540b581ea389c14480b502e903d67128e21001238646d986bd1c3902d6079840b013238ac1cf8e2109b6002470c81a900e2016c36e8ce70c7e3ee469c80f5016a36cc00b80070656049c4cd40f5813238ac1cf80091c3206a436e80711c42136c30540999c42002470c80970dba026409784d31c4e04c407a828902eb0314168413184863894711884b058d02666d9800919aa06d404c809f071a04bc26980091c321b7406d80331f820cec19983f302ea04c20dac09f0012386406d862518a604c41f981b50fee38ba0dac033071a036c04f80091c321894629813107e60d6419941339c4e332c711412f806604bc19a81330012386404b81b484b715bc2b887931c69095e02083c51b5e38b20dac033025e096c0048db319aa1d8419a833b07e6386406d8503026104be0048e190dba036c1c683b107560e947198e2d1c5e06b403a8761025e22fc0c0412f801238641d8881f1c6503d60048e190dba036c07a838d07620eac1d28e331c5a38bc0d680750ec2207c09b40f59b663894425803301ea0cd4269833300121b7466a812f02eb3dcc83f8e2081eb38846d980f51ee618ac3268fb906761b7471280f7a136001c0fb40f581ea03da099c3591c5d04be0048e1901b60fcc66a813281ef002470c80db117e04ba07ac0091d4d025e0d28e1c8013002404b80f39c6a034e1238e26812f3894710884b01a638cc1d08db3012e01740798e1b00e21b747f18fd919ce3ee406280f51c56136c05a860b002e001c144832b13360fcc0a4814481eb025c0798e1b00e21b7400480bf01ee03d40198c5718aa03ec19d86ca81f70d9441c84d30082095a069c03301f60e541cf8e2f01a638aa07dc84b1b66025c02e80f31c3601c436e8fe3001202fc01980fb1c561ba438540fb880e096c19984d306760d9204bc009017e02ac0798e1b01ee03d436e8033004a00ac04b81ab1c66389c3a48e351b66388407d8e2b02771ba43f540fb98ae31542038f6f04b5002670e82971c5605d471a803300120e841ca8e331c5e034e2038730801303cc70d81a301f605d471a802b004a031400480c10186388402e80710dba00c4673863d01a60b1c4e1855681f70a5c715813b1c5a00240798e1b00e203d436e803309a642f419a80fb0676267c1ac8e311c6638a471781b51b65034e0798e1b034601c436e802b004a031400480c10186388402e863f0c8a0a5c715813b1c5a05d471a80f500660bf4269853f217a0cd407d833b06b238cc0698e2e85fb38840798e1b00e21b740158025018a002406080c30626389a14bc1751c6a00ac01280c5001203040618e2101e6386c36e84db073e0dc209dc0c51c4e0a5c09d82d0852f0a5c71581751c6a0e6c1af802b004a031400480c10186389c71080f31c3603dc36e803304b6134c1b387291c650a5e0ba8e351c42136c21e41758056009406280090182030c7138e2100ba03cc70d807101ee03d436e803318ae31541ba8511089638b417e81750602169428e82d11c460a2409d81d708ee19bc3038c0906ee3f8c1068171052d05d606281751c4d0bf662a8c57018a03d407b8e2706ea112c71684d305fa10f4715444b8a3605d42d243758012389c07b80f50066315c62a856d09a60bf4715843d06ea38b221ec02b004a031400480c1018638840798e1b0dba0e5c1b8c6f10dd61a221b3c07103560c4e642860a852f144425e836b101e0ba47154175852e0b42004ce210816002471181d7071a389c02e80f31c3601c407b811f0dba036c06283671c560ec41d583b31c66112c7168e35035610f45f6851319ce18fc247862502ea1c247dc821708ee0c4c1518505142e35045f5436786e238bc710840b0012388c1c6805d01e6386c03886dd01b61c0c71a83b5075e38cc71681ab087a0ba4052863f0e4e085c0b9845706cd1c0e0eb838d01e6386c36e80b509b619dc1638d3903561d0c71982e9075a38b21b8c40b0012388c1c680ad1c4e38840798e1b0dba00ac1d28371074e38ac71a8e3309b606ac163440b9b66033471240099c4e102c14a800888170e34710805d01e6386c03886dd19ce3f8c31f8fb91fb2085c2058e350ffa0eac1d18e2b1c5e136c3818743871a1d0c19247fd81e6386c03886dd071a388402e863f042e102c0188219091f38b471a838d00e21b7402e863f042e3f8c1aa8fd919ce18f42888819062610f471983b1074e38ac71784db05d2155419283bd06d10c4e1c68033003e) (ReplayFast.packedGroup 6 0x80415941bb838636a20dac2c30331057e2ea815f0c3e1cf20bac5e71e7d05c615f828682773fcc2ba4135876e1272099c91f020a2832098c915020a280a07dc3bd1fa503de336834b1c1503d625386a081e708f416340d982d211241af8ef8818b0afc139810d050d030e2d5907a816b14e42b9409f8a6a134204bc537213d0236068896080f30a441fb8f9680cb3d14616820b04a205ca028c26b024e10846b6402b985a05a462d8746803b06e423f4017857a30ea008c2bd05bd003e04780231bad00260288220800b158c2b583af0a4d000e710864b0006007406c80091c5a387400b8e2b001e38646d98e21000a18946298d8906b2119c38a83f309a61fe435f4009801e38641cd8010800b3874710800f1c3236cc0a8801d01b200ac00180171c56030c032800906b20014714847b0eb6134c1f9907f1ee61afa015c0030512388404f800f1c3200740618db319aa1e1a00bc00f1c320e7c008c0111c69000e710800f1b6633540078e19003a030c6d9801705a6000c31586351c3a06941038455039d000e00e80c31b66019403c8003005501e60078ea6805738940078e19003a030c0568db300b206ec7f1899b0af61894303800707e63f040c1833b063e134c19b8e2a801336cc020801d018636cc00480c50262019200bc01d0e3e389a007ce311c4a388411c8db3003a030c015834f1c5e005c70e80b50c6a0574007402b9b66389471080f30cbe005e01580171c56101c7198e311b6600740618e1d02ba069c24681cf05a6389c14a82ce802f3894710823900560fcc03c862513423624375808d01ee060c00b8326811b036400e40799b660074718834701ea387a015c009018a1f8c0a3401d9c4a212c04b8e2b01f600741d881751c6500766d9801d19aa025c7158e251c4203ec00e8e191c4e03140d48e1b00f2018c0d68e330e9238d40158e2f0ae2332c7118239109604cc316868b0e82387a00ec08d005638bc00e80971c56018c7128e21047236cc00480c5028e05041448149026618946c4847703ee07f4711800709a601ec85e870d018238b47148245026a38d2099c08d005638bc04b8e2b1b66389442580c91f8238a419d80d385e20cca046c02b1c5e025c71580631b663894710884b018a389c6658e23011a134c1458d890c4a38c441a871c811b389c07d802b1c5e025c7158db31c4a388442580d31c3206b47198e3119aa0d3c7e0899f0119034e1f9802b1c5e007404b8e2b1c4238944258db3080e38c47198835069e122c1ab80f31c5a1b7c1e180d3070103ee07d8e23012e38ac03180c50266332c71341339b660164712884b1c4208e404b8e2b075638b41d88e331a0e1a0c0158e2f076638d42b8825d05a603ec71180c5188a389a07dc02b1c5e007404b8e2b1c4a388411c8db3109601640628073058e3f8c2698355019238a417880fb1c920cd471a80bf01460b4c3848e2681f736cc7128e21067603ca064c04106961ef2015c02b0276025c71580c909a61efc07d813305f238ca099c4071d4d03260648e2d1c6a025c71583a5018a018c09d8e271996388c2898e21003a389411c828b0cee194c307855481f7025c71583a5003a018c7128e210472212c06280fb058e04ca07dce251c4208e442580c91c5a01d46d9801d012e38ac1d280fb09a602d4718413b812e0d6471540c99c4e025c71583a500c636cc7128e21018a332c71183590e2a134c064828b1c523624020862521360d34718401d812e38ac09d8e2f003a05c471a839b1c5a06461ac8714827704ec7198e27012e38ac0318395071e38d4716807d0e9105c606280971c56018c00e8e35073638b47de838d1c4e332c196835908cd007609d8e331c4e025c7158063003a1d2209dce27012e38ac03180c507260e841cc8e2f1c6a38b41238fbc81ef136c09d4097812e38bc07b813b805638d207bcdb31c4a388411c884b0275025e18d8e251c4208e46d9884b018a1bfc07b8345072238d430b84d302e2388c03d82450182018470c8097032201d43aa8e2d0a16159a0c8c05903763f8c41c8b2f0c4a181c0038fc1024e07da0b8ce211b66389411c839110960d1430b84d30dfe38d418d80f703ae389c1238191012e38644ce807900fa386c71682e90ada03cc288867d0dae08340b8836a832338840eb8073072236cc1a28e250472212c02c8009018a06ec7f18b2f0c4a181c1f98fc103ee052409381411c3103262c680c91f4105d623281ad1c3104fe1a287bc826b0edc1a58385078a0b943de85390c4a1a341b441318dea3872097c63b0c5904a60c8803f08c103de7158e210e4a38d437f8db281eb00fc061806881e708e44258009018a0d543038fc101ee052466a8289027d034e178884b078e15c435d8e34811b38a4020834f04b60f14716862f0c5a1a2c3128c53069e08e442580c5075642f44cf83f31c5210b471984071c32389c12d825d05a6023406987050269034e0d482571c35023602086251b12189c1a782391096016412182471c4638d40398477072a06ec04681290eb902d61a3834d1c5611ec7144099896e1342015ce211c4a38744258579018a017411c8db31c3e074c718815d135a3ebc14486251b12060c06984d31c4e1e4c3248e331c4600ac2b38e2c805f0bc435d402d8a5e08ca015c1a71a0d0076004802d003a00bc03e8e2d072e))))) (q (q (q (ReplayFast.packedGroup 6 0x55c4348137119905ae50c845111a1055e2ae889f0aba2f940e18920826f070c2288a191ba23e9a08dc60f11a5041610090d482070aec161819111f2114422b8afc81ff414c16a40c78ac22d9a041c59705fe104a03fc19105860c7201dc5e70076128a033ca2b08a22352021ca7308a2239201dc0ff053e0644161817502fe00ec15d82c91d6900ee2f3849f090603fc01d804300ce05241f9807f010638e423d8f730c5639444b58e4a810703fc021803b0906019c03f8167029206441f982c3057e0aec850822502362fa406d8a2100b201c474b8f2b1dfa3b6478f847b05ca075401f857c80ff0aec09c8165059239e2033c14905860aec07e803d02ce04e420382c91d8a032c03f865f06aa019c72c8f2517d20d0478f407f8346061c06581ca8087010c07f814907e60aec32f8fbb08f6374c09c82c91bf9010e24180ff0076010c0a48ddb0346061c0e580d11be9010e0a4819107e6020c23d8f73008636ec1128deb03aa3782021c08301c6016c03882c31b7642845f48e0f1bc2429c702403b81fe052424183f3043601fc0c481a3018e0bbc32f804300763eec23d80839b8e05946e9407f87e6120c03f81690292040c23d8e8d02ca376c23e8082820705247dd8f730cbe18ac063885d1bb503fe0ab819105860afc2f3821b022e0ee4238846f02fe04dc030840701fe399c740807100be128c23e8e6d214208945f481a31d0a39cc7378e751cfe0e5c174823703aa0134068816b06f103fe161817f057e0414166816f1d6e017c15f82c3020a0b340b7876702fe045c15d85e7094611f4850822501ae030411a8ea91d723acc7578eab01a201240ea8103037a03fc0b6410390d2017c0818885037e05b2166c131112504de0c882c3077211c40bf82bf022e055c1f982bb0bce17b430b82c9059a31141448235048e128c23e90a10a4a04dc082863502de061c09888a31d823b442898ecc826f39b47338e631cea3a1c74280710346038c068839b026d185e1dc84710c2e055a082c1050adb15b4433461783220b0c0bf82bf022e185a31acea91d123ae47598ebb0296397230bce791d6a061c7624105820a2772307c4511435055e1dc82c30576248c0ab82c908b21d1c150892082af0b0c15f88511d8a045c73c81571bf9126e2288ba68667070c61242eb9dea24520c8c5e705d60b0c8028ac308d227141f38411093610542e28190865b064c0c7822285d7183c15d82c3057e0bac48888cb08aa243c475833311f10bae15f82c313fa0b0c17586170b920aec307843107e62c345d98a5f065a116408e81690d9d18b608288a08c2f185c316863505760b0c47f46358c6a0b0c15f8f108c6b0b0c31a84550c7518d61f38635088a116416186491f4e0994325874b0ea21a4433f828105b2061c48b464985860bae1758aa88c6b05a431a84590c5a185c15d82c3057e192422a84570c9a0afc502464d8c962aa2324c649119e23b4325cfa719f24242324c45311ee233431dc453066623a231ac2c3158618c61f384108c5b183c161890e8c2f0b0c488460f8586183c2e0856b87ce4014234856a8c1f0b0c70b440f87ce103a305cb110a8e2c4a194c3a106510cb65da832d14bd181e6128f9a8bc30474352908e8adb23ac082887c881f103c221432d84d60cb47cb456b958610422b3cc2d19f23e5a207c3e7023a2b0c207455da1323e9a2adc2370da915660c382d88aaf16cc2d68a6c818f068c0634337838e0cda28fc52b0ab511fe018847e8a3b0af4839451b872e3f12281c5d921810ebe1d788b089a30fd4852443f8b9a10fa184c5d90611132e2958558897f01bc86241af835e320a247c53320b5122e295904688ff007c7eb414d829e053221fc5ad087d04f62e4813c883f0dd420f43298d9a417a063c0c7065111ee0d490d0836306c466540f781ee11de336834706860cfc70140f781ee11dc1a683491c1111de799834f1c0103de07b8f34839b0bc40e6433785b230a419b44758d3a0a3a0afc12702bd11ce1b982b288cb0b0c18c44618a6e3132225c26b0b7d10f666f85d0885b03f47ff440b867a0f121fbc53f0b6a0dda1ecc5a90ea50f1e84486b71e890f1625384dc81ef03dc79e425f8a6a097a1e1c2650bd617842f68fa303ca265c6ca82c31632248c08281c319250e665f9816f126d0e4e1c98c0f0a8e30521c9c53b0a7e302a1c7cc13183214e460b41f98cde18c462e81f886db11cc1b680c102ef11d40bb438da15e07ba1c2c5270a420e06122856a86ef1c842b940f58a7e03d21bac375083a40821bac88d08422d221b9c0730cf50dc614e896286d73e44147436988a625f204cc52d01310d9e1358540808b07943808691008a132a1b2c4a50b02358429143579f361d1c39f84890dc50cde2138f9a866716b419985f50e8e1d4424886e2865b35c43a587510d221a9433f832d193d0cce22c8489023a05a4111432d85b21c5c15a432b8bfe0042193cb5506162dea189c00d1b86217c3ef404784ca011a180c2fb06650086010803102290bf6089810d097d0be629d8ff6859f066c027819882db01d40b642c784063eb2078c0f11b690a5e237849d074a1052145c5170d520aca12ecc37013d08362fe820c84b7149c1d78e3c84af14cc119425183862d82106c5d918fd081e71f8f8f1b6107f62ae879883ef0afc8218286839f) (q (ReplayFast.packedGroup 6 0x29e29785ee80c700340899044801b144c0064061895e32d2014c601094500961719094803710840af400d801a0aac0318029014e2f8c2858439001a0c5422c808b0172003418a8061004a006c08c81251fa20f0a05cc00d062a11a476740a79b8600a41db800d0172029c28584fd109220fc1eb831508b23e54426406385460032014cbe300c60b541ae802900360c5a16ac50717c5092e22c8314837f048c69e41298a5e148a092c3b90ec9048629c8fde81933624312909a80af098c2dc8db10e961d3480486910d3a32bc148400d801a02e405383ad0a3606fc09087d701920f5402b41218f8e00341d6851b037e0fb428684fd0ed620fc02b83b7024a20742d88f4b084215dc39d824b04a6186c2b9812100c601840948e0b07fe374a094c06300c20b547798e9f1dc2049c09442d580c21fac1ff8e90837f1f6c27e883c819313ec27e87dc80af00341d680c900ae06fc18982d509fa1f7a189c4fd0fa10b5603180610c660b5422c83aa837f2074092c63308b204860458840819313c428387d680af173406483130192018c1ae830509fa16c42e8873b0c361cd438083ad07da003403180610ed6201c41783ef084213242ba8573095a12ac06a80571c16379c6e98391024a3f2202bc06300c2015c01f87bd1956189409089a10d723a7a064c0c90b62174439f867f075a0fb40318537037e0d7418284fd0ed61084262832d0a6e1f1c2e887350d4a1c041d6800d00c2015c27e8807105e1e341f78837099214bc2528585095a12ac29187bb212a080415c8de71d220efc071803f195506fe2e6851b07da003403187630a1e1f6425e87df09da171c3d880510f4903262d885d10e6a1c041d683ed001a018c29387630faa10843bc8cf3037e14f419682e3064a425469c8de71dee18bc06441bf8ba21cec30d81bf0ae5149e031835d060a33cc27e882e837f174439a8713001a1f542548cf3037e1f3228dc3ad001a13dc28587d6875b0eb440885138a1a2f8a230c37f0bf10eb6230880b075a00342d785d10e663d3401387de875b141c1d68800898b1f1c030824f1b9602da230c3ad001a142c28087d4875b11841d6447d9df63d121d6ce470e6a1c0425384c70992202c28583ac88c315bc26385cd09a6143c72387350e02129c26483050e76186c031835d076e3e3440a44398172029c1eb43ed853e0fb2217c5af0a7210f21f7ccf5105d0fb615383ed055e20421f6c7a70f3e16cc2e887350d2201847c580fd02cd0f3e29a8c88878711643a3876e877f032c0668d0a877717f406143b988421fca1d6c7e10f9d030e29980c28757018c2308dcc848b1484293824521990e661cc8a9b077e2a821ccc3bb07822ab21cac45315350e4e29c838f837e15ca051c39501450df61d5868508cd0dae03780751c8109de2e4841305aa16742d18276865b3cf42b88f12865316c42ab431d80e601bc03a8e4c84ef2f6c13b42ef8bb61694174c3ef07da00da172c45716f5031e25b80c707090b3638087131b260e0c41042258b5e3392111c3cf0afd085629784c50422148a0e5c0710dc106fe1be8514837b3d247a78db083233ea45ff8fac81ff03fc7b3418988ae2dfa0c3c45716dd05fe4378a5b084229a20b7c7150b8a10420b6c393071d05ae28d8439042904c66e88026823706cc1d689830066329a08bc4a71b1d040e10884c503c101fe1b582d880cf1a8c616403b807606441618eee80873d7c290403b83220fcc16182bf090600ec0818117008601fc033811b02d605b409b86a5185a04c448a81370d4a30b406f86911c7e0124135816f08663c620b7c5e702b2127c08584590c8235c46298ed482db046c49185b3037a1e8a0b5ca11090604dc3528c2d119a04c613585b31ed605bc0c3813104d23c641948d508237179c1f9816b17a643740a4811b04463c640b684331251046e1358483093e11647cb8f851ae21d2c06881a51daa1a947dd8c2d0cbe05b40e540678086040c03f826b0076045c0c883f305860afc033816b05021a3c3488f4d0d3213643588f45185a1f0c1cc85b917ca17cc7cb8f0705ae0e8411f815320a1019e021807f0322179c16182bf00ce046a09bc5e70e96419c7d3411b8b66174439a8733093e1a947a68459185a3e9c469816f1435019e2d9826b0f1d010e08182bf026e0b0c0c8811700ce010c1dc8459037e046c2ae88e308a229c208dc1bf11ba046c53481870c95046e52e816f0445045e09b81910586045c02181170206064416182bf02fe0abc27d8505023606244298933078624c20c4c1bd0d6218b464f868f09b230b40c481c305b106f63528c2d02de2ea20bfcac1022f179c833813705760b2408185cd0076120c1f982c3057e05fc7cb8f190e961a9408b826b185a35c40a9847b0c9e191c21741179f2e1d2c3488f19055e045c0de81590ad906f66e0815d1f16219a0bfc1370206064416182bf037a05fc1578116837b28a40de81bf93a6114446341bd865a23720bfc19105860c7409b81910586237c09b82bb059206441618e7b08e205fc7328103057e05bc4e98be503860abc438418990a605bc452417582a636f203bc077045105b60b78ba682af0b646148c32826f0a7c0c88ecf057e0b0c01d8103054204dc86e83b908b23e9c3a8867f05b205640c98850826f01fc08182bf0586064415085e720ce) (ReplayFast.packedGroup 6 0x197c27884f7053213f407585c50b9a123438680f1084a10a40bb861681e31c34164830f0b9a123415f821b0b56134c2ea87350e2605bc1438113021a0fbc7678b0b08f219bc17e81d101e20784100875503ee149c34441f786160be45bc416f8e1a0c3c2e285a30b4209cc141874303ee05dc0b786b91c9e116432e4177938a37540bb41f78b8a0afc6dc819f011207dc1978fe481d7197c278829909fa0afc2e6848d0b9a107c18782c90eb60a1c0758e970e923c7a337c66f10121b34533475b859209cc0a187550e923a5a3aac2c91e3d16562ca81828ea70c2c44747498baa3fb4399830b0d322dbc553888f0896294232fc4f10cbd1c3638682e48e8741bc23c474185ee41e232fc4f70cbd024e8118653085212a404946e386162a9a32fc2990cbe404c2e887350d4a1b8c53347298852227232fc2990cbd1c7e38f8b588e4b0cbc27643ef8bb6356c1f383ee8e4310a4450471f883a2e6a38bc7171135197e32f82ab0e3e16b48148b131f86264238fcac1179a265c5358203092a0aac58c465f89fa173424684d30e820a8c3a18f9b0e7e19fc32f871f0e52253232fc7431f361cd439087248a4f3e6c3998f4d0b5a149c64c865e8e8729ac2d985cf0e6a1cfc390867f138e3eac59c471f8e3e251a390c6a50e411d0621490250ca6408c437887d1142080c2d990008e63297422888dc8e570cbc19547299f56290a392cbcd157603cc58947218dea1baa38fca391f2629aa38ec953130e112c42d47179576112c5ca470d8d9e40a435440eda0d203b46ac470b84c616fa384d039190d1c16453844b159d1c0e37a8bbe8dff1a642df46f58a7606f2378cfd5175d1bae5e68ac10902265a374c4591cb51b8e5e4899309022af2370c547037905de23481768dbf0e8431c466f908a30344194669901219bc5e8455d8aba115c33446dd87ce11a472d46d3a05a2e5a368ca5f084e21ba175c2eb08ae11445b846cf923a115c5bc46cd8cde2f22365cc5f1c7e28ba12bc2c30112095a35fca61177212044c640178a6216a400b46bd9fba281235dca4916362a64225888a8d73318452f417782ee0f9c20b8f268657168c1398948815302ac05482d106551aa60c489228d471e2c3c48960804309c401046a194a2115c46e468d8d4a19fc23e468b941624fc24089e28d13294c2278a6e866f28fc53a8a7d066e21d2342c5ad0be50b96172891e8ad315a41684187883a061c489466f837a19bc3a3467b84060d8a337c54f0cdb3d2439f867f037a0e8466b82d7034e023232fc0f315ad194e21488968c9f0b0c1ec464d81de0452325c20104bd19263008f5c8c8f14d46ca4561938a37542b04641a1262eb231dc459218d18d629a82328c670b0463446318b92412207fc4b901fd155e2ab8b908c5f395448c44219726108444c45658aca246a316c01f1a2d0b3e1678d171ab105de1f3817683bf077c292462ba00e2eaa031c063033d185e8178892891312243a3460f97361084450460788a62c1a2f0c3a50601167634382588afb06e406045779762114c5bd43b98772128a2b6c46b018115862348c728abb249c227890c8aaf108444b453d8e56317a293cb27190e2cb2260cee31b6103c6078892c87d30fa41f744918a6e217a0a5cf8b141503760a580dc891b019c5ab445d88d218c2152c6a5031630b2033c3ad00ce3f1a0b7c11d07ce05bc563406780ce092c5ac407986de1482033ca4b0b662d6454e807900ce3344579865d0ba62fc422c845d0e6a2bbc2f08af080cf06145a6833717e20a945a4806709223c62033c459091a11740338ddf169510561008533206901e603c841516b112b624f8469161510562fe905d093d0a961358f490cba06f43038d3d0e6a1cfc1d086a50cfe3d1415a82d7046e0a920b7cbd502de1052152c0d10da10046300801080f32d5c1d68a9d00f206145ac8b4f14962d544f98c330d9e160c7ab8d7310be022c39a81ab0866078c06f85450a761a94032415f8d6e3ed2082c469062901e65ab8079075903ce13585ad037a3d2466b87350e661cfc32e81a70d4a1a6433f83a11e8a0a3c16b80d101e501e60af8105054a041454e818502be10c45ac85ad14962bb41358b6110be30cc0458491034e0e8439a87330d4a3d3434c8c2d00f213041484105820a2d641258fc6820b2a745aa8b591f3632642fb8d310e6a1cfc29b86a50cfe292c2568b5316a204147a2451b9e8a0b5c844824f0d6d144e29d9086854b0a941538424854b0c541528469083d13163a58c868497092c04544c181c61bca256cb5515da3eac4b944a58abe158406043ab87562d9a146c28d120a113c480445591b211445264447888e115c22a8b44888f241c22989008873239c22b8a9a87ff255c6ac4395872a2a7a13bc24f087900860108286801b003413b42ef801a0bba174c00d05d10db6006836c836300340d841f7801a07da12ec00d04b903c600680f087df003426042fd801a0bf20fec00d03f90026006800887db003482743d7801a30da110c00d04410f0e0069042877f003466540c1801a03021dcc00d1ea900de0068036875b240c22b8b408757119c276432d808a1c8a18bc9bb088d0c4e86484a085ab0804291428d88ae11445a1415f9682113c5a541258e463f7a08cc00d05d242b401b40b9801a0a3205bc0b71fce3f7a04bc201012d))) (q (q (ReplayFast.packedGroup 6 0x29842d68cf30e76186c528850b070e3f3453340198b66174439a86911f1601ac02487330d32098c14987130952303467981e3028a1504133845708a20b9c30880190c2a190c20e830c812716cc2e887331e9a06f404985010411024e2d985d10e6a1c0400d82fd0126019a17ec1bd0b6617443998f4d0a1608264508c87113906f62d985d10e663d3400d8429037a14042838b55190e2d620dec5b3037a006c01884290ba21ccc7a685cd091a2b046d88c870a8e2af427a8ab8837b173400d902b02de06f42838b0e837b16cc2e88735163212a4547836710be022c1ee86e90c15051602485d10e6a1c4c2548c0d19e6078c2a080e105ce1c3c66640318b661744399869904d60a440a98b608037006c0188a6481d712d446b403180361a84018863301d6006c80787331e9a299c531802714d500c6280801b0c6605140de80eb128e298c5308a290baa080c39a871300623fda0dec5ab0dde060e16481d0828b1ae400dc01b028a1b3a00dc5b3028a173c39a818300361ccc7a686a50de233bc802817702d217146168ae515c6009c56d41838a0205140de820903062ee407585b30b9e1cfc33f87350d4a1c044c88bc1157611f46474209837a16cc0a285cf0e7e19fc39a86a50d22282c131827f1626264423e8aba837b006c01d85330b6605142e787350d4a322455d41839626051631980eb028a159437086a8826704cc44e4145830616cc10485cf0e76186c0a2863301d606f417e81830412051431980eb037a0c6c37080f315b90c6e574867b139506f616085b30b9e1cfc33f87331e9a1cec30d87350d4a14d42838c89037a1bd418d41bd84362ba47cb81bd0dc2335c16b854d0a9e069c403883b01190c6e5e38b590a7235ec5bf42fd8dea265c0908bc6828b08240a242c792ca2c5458882c7151d08662cc832a841314040c1c63301d6060c7a487350d4a082437086ea8413263c2408ab8830718cc0758183041208645db86e1177d08667a4873b0c36199439a8701057e16cc191901516ee102c5bd8533210e151c5bf420996a21b845ac41838c6603ac0c182090a161c0c5dd42099e921cec30d87350e26086c07585b309523034191850b0cd21bd45bf8393178d060e2d98b0f162212a42e787350e761c04389861b1b262be480a8aed0a160e4c58a4163a11a3c1a0b0ce43009a303425485b304c63e2c0f18ea105260b9c07086130c221a0430a8435086e404428c8c2d047e08220a2cb1519322c6200dc01b14ca006c2ea87330d321c5a030c201059500c62a38a6a803700c400d806109e214045258a5b14c62e3c533414392de251a030c01b0062175439a87011496298480a8a50806301847a487330d321cec30d87350e261c042e6801b0c6603ac17e816302c2049c225850f00622ae47a487330d32112c39d861b0b660c6c55e403184f6086c29a82cb0402060c0a18145006202ec10c41839d1e3a4c7488dd303a608e441580cd0cc6199c6c486870306089412c42fd8a020c847a487350d4a006c17e83798d7e2ada17ec5b305fa0c8a190c63301d6195c100845b06420eec70b43218a66116c7a487350e26185c32084af0a2e151c727431b895e048429c89731d32261a17ecf490e661a6439a86a50b9a123438e84810dc5098622b8a508037006c52d85b10036142c53382610a0e2982130c5d50e6a1c4c1918a5107064044083c53b14d5006e00d889100c23d2439a87010e261cec30d801b020e03ac2858163972e2e4c2578121044a261c10082cb16de14d41c98d931721041e00d8f490e6a1a445008e3f1f16041c08081630a0e2e420b1c7f50fe216cc254832303c63a84173801916de113c1f2401b80c23d2439d861b0e6a1c4c380816301d6006c2858161913222742578121044a216c10082cb111e14d41c98d93112d006e030816301d60cec28585071e921cec30d87330d32112c0b082fd0035058615f8953157a048455c401b9e921ccc34c844b157216cc0938f490e661b9c2008403073a1cf430f873b0cca152c00d8497101a2eec1308f590646013414380fd02c10bf67a487330d32161c2df416389fa01847a4873b0cca16cc19d850b02c6226444e8869095e14e41318ea109ba0ff469e41639e921ccc34c831b00360bf4504401b824e3d24399869908961cf430f873b0c3619942d984af0a960c8409082250a7210bc05a84df04a601740f983790412070433e801b02c60d5401e87bc8637049c5068f0717a101862e6806101d60ac2030cb091476173c18d873b0cca15245888b1500c22bb22a4c501161e2c4457684a91d32151c58c431b89fa142c58884af0a0e28ec2e7873b0c36199439a8701162a14e405a84dd076e0c6c2a4835c8c67173415846178b5618ca2a4c3051b262c3a1bfc53910420dfc2b94307860e26d20b0c127003605840e081c510710c862578549064213722a5c4af0a96425a25ac457146d102e29c840b016903fe25a80fe80cf173403342238bfa088a23fc03308fd0dae038836a8b7703947a0425b84b6148a293c1ab0de5123e15d848e86db0f9c1b6442188422f12255c2410fd507860f0899484bb1fec12e40618b76018223cd01513f50c1e23e8ad685fb1ccc13186fe85f30c1c25584c883ef0ef47a341e192e6108c4c5416f910a10a457640eb854e0a8c07540f18b8a168439283c281d7) (ReplayFast.packedGroup 6 0x2be4128890a8807236c52b886d037628da200c35f0bf10ff6234811887cb393c32085470de107c61f28cf119f507ae5db8bbf0a7e2eea0a5c5a30295001e0f5800703e10c86261832087d7003c7e743e98b7217cc23a874c87cb2f4465e8bcc87c737fc790834b1e5d0f865e7853b17a50e4e1c98bbc87b311a420743bb801e05b46098db115050e4e1858b7c86f3215c430886510b2215469880f2866b107c180432b801e37c2191c5990e550c061808dfc83bf0cd47248715017e077a190c52b0916148218dcdfd06823c92186cc070a763002002c21300090c1e6088c8f1809077611482330a5e0772181c30b12f907661858b72822b04540ec834d069e3c320eccdf3069237ba08ac1151be9059e0b381d886033cb41a58f1e837b0c040de834106963c8a180cf1d1bee0d1478d42fd8bb212f41f583e9006d0bee71e8384841340944ca41f983f23d8a0decdf9067a37ea0d7c52f1b8904be097882a800b001429140ad815a0e120c9c5230a4a01f405c411592d23c5a019d0191795008e01980230229064630e83d4830f139c17d8f6d0601059e123856882c30e9c24f40a183a607e4050414b8b420c0a0a2c49b1241048605f8a7e8223172409c845c820f176c1ec409d9d3a22f2049c4af0a8e3a8c1fa84dc80772d9421488ae803722142138b0c803342442ac8c9e801f00640078a648033003c00d801900763bc42348093093a3ec453583b714ce14ec1bb409388d227141f381908037140400d403b801e1a8400d8501001e006400d8a390076296c53389470b62093c083843c80773bc42ed85a90dde0ca453585d10e761ccc30d8f4d14ce007e29d80931f3d006e090801b001e298200dc00f0032007c5358c330e6a1cec35287131de2006c01d8469138a0f9c24f835f1baa17942fe8e371b3a144c540401f801e294452d85b119e60c2c525814514d5006e4a389d1145209945ee40198d72003e00780190b66006c2e887350d4a1b3c08882c11576423c0cc400f8032282c00784c716262aec2d985d10e6a1a4471f873f0cfe1a9423e8160801f0064367801f003602740a5800f030d007e00d81490032052c00f8a0b00d616cc2e8873f0cfe1cd435283070b66174439a86a50e661a64131878f00d60124149896f03c61e444ad8c2d1e8a422477682911ed608dc10586b70cfa129c2dd908a82c316cc2e8873f0cfe1cd4352806b04c61e3c0248f450ab60b5a0a5c14b00321b3a0a5c5b30ba21cd400d80190d22052c0da85b30ba21cd43528169185a006455d414b81fa04440a5409d80321bc200fc0191625003e08882c1033e06640b381af138a11a4007849c803306f438681bd0326007c00c801b029206142d985d10e7e19fc3998f4d0e6a1a9424181611d9e36c47cb8fe105ae055c2a7854d034e2034404809c82c340148478160837b006400f85fd0b6617443998f4d093e11642348f971d9d064e00c801f161627146ea846907ce36741af85b3037a174439a8713162a20840c98b34837b17f425641938e663d3439d861b0a76024c2f841919baa367209ac30b15d9024e22c81350ae5006600c85b30ba21cd435280931316120455a40938b66174439a86a508a6064200cc01b054e006c00f8093029200640de85350b66174439a86a5007617345b9844f173a32240c99060837b006c0a48093003e00642e6842308a62d040c98ec6803306f435e8019175506f635e801916e9024e70b801b054e006c0c28149012614042bb86f51c9d024e35e809321b1064e29a803b0b52176c2f784ff0c0506464be8481154d061e08882c112ea06620b0cabd1fc22b02090c2a70035007e00d82a7003d00c64f9841d1401007e00f81930061007e00f870d02c200c400f84ff030e0eb200fc5b30ba21cd43488f8b01fa00c40b0801b003e04820bbcb97083a2d52090c5cd0a0e106204ec0d10e3500c601881770e1900c60b080310a020822018c031003616cc2e887350d223e2c07e801e8063385c0bb8161098e00c400d8149030a048435e8577013a13c432041218586058429a817709e215dc3209083032102762d985d10e76186c090809d12a505de28081608217114c553409d80d616cc2e887350d223e2c02482630e661a64352867b185a0d8c14880e303aa07b404e810a82c3006c0b08177032716cc2e887331e9a280420e89f30326319c5068fe11421064e500841b140905de2d985d10e6a1a440a480191f1618ac07e801f0c5d0586018801b02c23a6c0a4862f0b66174439a86911f16024c0c98da882c305dc503817702c206f46338209941a1bd450841bd8b66174439a870102ff11e44f94177803616cc2e887350d223e2c07e8149030a024c2d985d10e6a1a940bb81b5211e2ada0bbc5b30ba21cd4352837882c305847888161003605244958e0d0125058686c81850036052435e80938b663d64191804d0ba21cd43898c0d09521ccc34c86a50d22098c7c581e31d420a4c0b083e107c61c42018cde5003600c4049801f82ce32740cc81970bce127c25181b70f36007c0a340938b6603f40888e1313d500c68328b0c8037024c53280931136006c0498b1300622aea049c09310de024c00d85cd085205dc0bf86d114961cc423483e714d6396c0de8a6282ef006c04985cd02fe1b4453581bd14c617140bb8ef0837b151c42f41459866)) (q (ReplayFast.packedGroup 6 0x13c10082b30d4e1a9434e86ab0d620a4416c815102a60d4c1de8b8c811f0a8c15480230042141c2788099054e023c16484b70a5a015405682c1019e18d463a8089062220641c282f50225033e4ca80b7849e3fd416b8ee51bda3c1435a80cf068a186c2558fde815b023c16484b70a5a015405682bf0c6a31d440c8385017a0ed418b8144815b02b41278ff51dca37b478280cf068a242425580b6815b26fc461853f05f9023e57b8b330a7e009c3a7861b1af62c12011c0210a0e13c404c84b70a5a008c04780ad0582036431a8c7501120c4440c838505ea0ed42218ece81b33ec42e8873f0cfe3eac4cb40ad811e008c01084f11f62174439f867f0e6a1a9415381df009e080481e408f80460a8c154802109e23ec42e8873f0cfe1ccc7a687350d4a141c04c82a7011e0b047d580d9015a025c42f40ad804e25647a2894a811f3ec42e8873f0cfe12dc296805520fa023c20f80ad043205c2056cfab2049023e25b852d011e0afc0568634811f3ec42e8873f0cfe1ccc7a68fab06f2009c0dd88c08047008c1518b1880470a8c01084f11f6217443998f4d0e6a1a942838099054e16ac011814b05820a1c0b785a30b3209c4139808f01b318d463a84911031023e25b852d0bb209541228009043e0804013808e815b31d40568be680470a8c01084f10132141c153805320fa04347e58022811f2a4c7a28a4080470b8425b852d044200dc40c838505ea0ed42218b0a80430a8c154808f01ce003c0b68021182a303c5438c1915ce12bc77c85b519ee1d2c3528367185a0f7421a80d917dd008615182a901ce003c164808f02da158c010833b04f6008c10d8edb03d204bc59f41e9811e0a8c073800f055205b416485630042008c76d821b067609ec0f4812f9e123bac6ff8253007e04bc03441e985520a8c13d8b3716662cac2da8c6d1e1207a46ff4023801e05b40118091042607e416589bf1816080c5418c0b0b7231b217ec02702621d3c0e1861b1fbe218a05bc995113e070c05b42cb95be257c141c53f004e0f6c7ef421396662cac523896d152e14fc0138d4704d61d2c3a786a50c363dfc15942099102070c47941df85ae0b64127886503862312073c08f0552077c0738bc517a614bc15f8bcf004e1d2c3528abf191229a2073c1df0a5e0afc0478fb101ce174439a86a51582322453540e7811e3ec40ef8209216a0a8c04781df057e14bc7d88209100e1744045885f0e6a1cfc2a185450d4a19fc588815705ae03440d3804f04022ae464482b705661eac219818b01ce2662104c2a317862c542e887350e7e1a9433f852f057e086c153885f0aa2154c55e8c8905ae0b643d687af10ee07140e0896083bf0aa404782a303be2f4c5e28bcf03f3009c29f874f0c3615d458b81eb849e26520efc08f05463ec40ef85d10e6a1cfc38086a50cfe07ac0fc830713962ba459e847d151107e635281f91d162b044cb8a6b08fa2c620fccb2d1f5626e20f5cb3513823eac60841df9f6217443998f4d10be077c01381eb1d161cfc33f87350d4a2af458a8a6708fa264a0efcbc30ba21cfc33f8b1105ae093c4c741bd82961aa20cec5650a7e0b920c3c2a91d91056e1fe85ca82973ec42e887331e9a04562b2802705c9044e1da84431d9103c60078b37148e25b42408a968123003c4e68aeb18322cfc545904b0929008e0078023180626dc53d8c0716563dd46d8408f89fa008615480210a1d015638a86fd0a41013e29782ca80430c3c15182a9009e015424682c900420b04143819d0436134c13d8091001e023a048c5a10b320b04153852f04660b2c0448087078603c41d5809121921292078c3c301e20cbc1d7814a812316842cc832301ee13941d5405580420a8c0278055001e086c26982a904f60b24246808f872637dc76b8ee71e0620ac0e982390b290156154848d085614bc25e85d9021a044c14182c10b5608cc165808704220bf40c380f7007243242528520809f0a8c02a800f05520a9c08a83b7009d015604884bd00420b0415382a905460a1c2cc811500aa157c1d284ec80ab0b0402a808f033d01563728054822b123407b84e5059204541c983011e3a0d3c6fb4115822a0b2418083e30e5205bc10485711fe902460488021021a044c14182a3055212342ec81df0b560b240ad831b09ce17820adc2c907de0c6c2ec84bd0b8a169427283a5080a127c2f282ff16cd024614181df05460aa415385ab0592123419a82c9037a176425e85c50b4a101424e404f932a2f3c7fa8b1680470c34601402183be0a8c15482a700421234164830f0636138c27284e7009e003c1c98e771e3e37dc790815b0045013e24682c9061e0c6c0e88339009e02442978b670756165c1b783d881230c3c24682c90816100c0788f1f1bee01541a780911e39013e2d582870b4a17b41be8b668043077c15382a905460082011c8b5116e14ec45d4021850a0a0c26985ab0042008c164848d03a20c6c27184e509ce19342d2804f04260e4c76b8f211dce3c0c0fc8e5284270b2424680230636003c1be85210a5217942978213015602fc1ea84a283bf0a8c15482a707a21094187848d05920c0201ac71503be00d4190402380462e1a18dc347081e0c6a1a3cf1b1bee0d1c78f440f869a0cfc6fc440b861e12341648403083e3c7a201c3930c5e1d4c18584290806) (ReplayFast.packedGroup 6 0x1cd40c381230d4a1a447c580fd033205a4848873b0c361cd438984f1157640a4557837f15c1061e352868b0d4a1a447c580fd033205a46168abc8247048c50540f38a0203cc6d085b30b9e1ccc7a68ecf004e13c476f40f381ce14042d985cf0e6a1a4407981719f1603f40a5c52d013212dc28384f11f96001405580bf018e13a476981970882127a0a2c097167a11f44e5409790be025c7a2413f93ce009c4f040f3800e140429680e70b5217643248a0d0b66173c3998f4d000e277450889eb004e03ca097c53507ae02246e241278a3a0b0c1b6820f0455048e5069029142104567a28aa68227001c74d410d843a2602078cb63077a2e22075cfcb09e2028a073c4f10a0206f203cc211206d01460438089094a01e201dc72916a900ae2ea87331e9a1cec30d87350e2600ec015805081c740a430740918b96024206cc5fd07bd033e3908b58818b18041ef40c387ae0bba05cc4bd075502de2d9826b1a75001e14c8006815b0e4c5ab40a3800a02fc17d4081908e1dec3e087970fda0204411409185ee0b72047c1fd0a4501e60c9807b017201e401b408d8b9a183c81590b70da60a0c21040638a7e3f7a028cbd103e217da01dc2c7162500ae0f88fdf131e009c4cb40218e663d3408a86a8803723ac22b8aa6800f001c280802100c6008400d82a914d1006e003801b05520084015803b04d6061c24c845908d235c40938b9880770aa40108abe80570a9c154889f0043001c00d85fd0546003c2ec80c3000e006c151800f0a56176430b802b054e13dc010803b10f22a1447283331c8d00ee028808d0076094446289331c8e3a2c39a868d0e7d00ee49881c319ae142c01d408d90a6023c45940519106094447a4021800e006c151800f0a56176430b86a105460aa41538007003600ac007852b0bb2185c27b808d1f62120c1358091004201446168251014602b472384a70e6a217c045836720aa0e840748526815b03cc214850b0919028e0b48925200a1572048c8511132023e7238735054a2d82046c08d10d6023c46a408d801e14ac2fe808d0122055c0e188f11c8e1cd439987011e9a13041e588e9022e1232048c8ef011f070c0ab408d909e115c43d402b80560a8c1548b1680570a8c58c800700360a8c00785d90a56185c07582a3000e006c153800f0bb214ac30b8a8f110a00840288c2d02d200ac47d900511fa10cc045402b8546001c00d800f151e008461682c90b56062c0c7820d050a39a2010c5ad17b1006e15182a907d6001c01086570402086c15482a30ade0a9c00d802b17fa2b4c53b8829164622a441685b91e8a09ac37b86a70cea1a9434e87510d6242241488f971b620b64120812300c30e84046402b8036001c010865704020a8c153802b00c22b544558a790b6602441b1406185460a9c00380210cae080400d802b043615bc2d68061156a023c36880919e8a09ac35386a50d3a1ac4148815305b1023e2d6802310e501863a385f71f360e8439a873f0d4a19fc16c82d701a208ec12c868300c20d8c15b87a90395018651687b70f7219b2015cb25152228f42d6802397b23d1200dc2a91f9e008400386570422080415f82a3054e008c213801b11421214368401b854e0a8c00d4023845e008c1ab8b1d19ae0d8c0e388828047181c3a3845911fe113412b8417023100861548fcf0552001c15380210a161092010ce17030a0a8c15380211f62174c39a87330e7e1a9434c867f00c200ac047809117f62b544d9802314f1024615382a3030a3ec42e987350e661a64015808f0e7e19fc16c82d701a2001c352856f0e8e17dc1d081a704761a8c3208ab51d1611f435c408f9f62174c39f867f05b21cd435281c7091221944418879004622ca015c6a500562bfc5928a91110e28f422787470bee01441358c2d074235b4027c0e30a4d00ae352804f0c0e113422983e7146e00ac54640619f62174c39f867f0e661a6419b8b0f05b20b5c06880610e0a26bc4538825104e2fdc5c2824903821d1c2fb844f0dbd01862428ffa809f1aec5f8845315f5008e23e8e8a804313dc003c2a705520a8c0108023001e001c60a88b716762a1c60c85b915ce13c40b68db104d21d2c0e186a5126a120416083cf1391001e010850705460aa4011800f0042013c0b6800715d6305c0488a8b182609ac257853500c20a2a003c2a3059200841548023001e013c0b685631db602b416084c704f6023c10d80c5000e198c30c86351e123bac6ff8d890c4e022411c86c7007e09742dc831106ee0bc409f8f28811f003c051808f004e1d4433f81eb05ad02b601182a905460caa051c00f166e291c078853b0b722b32047c00f07763dd44df406385522f4a027c4f10041008e1548023179e008c15182c90042141c2788511054e3ec42e887350e7e1a9433f804f16d622e45748b3d151210a45b08f4504d60b5c0e28d3d136205446ee404f854600842788fb10ba21cd435280230592141c04c84b70a5a015418282e1054e013c42f8537213e206410082f3011e0b0463a8fcb00c5023e0ab82091e8a293c43b88e1085206ea027c5d10e661a6439d866115ea2cc45228a950f9222243e5885f04d610a40df828f09b60d440518f0480470a8c16480210a0e13c404c84b70a5a015418282a9054e008c0478b6d15d6304c45d8b3f151609ac2de80b7139a)))) (q (q (q (ReplayFast.packedGroup 6 0x82c045885f01a230241d081a71a19028e00d8de4811f14ac05d8243011d006e00d8e16813f1d4c446404f800a18ba00dc29b05560014027801b0c5e001c74d858303c6079c35086cf0b66098c25485d11c260bac67987350e761ccc21887130a82186c34c8c0d01c20b9c149860d0dae1d5c29d86a880370014317811312de001c35085b30ba2384c39a83890d4a0aec11682010035013e02790130556001c0998a671c26283204ec6a91d363d5c04e404f809e0baa046cdcf140d013e27b804f0a160aac2ed85331b2a162c046837508ba11a45ea811c809f13dc02740998b7a152a04bcd790231023602790bb04023ec42e787350d4a1a8400dcf4500350156380808d008a0152046c9ff143e045c4fc4055938225ec08b8984809f142c0028067000e18bc74d856512de0c0c267403b8d92355a01bc5b314d500c629d838e805725bc4cb40218742013a00bc30b16b1003615e83de800b13c428385cd000a030c21285d50e663d3428085770c82009c72740099d9e3b7c69a8da0800b141c2808005001a10fc2e887331e9a002480c8177190e1c7a004c021002e14040068005001200ac6d08edf1a623b3a015c2c30a6a0a2423f8107046200ac7e5829f046602240438c7505d240ec221814108d6030411582431dd100ae1618535012d005e0188501001a10fc2e8873b0c3600140158177202e07c47ef901a801b00c428080050042002401b8561011a14d4161800d204600ec11580171dbd003602a809f1f960032046c56103e2023409c8297189211646268ece806f00242808005004200c4003802b0a6a0b0c04c809f0b3e12ec25c8055046640340448631006d02662b082c31f963dec0069063033e022418882f505e204f44ab81b4801b0b0c29a85a90272351414b899f046602240064097813e0f5c0448232811b408c0b7803b019e3e4c812404382c2128a002c0210a02030c04c8007000a141c7bd90630085001600380210132030c25b85010a5a141c7e58f7b000a418c05580bf09d20f5476984a280873dec16184b70a5a067c0cc808918ea0c4440c838505ea02f41da90408043010c280843f00421742021ce170a02002404680a30a6a026425b809705f611bc24e83a90085025e2e4856a811b00c404680c5018e141c04b40c79c2e14c401880070b520bac16280d8818b02340048e170147158417540978b9a10fc04b90170066406c38f81770a7609da046ce170a0e12dc04c852d0062030c2808f7b1f96001405180bb02f64014046809681870a7c0044097887e173c39d861b1bca0b94354819d1fbe027203cc62d00f1024615e82ce80f303b41ff4055827203fa018c29b0011005e10082248013002400b850114ce29ac8148a64802f002435c80091de214b42ec80e70b52192404c82e1000e173400b903700f2083c075401781ce140404c85071f963dec29684f1096e052c0028053017e0884063400980623b1c283805501ce024423f800f0586041c1188031025e027c2d985d10e6a1a942d485350bb6005c0038fcb1b8a002413c808901860ba4224844302d206542bb809704d6192c15c40978b9a4184278825f0ac6172c82c840905563f44798887f0a7e220a048c0c500aa00c404885cd01ce0b0c2808603020d02462e680e700aa026417085d90a6a001c2d481270a0e06bc2788fcb1ef6065a02ac0c5000e00c402a80e709e2003c2ed80170b66174439a873b0d221c4c30d86bd1c7e15dc3788641085e0894048821d06d10246217822506fe043202ac03101321734073850100aa13c428380970b66174439a86911c7e1cfc33f86a501223344830847d03c102462d985d10e6a1a4471f80e31ef63f2c29684b7000a02fc0638221012205a483840e3957a16cc2e8873f0cfe1cd43528144818b00c4763405581ce140402a40918b66174439a86a50d2238fc04880c508a626145578b47183a0f0409140c595aa26cc078818681231cec30d87350d4a30b41ca809108a60e647c68aaa81232aa407d8ad080ab14b42788507057a12dc04c8fcb000a02ac05f80c709d20bcc83c819e8063039c2d4850101c614d4018800f1b2a147418a80290b360e9c2c6809e8063038c29a85a901ce031428085b3000e17342ec8099096e01e42e887330d3203cc28384f105f601547bd803104f20244131846f1a5900c64ee8031016e11bc68e40f381c6039c2ec85350b52365481b820f00f2026417080070b9a03ae28384f11ef60ac413c85d902f2043c0ad874081c703ac071800f04963b3a075c52d096e026407185010a0e03aa071c0c50a0203cc007831508d20aac80e80e30da503ce2ed80e70b5214b432485010b66174439a869102e2025e2d985d10e663d3439d861b0e6a1a94003850709e203cc09f809713de25044ff81f713f103ce511809713c5031628085a901e614d4062800f1b2a059c0e840c5818a03cc29a80e70586140404c84b704b60804283819309e20bec05e8c8b01fa06d47bd8956818b03cc0738501058614d42d480c5001e40dc1008193041e0264083823100f216cc2e787350d22001c2e68f8b01fa13c40bcc5db058619cc0da819f06da05e40cbc0890b96430c01b41938a6a16cc2e787331e9a1cd43528007032613c4644813e83270d8c4f14187983a048e10e876881e7001c28085b30b9e03cc073800f057a) (ReplayFast.packedGroup 6 0xadc33a8751004e201c27d881280df203428488128087115c3d9403d9026013c0c28139013601c403a8073090604f428182c3023611946db806f044e03e475681951ce23afc0218f01067600f46f440f98a0617ec0a2850302360b0c6db822708ca4214220807300e203e427c856303e23ac207cc039217d01be281806f097e0c740a0831d0bf60512037c5fb093e01bc03a813f06d60b0c281811b1cae169c07c8243192e170c0ee413f858604fc0cd414596b63af209fc503027e05062209084827f35341bd89568237164c3ca811b20b2074208dc593137a01d40398c8d1a861b0408d8d48827b001c09e40438bf642fc02186e4827b1e8403880730f061ed466181e50a0a200a09cc2ad102504ce00389ea8167001c4fd40b188b202aa03dc07b00fa02c405983308127327c7c58942807712f427285970a4100ce119803b0451007e027813d18661ccc7a6873b0c361cd4380800500662e545c88b6f003e40545cb8c67169100ce20e804f027a30cc3998f4d0e7619942e681390066024c09f813316a904fe0278c6709ee2d42019c03318ce2f2209cc04f027a30cc3998f4d0e76186c00285cd0ade007c5dc803309fa07c45e084a7027104f6002804f177e1c7c5cd8c670b622f445e68b7f0ba21cd416684fd178d04e62d88c33189a1cec1fa8e94826713f45e1412f800e2822053c2c3014d049e00382b0824b16cc3b6410f821e009a091c5b318c904861d28cea823b06a486740518a5e0142049c5b50125046608a8b4e819300fc06480f2822b1414089c00516ad031606880c4821f129c29f874b0e9a1d3c38086ad0c363e640f7833d0ae5042e2de853f2015025e10a809681db12f416a40c78b52191a042c9790336035c250403d807a068426a8084817f101c23340558b7a14fc7ce404f809e015400386bd12de02fa02ac0ed018e015486c40998a760acc14586750b021d4464340559f9e013c0f280550d2a196c64784fb0c81015604c8d65009f013c1568fcf0536015206ac5ad190d015600480be809f013c02a80d50e6a385c1618099013a03b200bc4fd002d03567e78c331c9d02fe00290d8809f013c02a40bb813a1d2a027cec7021e013a04cc10b1569013e2bb81150de213ec32084af05421ae472781f1086202ec7e3850721b2044c05f865b0cca19ac30d8f9903de026428a8757016a15d41bf839102d6085c24380d508c6013a05fc5b90e9e321a05dc33b09f604542b181f10de2393c32083d1095e02ec1f3850521b2044c05f845907822b1c0ec840081771904282833b21b20c3c05d90b31e720f045b941158a0a13ec70b8115015714bc1618233045a0224055411588b2044e86c85771c9e19047ca8cff0e961d44380867f1f320e1c5b98af909260b62087c0551c2e11942ed8ec68197032c38d410d874e15f2083c5b9051e40e47cb410382ae362c4b7885f01163bb406881a7047e14fc6f140ff808a049207dc5b90e120a3a00cc67f0ce219d400c40f384721b1a078c009001d03b600386bc81d716140e7836481cf3f4431480e7029a05646e440e78c5205d46df40e396ca005c5a340c78a0a3f3a062c1d7047a0dca061c2c30465030613a8102817f129c7ca863b1a0502ee18581d916fe117c5b740b78bda148a030c5c700c102ae1088096814f176405340a386162be203bc07b00ed027634886a5011d00260038008812f105c04b408f993e10b4848400d879a01e2004c0091c9e0274047800d00120aac05186d10156109c6b440ab98661cd43488f8b112a2ad40a780b6814730cc39986990e6a1a9410d80a30aee1ae42298115193242d40af40a398661ccc34c87350d4a297c2bb8ab5193242d40af8f44813b002435e408f813a002605182ab001a023c00d8011057a0c5422c81b901160b445088243048e02ac05d84fd001102ee22c808b08fe11a47f583290c1e05a42e787350e661a9434c90911466220c3858ac4815714bc6109030811f006c04780108153177437c8198811f0034090808f03720b4405583d50051028e125802a80f3024403c8956811f04843008c6f06260642006c50b0146006c263830f001a023c03384f701521d6407b83b3039242ea054c0a907a6048485440a3811e003400d8011055602a40908011057a42ec24781b11ff9023e00d82bd001a08bc047850b09ee3ec400d82ab0b9a131c18784250b9e1cec33280670152028c854812107a61d6423b8537078a2f1a051c0a92152048442f83d32155023e2ec85330bfe0044377858f0a3e14740478f87018100360068c67013b1af44b7805586d2262a01ac96f12a5003600680350056217c27b83e4806b0aac12584f71f620152006c50b001900ae0158a10801b13dc7d8801b0556015404e8fc700360aac2e684f71f62015404e8425098e0c3c29585ff015200d4051800d1d8d028e2c78d910a3e0f4c23b409d8922027202ac055019e310204ec2bd0a561764634858f0022148c11186c90121013e3f387e50c7d006e00d804e80c313f405c401b800e018400d8e9b1bca1aa4619873f0cfe1cd43528691121600645534061800e3a6c04e801b1bca25bc22b86cf0d5223ac3b987750b5a362c0ab82050116217c77681a70a76018204ece9b0146160c0f1809d0436144422b80ba817b14dc86a40bb8d5223ac3b987750b5a362c0ab8eed046e)) (q (ReplayFast.packedGroup 6 0xa2406d86fb02ca324407c812b08f60e5c65d8d6f088206cc4ab404d9aea33f461c8d671ad600541fc80cd07e60b8c64881b71a3e03240b3828901b6051a020c041187a013461540cb8b52169c1ad850e803b178c12381b90772007205bc5a903990106020803f1a0101b600a8c7680cf07ec02740658b6e1cba00cc01909f6019a00cc01916a1010e1fd815e80332d64021801900ce001c284811516aa2d3c156806d13d1010e00c8043000e2762021c019019602dc032850116aa14fc01380430e961d4400386a50cfe24e407d82d91912062c16188c880cb2d3c08984a70b6a2d5429f80271a8e1b6c1fb80430e9601740f9836717ea0b9c074804d027d00660338509003203ac13180cb0b6a134c5aa853f004e010c3a5874d0d221a94389869d1c7e327c39c8293051e0a44024818f01be07540fa81a9009e038c218811d00ca19542578821027a0bb41b340e3851a038c4b840eb819625cc21c811316aa14fc269839501c70b0c05b80670b4e17ec05380eb1b6d006600c811316a900660658067003225141b8806d0231006629f856f09a602dc03385a701c6006416180a70bde03ae2b18c80803302dc03385a7088e03ac51388d908aa00642ed8d951469038e03385fb088e019c2fd85e701760e52036c4a70a7e33dc098813b07ee1d2c3a6874f01a203cc24987010d5a19dc7cc81ef0c8a0e1c03640cb8196044c5aa811903ca351a065c00702262d5429f80cb0b6a019c4e7900b053a27a2065c0cb022a2d3c00380671fde038a09fc38702e9044e28480668197019c08580ca81f7019c00380e3855a27a205bc0e3016e17b42ef8067027e0c64297853516aa2d3c00389e913b227e450589f1022603ac4e7900304a614ec2dc826b1fc2010c63680fb0e963dac0ea8713059a05641b09010822704fc29a80e3000e27e42f680670bbe0c645a78b551a8e044a09fc0e300ce001c49c89f90a1202dc071800713d2019c5aa824f05ae1abc7a68027022713ec4fb40e380ce038c2828b4e8033009c00c8750817702ec01340e380ce032c08980670542038a07fc53f01fd038e0718973049e07943968a4a822702dc57640e381c603ae150806681c7038c5ac85ed00ce177c18c8b55075a292c0888a9c81c714bc5a940cb8a122d5205bc2ad00cf2d5c0338007022a2d3c07880cf0e6a1c0405b817f141502de5ab8067022a2d3c05b801b12de25cc2d68b4f01e2033c39d861b0e6a1c4c3808b531b262d046ec838316aa105428c40b7969e03c406787350e022da40718d9280cf2d5c089806705362d5c08980eb00ce033c39f867f16aa001c0b080b713f227a40458fab08b224e405589f4816f2d645ab8113169e019c067873512de0584352869102de032c09f8d8b10be023c25e82010a6e02da0b7c0670586033c39a86a50d22023c54e416180362d5a075c113091a03ac1d6413f800e2d3c5ab8781127225ec4bb80cb12c616b408140eb96ae044c09f80cf0e663d3439a80070a5625cc1618b59169e2a7435286910e02023c04d80eb099104fe0678735000e2d3c02289f2826b009c05141338c02074432741118b72027426241019d863b2c022898881eb12cc25882db027d028e6d88f970742098c33f86710c420b5c16c8e3f1efa03440d38160802f03d458884f11bca013c5878af9014605ec58b80cf0e76186c39a871302f203d45888b1502022c242d8800702222c4c6798dd9002d04464f581330586028c0bd8b17019e1cd43528691151e327c07e822d04023ffc60e4101961e001c0bc8b1515f2028c0bd8b17019e1cec30d87350d2e1a94348870101ea2c443e289eb1616044480289c50dba2c64547888502de05a41af8aed026a1ddc64f8101193230746bd83bd05f2210c1c5417b81ea13ec588413381ea2c4427d817b161e259458b896f026505ee07a84f1162103d607a817b162d03d607a819082f703d42828b0e81eb2c640bc8b15216a2c5c07a850d15d903ce2da853f094e196c3328c8f01e6137a07ac4a702f22c5429f81808147061c5888195161e05ec5768179162a2be405183bd01ea2c620cac1930a0a2c5a0c9c17b15da061c5888a390b7a174439a870115f2045c0c8c005161d061e0bd8aed09f62c5c0c38b0f014606444b287070265064627d8b17147216cc00d8b190ba21ccc7a6800f1f4e11640558b0a830f13ec0028b16830342cc57c417b8a1a2c5c58c817b09fa2c420bdc179162a28e42d985d119661cca0bcc50b15da142458b8501161e13dc58880a3099d05de23e8e3e819f30cc06785d10b622e6a067c5d10b5e30cc5e38c33019e1754619829f1f6d033e76785d51866044436e80ce806b00d455b40cb8196254201ac03513b9032e0038aa3169e2a947ab89d8807b00f40654103807a040a0bac03d1f0105c601e871a82d700f431c4167807a13aa0b0c03d1f91057e01e83f082b700f42bd4159807a3dc20a7c03d1a4d053601e8180814b00f4052414b807a34320a2c03d1fc5050601e8ce6827f00f4309413d807a183209cc03d03fd046e01e896081f300f4362401d876a007204dc9f300eb0c2c4fd407383ca357a038c0051d9101be0038ec2808716e45ae403d808600f4619881680871cd400386a50f6a1f0c3d0403d808600f422b87ee807b010c01e877c808700f403780430ee101be037807100e6) (ReplayFast.packedGroup 6 0x3c01d8025009e176429586170bfa28ac4ef803f1c85004e764801300b23d5c0374059807614047654013800e009400982c31566280c76480cf0e6a1a94348808f0049004e02689671d92055c067873f0cfe0b5c06887850e663d347d381a7007615bc42f823b0026153408d40139d92033c39f867f0e663d3439d86650e6a1a9414485ad007615bc0268025030a016403589670f0a25540ab82d710be3e9c0d3823b01a20e84032814b06e626ac00981db02e60ad2035cec9019e009401d806b0a0201a429585d9009e3d5c30b8ec280d7016476480cf0e7e19fc3998f4d0e76199439a86a50d220a242d6803b0ade0134012818516422b2c4d3815705ae217c7d381a7049209341d0800700ca282c10e8c5e80d31cd4348803b0ade013458f80071592284c033cc5f04ca00f202cc003004a00ec02c83090dde013a02cc059000e280a032c2b3056e1614137826d02e61964393863d027202942aa805f09c1016601282c300b23b2201dcda100762e8c764803b1d9e16b4026800f019e1ccc7a68c8680b3033c029c09d0e6900ee6d0804d16163b2402c803b12de3b3c288805303c601943c2895518661cfc33f87331e9a1cd435290911b16055c7d382d710be06ac11f80d107420dca032cec91d9e00ec61987350d4a1a4401282c3011e2aca01dcec91d9e30cc39a86a5000e009403282c30a5e00ec4e98c8913bd00ee76780650a5e001c76490b5142a12f42e3803b1ea50196026800713da3b24619873f0cfe3eac49e40599d9e01c40038a13009a2c7c2888ec91592007e00f8d8a80a73b24038806b0b0629bc06787350d22317c564404d804a01c40268ac9000e284c7648ecf057a027439a8c32805f30cc39a86a510be00bc7a2404d9d92012e14d8008804316e47cb8065185a17cc010829080830ef400c403f8d1e3d348338f96807b1cfc33f87350d4a0b6416b8609056500e6068811a805f14dc076402596e2115c48a401f8b5a217c6b987771dda1514024821d0da9007606881a7023500561a48018800700542858002802b037c00180e3002a13dc3a2401581be000c0128015003200741a685a9009e000c00f830f192a037c67081a501f215e46c381550762162c1f98469010635fc1cd815b1a45007e2f185e90afe00bc0c6401d803a307c00a801901be000c2d485a7061e30f419f8393187e1d1405f84070996007a00ec039002a006406f80030b52162c2d385e91a7e30f419f8c3f0af2007464d80b9003e0e4a00ecc35000600e400a811f0af2314411d805b01be0e9c2c583f3009e120c7d98469184e020c0688153034a310c1cd815f1a3205c406d801d184500e600a80190006178c2f4857f188e0d0c1a48c3f005e30f200acc4b0b5203cc6ae8019069600546d1402589ee326a00ac0cd01be012c1d880590006162c00a8ced0af20fcc2038dad194208ec0a881a5009e120c7d984690106366c1cd8d1902be00f466480db003b06140be401589ee1efa001c067002a000c1e4804e802b0054001833b009a0074687835b06b2360c0348d2f007e357484d8625134236441718355019a01642c5859104720324012814f051236b406d87931b5610341ce84f3028a206c0968ca0803b0054001804d0072014c1ad8041067601dc31289a11b1201b419d801d1aaa346c6a982e30225007619d80af01ae348c17190cb0ebe13441928d2907e634cc1cf807d003a34da03bc1a121363362036c33b1a0a340417190cb0ebe13441928d0907e634441cf807d003a3452029c359000500e60018359009e0134001801506b6010401c833b076e163c2c585eb0bd216441e680cb03720efc115852300ee043411a806d082611a40298295003601e4007406d846a17a42c78523003e014e2f4858f0a4617ac11584d30b4e05b46b18d151a9608747a183f7139900e62698718802b000c1ac8015187e312c2c7858b0b4e17a42c883a307520e9c6218521189e1034221801f07ea2e0200ac00306b20d6c026833b09fa1c640408c50800716a42d380190a1e134c0018c35189630ac69f8c3d067e30fc1d28c2f01421b9460d40038032012c1d280031a1e0d3468080d3016e0fcc029806c800716a42d3850f09a6012c1d280fb0072034c05b860507e6014c00a800318f500e600c85a90b4e143c269804b09ca03ec1a6858f0bd203e469180eb015e00e46c485210c4a03a207dc3a51aba34bc05086e518e1012e00c85a9009603ea06bcd55015e3492026c04d09fa035a034c33b09a6312c6ae8d9106b600fc0668d8300d20b8c31289a11b1234bc089c1d31e15035e06b80e38b5200640718c4b01f736441a080f3861e360a071c0190b52012c61f833f21c1012e00c85a9069a012a06bc5a9074a0d6400c80d71856343c1a68d0101a60bc45c383f300d9035e02685a906b200641d284d301c60f5418780d701e603e661a834d1aa503ce075834d185e028460d400398f2028400140eb9a46028463540e98b4e0d344b58d8708520f845e540e3809a134c6ae8d2f014231c406b8120809b013406fc04f0197178c24f4081987a30fc6158025185d01de2f580770b2241bc2d38d4500360202026c0cb008216a42d3850f06760d646a78d75009a31f461c8cfd0bd6178c16f8cdd0b52169c287833b019a01a43128c5306b205746b38d6b05c6347c064823902ce))) (q (q (ReplayFast.packedGroup 6 0x240c9801b001e03c402785d9009a00843998f4d089e004c01b8a6b00462f4201bc01b001e03c40588fa68063001c4ed402d8076033c3998f4d005a2dec5bf85ad0062321c5bc4031806e14dc0184037805a00ec5bd8b7f216a2ddc0078aa7019e1cd435290d504021ce40594031805a217c5bf402d801e006c161803b019e1ccc7a687350d4a1a4400380670b8e113c009804f0bb6351402580311582035455d84bd0182016401680ab006e11b40284031819e1cd434886a50036003c01882c3011d0166161822d015619cc02c4031801e006c06787350076113c00980070e663d3439d861b141a28440188fa70162282a033c00f00360b0c06787350d4a1a440338ab9011e04ba033c01b000e003c16180cf0e6a00ec0278d45089e004c3998f4d0e76186c3528691099e0e1c02590b5016a2f342978233045a02ac0438059841e11b42b6404b941a2af40228bd08077033c39a803b0026001c007801b05861a94348844f13f6023c553403b801e006c161853300b2013a015c4430025003e025800f12de00ec034400f92ca00ec03480070056013c00d800f019e1cd434886a50e663d344a98045811e3e9c2f39066801f011401d806901e214442c181e30ba241dc77687350e661cfc06886910d4a3d34049827d132e022c42f81a7074208ec00789430efe11ca007c135001e2572022c5ad0b66253a01dc04512a6011402780670076265a033c07100de033c0228007002e1c041e5801900d60c0c6c98066808b01c4027804500d9019e348856f00cd01be263806e80e3131c39a80cf00df007c633804e80db001c035c06b13fe01b404d84cf09ee2822035ca11002e01ac3598737019e277400789d080d701bc035893a80df131c00f806d879600ea035c56f019e1cd439987011e9a1e747d382d710be055c01d83a1049a09240d383cb0282006431e8117202a1552034c01b00d2033c39f867f000e283400b8fab127501a6263801f000e2834034806b216a13f4504406b93de008c4eb40699de216cc2e88735098e001c080403b998e022a007c00f00260494353874d20da30b2007c5b30eda0a24169800f0d4e1d346168f451f4e1a140b4820108b214dc222804f0b3e006c09485230bca17b404240238512003c288803b216a01ac034816900de3e9c22c84450b3e14440368537004642d40378fa708b201c402740238b66008a038c2010a46179424f406f8b661d2c3a687510d4a1a7433f851a80db09ac85a85b30be6402c1f4874b0d6e30c2035c03b0b661744399873f1e9a04d400389dc80d316cc5ec8c2c807716cc56080071f8617444cb8735058602745084033855a00cc0638005055604cc15e889f0152328a019c31508b20a6c019808b00122efa019c29b057a0aac0038011006600ec05482ad113e01a423f8fe901cd01a61568ec880cb03dc1ae801880631c4c38084a90062364a001c003014d016600180d8809b000c377403d80060fb201bc00301dd008661980370ba1007e00385cd003e0084093401f807a006400f80210292013407e806900d6019402c406b809e120c00d818518661ccc39f8f4d0cfe016416b8e15011636c411d893b0f3a0b641d0824d034e05c2034c021001e007c00c803d009a086c07e851100d216b461987350e661c0434886a50d3201ac7c58075099e0f1c4ee406b93a2294414085851b1d01a653580658b66174439a86911f162842026c0030036003c02680a7036a3b4c0b4808900ca16cc2e887350d4a30b4001801b009e003c2ec86ef158216cc2e887331e9a1cfc0458db100d2116429b809680d33b0c09a8da080cb006c16189d114d630cc39a86910d4a023c514404d809a01660a189d0809b003c28885b30ba21cd4399873f0e021a9434c867f009a0c2c2678d8f099a161401a82d7051e1bb47a2404d8b66174439a89fb008a25f201ec021002d009613187350e661cfc3488f4d0d3219fc0518db11f2e048c16b82d90aa2154c65781ad049a05c200fc021000e006c5878a070006007c007804f14c22efc4c68ab7004a1ac409b8fab041a2eea012c6910d4a02743658f450bce087485c849e803f003c2ec85110006013c5df8ab70dde007c5dd402180320a8c01282ab00122efc00488970012194c01080091d950086004803d0e6a1a4402681850e661a647a686a50862013c2418a6104c6008455b404d9b3e023201ecf9b0c6d00ee0019030804b013c151800904962872009c013055a2c2c0038ec3007600942808b9e804b009401d801309de2e7a012c03d004a3b3c5d28ba10216297201dc03b00b200947678ba501fe2e8201fc2630d250096027804d004a268c0098ecf00b2269401d89a9007e14fc25390b312fd016627d8012804b013401e80250a1a004a012c019004a004c284801900263b3c27d8ba5021e3b7a012c003002617ec01280a71d9e2f7c5378b830b7201642998be10a760ef41bb40598026009416182d3030636da026c505002500fe2868018807b0a84009403b8a12004e767803b009a3b24009800f0a2200f42808069186500f6001803b1d920134009800f0a5617642d68025009e1bbc30b803d12ce1e144aa893d020613dc4d2403d807e009401d8ec9009a004c00785d90a56013c30b805913a609ac4f685110ade13dc50a8e47007a3a2a02cc96f1d9100fe764804d0026) (ReplayFast.packedGroup 6 0x3c004801517a2000402b40158012003c00e4009802a003c00d84d3002e0004004801300420c3c03a8f0f1c0a3b7479d896b0ac618942888679194a3bfc1c083a907660192004c0170002003c00d80130046002c006804f00ae002200bc00f000a004c0058bbf0046129c00f8016802b0054005401d8042227200ac00f0036001400980230042134c006801517760b94533889d094e01cc4c9800317a20c3c193856303e201c470340158026008c00a8bbf094e007400fc07314d500760098bbf001e001400bc4d30d52265c0018b7f179a07c40184015801a006c00980230042005444b8a61005a009a005ca1100222824009800f140e28340058bf4802b2fd400a83f68017006c04d400994a2298402080248003008c000853f001e299a000c001000e14fc0078a0c8003154429f85530b6a098c00084a7001200ac006801f00ba0074783811f007200bc22c86b10a820f741fd8411006500267f780018a7e002c009800104c614fc0048f7d002e00da004c2630aa2154c2da84d700121a9c3528f830d3a1ac478382d9195e00a2004c5b50aa61544000805d09ae00d4010803b10fa3d14004821d1f0900ee2da85530aa2000402e84d7006a14fc0168f97006e002622c8263185a11f40b486b10a8241541ee8008806f003c56c403584c609fc01f86d91ff21cb434781a7049a13642c480e507f605340e3816b087630b455b402984c61a9c33a86a51f0619443a886b11f1603847cb82d900860b5a00bc69b0d3a1a4435286b302ed000629f80010017004c00780288003098c29f85530b6a005c02d80010016025414986d90d3a07b435986670b3a0b5a00bc53f006e00d400b82630aa2154c2da801d1efa3c1c26b811f0072116401786b10a820f74208402f85b200bc16b403784c6154429f85530b6a003c01b40399e3200bc7c240378026008441888ad003a16fa01ac00f00262f5a019c53f001e2e5a017c1a500710076310869d0ea21acc2fa82d9003a0b5a00fc4a704c616d400f828f020e069c34f869d0cca1acc27082d700be00e2016c2630e961d343a886910d3a19fc0b18280800b013c2fd80048057175c00240178b820012006c00d002d00a60068b28804b003400285fb002e299c0128947065a3d1a012c6a10006299429d803114a100861578004803306240118261000a006428482e4803300340028021000e1414284850d09f6009400b85650032009c29f810b0db61d2c3a6820700ba1a443568f8b04ce07bc08484a701e900965068a09140e006401384a70719008e15080048043115c027845116de00142fd806f093d006e286800480271414002401189f60012007c509000b0014006c00f009d00160228021000e0044012801b0066001401680030c0614bc03d802f058600dc0068029089e02ec029802f00461d2c009402385860272009c4bd0a5e176401180c300de01b4044802b002600f2011c04b00c216dc6b0400580460014006853b006200da011c011001a00bc00d802504ca0b0c29a90830131004601d800d049e008c00d8fab0a7a1ad40f2861b00220012006c033001900a60118185006601a400d800d0042005c014804f090600d41618047009a094c0248201045a044401640498566366435386a500921a743588f0701ba0b62026d0030dee015472f802d040202f40294035804a093c7b08034808f16e4161821b193e1a3c7a6869909b2044401383c6806b001402a8066806700d40128033008900d6003802f0a02001401a81e5008e006a01ac50b0a020142019c037009e113c035804c806312a401885731a061c8c1c1902680630e1c2304023800e00ba00fc2630b7201fa008c4f100c6014a007c315055a001c22c829b008a01640088623006605a400f800f0062159c01a401f80ee1b0c3478023125e007a03bc069050101d604f889680b30ab4022829b055603f415e819917aa0ab4073805880e305748044019863e0062009c36f002501be234801280db0f9c009406b8bb6004a019c033012101a61328263003d019e2788052800b00145de4059800a227a029c0051789014600280ac809700145cc4045800a37c201dc005162d00de0028b7c806b00144f24031800a2752017c005141d00b60028bca805300145344025800a2652011c00515d500860028bd2803f0014518401b800a2afa007c005144900360028bce801311140094005800a0034007800900460b0c55b8053019e0082006c005001e00244c68bbf0ffe16b40068b0f003e298400d8185009e120c01285d0803f013c004862f019e1ccc7a687350d4a1a44004800f177e001c0228034801b0a6c0048ab7177e16b40078a61001a3e947cd87350d4a30b40c78919057a0272006c01f0012013c1558557004600a418a81050019008e004862e801f00140038009140d0036238800c8013008c016801b001e03c402785d9009a1444004821b005e404c52a8b8b0fd22c0c2e887350e661cfc42f808b0d4a1a6433f83a1155a30b484482d91e8a0b5c0d180c4805f008c0168009006228dc583800f01e214bc54690b5005e2c02018c023005a006c00780f10a5e0b0c0188a590b66174439a86a519122aba018cc330e7e1ccc34c8f4d0e6a1a94016801b001e03c40458459006202ac7784031805a008c85a85ad001e03c4288821b026a0f1c0184023805a)) (q (ReplayFast.packedGroup 1 0xe0048001178e0034005802314c6015c007800d0002298c5db800b178607c47b0898f000a000a004c0190022246c000c023001e0024533800d0016) (ReplayFast.packedGroup 0 0x380130022000400180211131))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27894 : (runProg 6 (evenMask 217) (s27894,get4 s27894 0) p27894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h80 h84 h92 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s27894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4566 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R (R Z5373 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u126 Z3306 126),(R Z6856 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z267,(R Z4823 u93 93),Z267,Z267⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5500,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2453 u127 127),Z6160,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3524,(R Z7154 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z443,(R Z4991 u102 102),Z443,Z443⟩,⟨(R u65 Z1704 65),(R Z5603 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6370 u82 82),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3776,(R Z7674 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R Z650 u93 93),(R Z5261 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1928,(R Z5723 u102 102),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6610,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5414 u127 127),Z1082,Z1082⟩,⟨Z2252,(R Z5964 u68 68),Z2252,Z2252⟩,⟨Z3339,(R Z6888 u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5529 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6218 u108 108),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3579,Z7275,Z3579,Z3579⟩⟩,⟨⟨Z497,(R (R Z5019 u42 42) u106 106),Z497,Z497⟩,⟨Z1782,Z5628,Z1782,Z1782⟩,⟨Z2766,(R (R Z6416 u31 31) u83 83),Z2766,Z2766⟩,⟨Z3826,(R Z7775 u31 31),Z3826,Z3826⟩⟩,⟨⟨Z705,(R Z5284 u127 127),Z705,Z705⟩,⟨(R u7 Z1997 7),(R (R Z5763 u42 42) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6672,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4706 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5438,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z6004 u68 68),Z2336,Z2336⟩,⟨Z3412,Z6926,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z333 71),Z4932,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1545 126),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),Z6266,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R Z7430 u80 80) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z541,(R Z5207 u127 127),Z541,Z541⟩,⟨Z1822,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1822,Z1822⟩,⟨Z2831,Z6468,Z2831,Z2831⟩,⟨Z3866,(R Z7843 u108 108),Z3866,Z3866⟩⟩,⟨⟨Z764,(R Z5306 u127 127),Z764,Z764⟩,⟨Z2047,(R (R Z5779 u42 42) u106 106),Z2047,Z2047⟩,⟨(R u121 Z3047 121),(R (R Z6739 u31 31) u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4781,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R (R Z5467 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2413,(R Z6048 u82 82),Z2413,Z2413⟩,⟨Z3472,(R Z7038 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z396 1),Z4963,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1659,(R (R Z5580 u93 93) u127 127),Z1659,Z1659⟩,⟨(R Z2637 u52 52),(R Z6318 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R (R Z7548 u82 82) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5234 u93 93) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1874,Z5691,Z1874,Z1874⟩,⟨Z2864,(R Z6524 u88 88),Z2864,Z2864⟩,Z3974⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z5335 u93 93),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u57 Z2097 57),Z5825,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3199 126),(R (R (R Z6802 u68 68) u82 82) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4514 u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4577 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R (R Z5377 u42 42) u106 106),Z1044,Z1044⟩,⟨Z2234,Z5863,Z2234,Z2234⟩,⟨Z3319,(R Z6864 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z290,Z4835,Z290,Z290⟩,⟨Z1341,(R Z5507 u127 127),Z1341,Z1341⟩,⟨(R u46 Z2458 46),(R Z6180 u82 82),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3548,(R Z7184 u108 108),Z3548,Z3548⟩⟩,⟨⟨Z457,Z5000,Z457,Z457⟩,⟨Z1718,(R (R Z5608 u42 42) u106 106),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6378 u82 82),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3784,(R (R Z7704 u31 31) u88 88),Z3784,Z3784⟩⟩,⟨⟨Z654,(R (R Z5269 u42 42) u106 106),Z654,Z654⟩,⟨Z1937,(R (R Z5737 u102 102) u127 127),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6628,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4225⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5421 u42 42) u93 93) u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2262,(R (R Z5972 u68 68) u80 80),Z2262,Z2262⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z320 71),Z4887,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5535 u93 93) u102 102),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u57 Z2512 57),(R Z6234 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R (R Z7303 u80 80) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z505,Z5034,Z505,Z505⟩,⟨Z1790,Z5640,Z1790,Z1790⟩,⟨Z2771,(R Z6426 u83 83),Z2771,Z2771⟩,⟨Z3830,(R Z7781 u31 31),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z716 7),Z5289,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5767 u42 42) u106 106) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6688,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,(R Z5442 u127 127),Z1184,Z1184⟩,⟨(R Z2346 u110 110),(R Z6012 u68 68),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3425,(R (R Z6942 u80 80) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z337 7),Z4940,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5560 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6278 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R (R Z7464 u80 80) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z546,Z5216,Z546,Z546⟩,⟨Z1829,(R (R Z5663 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2837,Z6484,Z2837,Z2837⟩,Z3881⟩,⟨⟨Z779,Z5310,Z779,Z779⟩,⟨Z2061,(R (R Z5783 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u121 Z3060 121),(R (R Z6749 u68 68) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4457⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4789 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1245 57),(R (R Z5471 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2428,(R Z6068 u31 31),Z2428,Z2428⟩,⟨Z3493,(R (R Z7073 u31 31) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4968 u93 93) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1672 1),(R (R Z5585 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6330 u80 80),Z2651,Z2651⟩,⟨Z3725,(R (R (R Z7601 u31 31) u83 83) u108 108),Z3725,Z3725⟩⟩,⟨⟨Z599,Z5242,Z599,Z599⟩,⟨Z1894,(R Z5704 u127 127),Z1894,Z1894⟩,⟨(R Z2875 u127 127),(R Z6572 u31 31),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4014⟩,⟨⟨(R Z885 u20 20),Z5340,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),(R Z6823 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4541 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4582 u42 42) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1056,(R (R (R Z5381 u42 42) u106 106) u127 127),Z1056,Z1056⟩,⟨(R Z2238 u108 108),(R Z5867 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,(R (R Z6874 u68 68) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4859 u42 42) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5514 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2467 46),(R Z6198 u31 31),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3564,(R (R Z7223 u83 83) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z478,(R (R Z5011 u102 102) u127 127),Z478,Z478⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5612 u42 42) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2719,(R Z6390 u82 82),Z2719,Z2719⟩,⟨Z3801,(R Z7713 u88 88),Z3801,Z3801⟩⟩,⟨⟨Z663,(R (R Z5273 u42 42) u106 106),Z663,Z663⟩,⟨(R u7 Z1984 7),(R (R Z5755 u42 42) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z6638 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4681,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u82 82),(R Z5429 u93 93),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2295,(R (R Z5980 u68 68) u83 83),Z2295,Z2295⟩,⟨Z3373,(R Z6897 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z325 71),Z4894,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1443 92),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u57 Z2521 57),(R Z6242 u83 83),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,Z7342,Z3615,Z3615⟩⟩,⟨⟨Z515,(R Z5046 u127 127),Z515,Z515⟩,⟨Z1808,Z5644,Z1808,Z1808⟩,⟨(R u126 Z2809 126),(R (R Z6436 u83 83) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3854,(R (R Z7793 u31 31) u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z745 71),Z5296,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2021 71),(R (R Z5771 u42 42) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6708,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4741 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1198,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1198,Z1198⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6026 u68 68),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3437,(R (R Z6988 u88 88) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z342 7),Z4950,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5567 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2611 u82 82),Z6292,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3656,(R (R Z7485 u80 80) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z551,(R Z5223 u93 93),Z551,Z551⟩,⟨(R Z1839 u52 52),(R (R Z5667 u42 42) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2842,(R (R Z6500 u31 31) u88 88),Z2842,Z2842⟩,Z3886⟩,⟨⟨Z811,(R (R Z5317 u42 42) u106 106),Z811,Z811⟩,⟨(R Z2077 u102 102),(R (R (R Z5787 u42 42) u106 106) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6759 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4478⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4805,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1270 121),Z5486,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2434,(R Z6086 u108 108),Z2434,Z2434⟩,⟨Z3501,Z7112,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z422 65),(R Z4974 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),Z5590,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6338 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3750,(R Z7613 u83 83),Z3750,Z3750⟩⟩,⟨⟨Z615,(R Z5247 u102 102),Z615,Z615⟩,⟨(R Z1918 u102 102),(R (R (R Z5709 u42 42) u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2888,(R Z6580 u31 31),Z2888,Z2888⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z890 u20 20),(R Z5352 u102 102),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z2131 u106 106),(R Z5836 u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6832 u68 68) u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4553 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u93 93),Z5395,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2247,(R Z5872 u127 127),Z2247,Z2247⟩,⟨Z3327,Z6884,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4863 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5520 u93 93) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2488,Z6206,Z2488,Z2488⟩,⟨Z3572,Z7265,Z3572,Z3572⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5015 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5616 u42 42) u106 106) u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6404 u83 83),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3821,(R (R Z7727 u88 88) u108 108),Z3821,Z3821⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5277,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u7 Z1992 7),(R (R Z5759 u42 42) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6656,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨Z35,Z4695,Z35,Z35⟩,⟨(R u7 Z1135 7),(R (R Z5433 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2304 46),(R (R Z5994 u31 31) u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3385,(R Z6913 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z329 71),(R Z4902 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5546 u42 42) u93 93) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6252 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7384 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z529,Z5196,Z529,Z529⟩,⟨Z1817,(R Z5649 u127 127),Z1817,Z1817⟩,⟨Z2826,(R Z6448 u83 83),Z2826,Z2826⟩,⟨Z3861,Z7811,Z3861,Z3861⟩⟩,⟨⟨(R u71 Z751 71),(R Z5302 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2036,(R (R Z5775 u42 42) u106 106),Z2036,Z2036⟩,⟨(R u57 Z3031 57),(R Z6724 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4395 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4771,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1205 u20 20),(R (R Z5463 u102 102) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,Z6038,Z2401,Z2401⟩,⟨Z3447,(R (R Z7005 u31 31) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z4954,(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5574 u93 93),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2631,(R (R Z6306 u80 80) u88 88),Z2631,Z2631⟩,⟨Z3670,(R (R (R Z7535 u31 31) u82 82) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z559,(R Z5230 u93 93),Z559,Z559⟩,⟨(R u116 Z1850 116),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2852,(R Z6512 u88 88),Z2852,Z2852⟩,Z3947⟩,⟨⟨(R u1 Z827 1),(R Z5328 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2081,Z5807,Z2081,Z2081⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6788 u68 68) u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4498⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4812 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1282 u93 93),(R Z5493 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2449,(R Z6118 u83 83),Z2449,Z2449⟩,⟨Z3517,(R (R Z7141 u31 31) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4981 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2700 116),(R Z6356 u82 82),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3757,(R (R Z7627 u83 83) u108 108),Z3757,Z3757⟩⟩,⟨⟨Z632,Z5256,Z632,Z632⟩,⟨(R Z1922 u102 102),(R (R (R Z5713 u42 42) u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2910 116),(R Z6592 u31 31),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4092⟩,⟨⟨(R Z940 u20 20),(R Z5362 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2198,Z5845,Z2198,Z2198⟩,⟨(R u126 Z3301 126),(R (R Z6849 u31 31) u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4561 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4567 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R (R Z5374 u42 42) u106 106),Z1032,Z1032⟩,⟨Z2213,Z5860,Z2213,Z2213⟩,⟨(R Z3315 u127 127),(R Z6858 u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z268,(R (R Z4825 u93 93) u127 127),Z268,Z268⟩,⟨(R u92 Z1317 92),Z5501,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2454,Z6168,Z2454,Z2454⟩,⟨Z3545,Z7158,Z3545,Z3545⟩⟩,⟨⟨Z446,(R (R Z4992 u42 42) u106 106),Z446,Z446⟩,⟨Z1706,(R Z5605 u102 102),Z1706,Z1706⟩,⟨(R u116 Z2706 116),(R Z6372 u82 82),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3778,(R (R Z7697 u31 31) u88 88),Z3778,Z3778⟩⟩,⟨⟨(R Z651 u93 93),(R Z5262 u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u46 Z1929 46),(R Z5726 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z2941 57),(R Z6614 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4215 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5416 u127 127),Z1088,Z1088⟩,⟨Z2259,(R Z5966 u68 68),Z2259,Z2259⟩,⟨Z3341,Z6889,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z317 7),Z4879,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5530 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6220 u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3589,(R Z7283 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z499,(R (R (R Z5020 u42 42) u106 106) u127 127),Z499,Z499⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨Z2767,(R Z6418 u83 83),Z2767,Z2767⟩,⟨Z3827,(R Z7777 u31 31),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z707 7),Z5286,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2007 71),(R (R Z5764 u42 42) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z6674 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4709,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),Z5439,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2342 u110 110),(R Z6006 u68 68),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3413,(R Z6928 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z334,Z4935,Z334,Z334⟩,⟨(R u126 Z1546 126),(R Z5551 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),Z6268,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,(R (R Z7437 u80 80) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z543,(R Z5208 u93 93),Z543,Z543⟩,⟨Z1823,(R Z5655 u102 102),Z1823,Z1823⟩,⟨Z2833,Z6472,Z2833,Z2833⟩,⟨Z3868,(R Z7845 u108 108),Z3868,Z3868⟩⟩,⟨⟨Z770,Z5307,Z770,Z770⟩,⟨Z2052,(R (R Z5780 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u121 Z3048 121),(R Z6740 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5468 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2420,(R Z6052 u83 83),Z2420,Z2420⟩,⟨Z3488,(R Z7049 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z398 1),Z4964,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),(R Z5581 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),(R Z6322 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3703,(R (R Z7557 u82 82) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R Z571 u28 28),Z5235,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1879,(R Z5692 u127 127),Z1879,Z1879⟩,⟨(R Z2872 u127 127),(R Z6530 u88 88),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4002⟩,⟨⟨Z873,(R Z5337 u93 93),Z873,Z873⟩,⟨(R u57 Z2099 57),Z5828,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),(R (R Z6810 u68 68) u83 83),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R (R Z4516 u42 42) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4578 u42 42) u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1046,(R (R Z5378 u42 42) u106 106),Z1046,Z1046⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨Z3320,(R (R Z6865 u68 68) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z294,(R Z4837 u127 127),Z294,Z294⟩,⟨Z1355,(R Z5508 u127 127),Z1355,Z1355⟩,⟨Z2459,(R Z6184 u83 83),Z2459,Z2459⟩,⟨Z3550,(R Z7195 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5002 u42 42) u102 102) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1724,(R (R Z5609 u42 42) u106 106),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6380 u82 82),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3786,(R Z7705 u88 88),Z3786,Z3786⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z5270 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1947 u54 54),(R (R Z5751 u102 102) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2949 121),Z6632,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4666,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5423 u93 93),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2263 u42 42),(R (R Z5974 u68 68) u82 82),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z321 71),(R Z4888 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5537 u93 93) u102 102),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u57 Z2515 57),(R Z6236 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R (R Z7316 u82 82) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z509,Z5036,Z509,Z509⟩,⟨Z1791,Z5641,Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R Z6428 u83 83),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3833,(R (R Z7783 u31 31) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z720 7),Z5290,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2016 71),(R (R Z5768 u42 42) u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4349⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4726 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,(R (R Z5444 u42 42) u106 106),Z1191,Z1191⟩,⟨Z2347,(R (R Z6014 u68 68) u108 108),Z2347,Z2347⟩,⟨Z3427,(R (R Z6955 u82 82) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z339 7),(R Z4941 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5562 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6280 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R (R Z7470 u80 80) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z547,Z5217,Z547,Z547⟩,⟨Z1831,(R (R Z5664 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2838,Z6490,Z2838,Z2838⟩,Z3882⟩,⟨⟨Z780,(R Z5311 u127 127),Z780,Z780⟩,⟨Z2073,(R (R Z5784 u42 42) u106 106),Z2073,Z2073⟩,⟨(R Z3069 u127 127),(R (R Z6753 u68 68) u88 88),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4459⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4799 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u57 Z1248 57),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,Z6070,Z2429,Z2429⟩,⟨Z3495,(R Z7075 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1674 1),(R (R Z5586 u93 93) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,(R Z6332 u80 80),Z2656,Z2656⟩,⟨Z3726,(R (R Z7604 u31 31) u83 83),Z3726,Z3726⟩⟩,⟨⟨Z602,Z5244,Z602,Z602⟩,⟨Z1897,(R Z5706 u127 127),Z1897,Z1897⟩,⟨(R Z2876 u127 127),(R Z6574 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4030⟩,⟨⟨(R Z886 u20 20),(R (R Z5342 u42 42) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u121 Z2125 121),Z5833,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),(R (R Z6825 u68 68) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4542 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4583 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),Z5391,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2239 u108 108),(R Z5868 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3324,(R Z6875 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4860 u42 42) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1365 u28 28),(R Z5516 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2469 46),(R Z6200 u31 31),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3566,(R (R Z7244 u88 88) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z483,(R (R Z5012 u42 42) u106 106),Z483,Z483⟩,⟨(R Z1761 u102 102),(R (R Z5613 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2735,(R Z6392 u82 82),Z2735,Z2735⟩,⟨Z3803,(R (R Z7714 u88 88) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5274 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u7 Z1986 7),(R (R Z5756 u42 42) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z6644,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5430 u93 93) u127 127),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u46 Z2299 46),(R Z5984 u68 68),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3375,Z6898,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z326 71),(R Z4897 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z5543 u42 42) u93 93) u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2522 57),(R Z6244 u83 83),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3616,(R (R Z7349 u88 88) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z517,(R Z5050 u127 127),Z517,Z517⟩,⟨Z1813,Z5645,Z1813,Z1813⟩,⟨(R u126 Z2813 126),(R Z6438 u83 83),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3858,Z7798,Z3858,Z3858⟩⟩,⟨⟨(R u71 Z746 71),(R Z5297 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2022 71),(R (R Z5772 u42 42) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z6713 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4750 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,(R Z5458 u102 102),Z1202,Z1202⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6028 u68 68),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3443,(R Z7001 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z343 7),(R Z4951 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1606,(R Z5570 u93 93),Z1606,Z1606⟩,⟨Z2613,(R (R Z6296 u80 80) u82 82),Z2613,Z2613⟩,⟨Z3661,(R (R Z7508 u82 82) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z553,(R (R (R Z5225 u42 42) u93 93) u106 106),Z553,Z553⟩,⟨(R Z1844 u52 52),(R (R Z5668 u42 42) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2843,(R Z6502 u88 88),Z2843,Z2843⟩,Z3895⟩,⟨⟨(R u1 Z814 1),Z5319,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2078 u102 102),(R (R (R Z5788 u42 42) u106 106) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6760 u68 68) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4486⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5487 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2438,Z6092,Z2438,Z2438⟩,⟨Z3503,(R Z7114 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z424 65),(R Z4976 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z5591,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2697 116),(R Z6340 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3752,(R (R Z7614 u83 83) u108 108),Z3752,Z3752⟩⟩,⟨⟨Z621,(R (R Z5248 u42 42) u106 106),Z621,Z621⟩,⟨(R Z1919 u102 102),(R (R (R Z5710 u42 42) u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6584 u31 31),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4081 u42 42) u106 106)⟩,⟨⟨Z932,(R (R Z5353 u42 42) u106 106),Z932,Z932⟩,⟨Z2189,(R Z5837 u127 127),Z2189,Z2189⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z6834 u68 68) u88 88),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,(R (R Z4554 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5396 u127 127),Z1076,Z1076⟩,⟨Z2248,(R Z5954 u68 68),Z2248,Z2248⟩,⟨Z3333,Z6885,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4864 u42 42) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5521 u93 93) u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6208,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3574,(R Z7268 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z5016 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1765,(R Z5624 u127 127),Z1765,Z1765⟩,⟨Z2757,(R (R Z6406 u83 83) u88 88),Z2757,Z2757⟩,⟨Z3823,(R Z7769 u31 31),Z3823,Z3823⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5278,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u7 Z1993 7),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z6658 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4697,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5434,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2308,(R (R Z5996 u31 31) u68 68),Z2308,Z2308⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),(R Z4903 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z6258 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7394 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z535,(R (R Z5198 u42 42) u106 106),Z535,Z535⟩,⟨Z1818,Z5650,Z1818,Z1818⟩,⟨Z2827,(R Z6452 u88 88),Z2827,Z2827⟩,⟨Z3862,(R Z7814 u108 108),Z3862,Z3862⟩⟩,⟨⟨(R Z754 u80 80),Z5303,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z2041,(R (R Z5776 u42 42) u106 106),Z2041,Z2041⟩,⟨(R u57 Z3032 57),(R (R Z6727 u68 68) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4774 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1206,(R (R Z5464 u42 42) u106 106),Z1206,Z1206⟩,⟨Z2402,Z6040,Z2402,Z2402⟩,⟨Z3469,Z7009,Z3469,Z3469⟩⟩,⟨⟨Z387,(R Z4955 u102 102),Z387,Z387⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5577 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R (R Z6308 u80 80) u88 88),Z2632,Z2632⟩,⟨Z3672,(R (R Z7538 u31 31) u82 82),Z3672,Z3672⟩⟩,⟨⟨Z561,(R Z5231 u93 93),Z561,Z561⟩,⟨(R u116 Z1856 116),Z5673,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2854,(R Z6516 u88 88),Z2854,Z2854⟩,Z3963⟩,⟨⟨(R u1 Z828 1),(R (R Z5329 u93 93) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2082 u102 102),(R Z5810 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6789 u68 68) u80 80) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4502⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4815 u93 93) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,Z5497,Z1288,Z1288⟩,⟨(R Z2450 u127 127),(R Z6126 u88 88),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3519,(R Z7142 u31 31),Z3519,Z3519⟩⟩,⟨⟨Z436,Z4982,Z436,Z436⟩,⟨(R u65 Z1700 65),(R Z5599 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6360 u82 82) u88 88),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3762,(R (R Z7639 u88 88) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R Z646 u93 93),(R Z5257 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1923,(R (R (R Z5714 u42 42) u102 102) u106 106),Z1923,Z1923⟩,⟨(R u116 Z2916 116),(R Z6600 u31 31),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4116⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5363 u42 42) u102 102) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2202,(R Z5846 u127 127),Z2202,Z2202⟩,⟨(R u126 Z3302 126),(R (R Z6851 u31 31) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4562 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4569 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R (R Z5375 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2226,(R Z5861 u127 127),Z2226,Z2226⟩,⟨Z3317,(R (R Z6859 u68 68) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z270,(R (R Z4828 u42 42) u106 106),Z270,Z270⟩,⟨(R u92 Z1326 92),(R Z5502 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u46 Z2455 46),Z6172,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3546,(R Z7159 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z452,Z4994,Z452,Z452⟩,⟨Z1712,(R Z5606 u102 102),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6374 u82 82),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3780,(R (R Z7698 u31 31) u88 88),Z3780,Z3780⟩⟩,⟨⟨Z652,(R (R Z5267 u102 102) u127 127),Z652,Z652⟩,⟨Z1931,(R Z5732 u102 102),Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6618,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R Z5417 u127 127),Z1110,Z1110⟩,⟨Z2260,(R Z5968 u68 68),Z2260,Z2260⟩,⟨Z3351,(R Z6890 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z318 71),(R Z4882 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1432 92),(R (R Z5531 u93 93) u127 127),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2507,Z6224,Z2507,Z2507⟩,⟨Z3591,(R (R Z7298 u31 31) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z500,Z5023,Z500,Z500⟩,⟨Z1788,(R Z5637 u127 127),Z1788,Z1788⟩,⟨Z2769,(R Z6422 u83 83),Z2769,Z2769⟩,⟨Z3828,(R (R Z7778 u31 31) u108 108),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z710 7),Z5287,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2010 71),(R (R Z5765 u42 42) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2964 121),Z6678,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4711,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),Z5440,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2344 u110 110),(R Z6008 u68 68),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3417,(R (R Z6937 u31 31) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z335 7),(R Z4936 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1547 u93 93),(R (R Z5558 u93 93) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2551 121),Z6270,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R (R (R Z7457 u31 31) u80 80) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z544,Z5210,Z544,Z544⟩,⟨Z1825,(R Z5656 u102 102),Z1825,Z1825⟩,⟨Z2834,Z6476,Z2834,Z2834⟩,Z3875⟩,⟨⟨Z775,Z5308,Z775,Z775⟩,⟨Z2053,(R (R Z5781 u42 42) u106 106),Z2053,Z2053⟩,⟨(R u121 Z3058 121),(R Z6741 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4429 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4783 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1242 57),(R (R Z5469 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,Z6056,Z2423,Z2423⟩,⟨Z3489,(R Z7059 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z402 1),(R Z4965 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1666 1),(R (R Z5583 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z6324 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3706,(R (R (R Z7579 u31 31) u83 83) u88 88),Z3706,Z3706⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z5237 u42 42) u106 106),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1885,(R Z5697 u127 127),Z1885,Z1885⟩,⟨(R Z2873 u127 127),(R Z6532 u88 88),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4010 u42 42) u106 106)⟩,⟨⟨Z882,(R Z5338 u93 93),Z882,Z882⟩,⟨(R Z2105 u42 42),Z5829,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3201 126),(R (R Z6811 u68 68) u83 83),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4525 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4579 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R (R Z5379 u42 42) u106 106),Z1049,Z1049⟩,⟨(R Z2236 u108 108),(R Z5865 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3321,(R Z6866 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4839 u42 42) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1361,(R (R Z5510 u93 93) u102 102),Z1361,Z1361⟩,⟨Z2461,Z6188,Z2461,Z2461⟩,⟨Z3551,(R (R Z7198 u80 80) u108 108),Z3551,Z3551⟩⟩,⟨⟨Z472,(R Z5006 u102 102),Z472,Z472⟩,⟨(R Z1734 u42 42),(R (R Z5610 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6384 u82 82),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3787,(R Z7707 u88 88),Z3787,Z3787⟩⟩,⟨⟨Z657,(R (R Z5271 u42 42) u106 106),Z657,Z657⟩,⟨Z1977,(R (R Z5752 u102 102) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6634,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4667,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5424 u93 93),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2264 u42 42),(R (R Z5976 u68 68) u82 82),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z322 71),Z4891,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5539 u93 93) u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u57 Z2516 57),(R Z6238 u82 82),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩,⟨⟨Z512,Z5040,Z512,Z512⟩,⟨Z1799,(R Z5642 u127 127),Z1799,Z1799⟩,⟨(R u126 Z2803 126),(R Z6432 u83 83),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3835,(R (R Z7787 u31 31) u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z723 7),(R Z5291 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2018 71),(R (R Z5769 u42 42) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6698 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4357⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4730 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,Z5446,Z1196,Z1196⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6016 u68 68) u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,Z6976,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4942 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6284,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3653,(R (R Z7475 u80 80) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z548,Z5218,Z548,Z548⟩,⟨Z1833,(R (R Z5665 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2839,Z6492,Z2839,Z2839⟩,Z3883⟩,⟨⟨Z782,(R Z5312 u127 127),Z782,Z782⟩,⟨Z2074,(R (R (R Z5785 u42 42) u106 106) u127 127),Z2074,Z2074⟩,⟨Z3071,(R Z6756 u68 68),Z3071,Z3071⟩,(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4802 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 Z1253 57),(R Z5480 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2431,Z6074,Z2431,Z2431⟩,⟨Z3498,(R (R Z7078 u80 80) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R Z4972 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1677 1),(R (R Z5588 u42 42) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2665 u83 83),(R (R Z6334 u80 80) u108 108),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3729,(R Z7605 u83 83),Z3729,Z3729⟩⟩,⟨⟨Z605,Z5245,Z605,Z605⟩,⟨Z1911,(R Z5707 u127 127),Z1911,Z1911⟩,⟨(R Z2877 u127 127),(R Z6576 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4042⟩,⟨⟨(R Z887 u20 20),Z5344,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5834 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R (R (R Z6830 u31 31) u68 68) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1073 u93 93),Z5392,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2240 u108 108),Z5869,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,(R (R Z6878 u68 68) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4861 u42 42) u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u92 Z1373 92),(R Z5518 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2472,Z6202,Z2472,Z2472⟩,⟨Z3568,(R Z7258 u31 31),Z3568,Z3568⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z5013 u42 42) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1762 u106 106),(R (R Z5614 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6398 u82 82),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R Z7715 u88 88),Z3805,Z3805⟩⟩,⟨⟨Z683,(R (R Z5275 u42 42) u106 106),Z683,Z683⟩,⟨(R u7 Z1987 7),(R (R Z5757 u42 42) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6652,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4693,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R u46 Z2300 46),(R (R Z5986 u68 68) u88 88),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3382,Z6900,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),Z4899,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z5544 u42 42) u93 93) u106 106),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2535 121),Z6248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R (R Z7366 u31 31) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z518,Z5054,Z518,Z518⟩,⟨Z1814,(R Z5646 u127 127),Z1814,Z1814⟩,⟨(R u126 Z2816 126),(R Z6440 u83 83),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z7799 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u71 Z748 71),Z5299,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2023 71),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R (R Z6716 u68 68) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4383 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4769,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1203 u20 20),(R Z5461 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6030,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,(R Z7002 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z344 7),(R Z4952 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z5571 u93 93) u127 127),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2625,(R (R Z6300 u80 80) u83 83),Z2625,Z2625⟩,⟨Z3663,(R (R (R Z7518 u82 82) u88 88) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z555,(R Z5227 u93 93),Z555,Z555⟩,⟨Z1845,(R (R Z5669 u42 42) u106 106),Z1845,Z1845⟩,⟨Z2848,(R Z6506 u88 88),Z2848,Z2848⟩,Z3927⟩,⟨⟨(R u1 Z817 1),Z5325,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2079 u102 102),Z5794,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6785 u68 68) u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4807,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5488,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2440,Z6100,Z2440,Z2440⟩,⟨Z3505,(R (R Z7124 u88 88) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4978 u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1694 65),Z5595,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2698 116),(R Z6348 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3754,(R Z7615 u83 83),Z3754,Z3754⟩⟩,⟨⟨Z625,Z5250,Z625,Z625⟩,⟨(R Z1920 u102 102),(R (R (R Z5711 u42 42) u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6586 u31 31) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4083 u42 42) u106 106)⟩,⟨⟨Z935,Z5355,Z935,Z935⟩,⟨Z2194,Z5841,Z2194,Z2194⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z6835 u68 68) u88 88) u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,(R (R Z4555 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5407 u127 127),Z1077,Z1077⟩,⟨Z2250,(R Z5956 u68 68),Z2250,Z2250⟩,⟨Z3335,(R Z6886 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4865 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 Z1427 92),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6212,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3575,Z7273,Z3575,Z3575⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z5017 u42 42) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1771,Z5625,Z1771,Z1771⟩,⟨Z2758,(R (R Z6408 u83 83) u88 88),Z2758,Z2758⟩,⟨Z3824,(R Z7771 u31 31),Z3824,Z3824⟩⟩,⟨⟨(R Z703 u110 110),Z5279,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u7 Z1995 7),(R (R Z5761 u42 42) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6660 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4273 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4698,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z5436,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,(R Z5998 u68 68),Z2310,Z2310⟩,⟨Z3388,(R Z6923 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4927 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2544 121),(R Z6260 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,(R (R Z7416 u80 80) u83 83),Z3633,Z3633⟩⟩,⟨⟨Z538,Z5200,Z538,Z538⟩,⟨Z1819,(R Z5651 u127 127),Z1819,Z1819⟩,⟨Z2828,(R Z6460 u31 31),Z2828,Z2828⟩,⟨Z3863,(R Z7823 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z759,Z5304,Z759,Z759⟩,⟨Z2042,(R (R Z5777 u42 42) u106 106),Z2042,Z2042⟩,⟨(R u57 Z3033 57),(R Z6731 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z5465 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2404,(R Z6042 u80 80),Z2404,Z2404⟩,⟨Z3470,(R Z7018 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4956 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1633 92),(R Z5578 u93 93),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2634 u52 52),(R (R Z6314 u31 31) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,(R (R Z7542 u82 82) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z564,(R Z5232 u93 93),Z564,Z564⟩,⟨(R (R Z1866 u68 68) u108 108),Z5685,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2855,(R (R Z6518 u88 88) u108 108),Z2855,Z2855⟩,Z3967⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨(R u126 Z3195 126),(R (R (R Z6797 u31 31) u68 68) u82 82),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1296,(R Z5498 u127 127),Z1296,Z1296⟩,⟨(R Z2451 u127 127),(R Z6134 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,Z7145,Z3521,Z3521⟩⟩,⟨⟨Z440,Z4983,Z440,Z440⟩,⟨(R u65 Z1701 65),(R Z5600 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6366 u31 31) u82 82),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3763,(R (R Z7656 u31 31) u108 108),Z3763,Z3763⟩⟩,⟨⟨Z647,(R (R (R Z5258 u42 42) u102 102) u106 106),Z647,Z647⟩,⟨Z1925,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1925,Z1925⟩,⟨(R u116 Z2921 116),Z6602,(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4119 u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z5366 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2204,(R Z5852 u127 127),Z2204,Z2204⟩,⟨(R u126 Z3304 126),(R (R (R Z6852 u31 31) u68 68) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R (R Z4563 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4571 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1041,(R (R Z5376 u42 42) u106 106),Z1041,Z1041⟩,⟨Z2233,(R Z5862 u127 127),Z2233,Z2233⟩,⟨Z3318,(R Z6862 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z287,Z4831,Z287,Z287⟩,⟨(R Z1339 u82 82),Z5506,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u46 Z2456 46),(R Z6176 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3547,(R Z7169 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z454,Z4995,Z454,Z454⟩,⟨Z1715,(R (R Z5607 u102 102) u127 127),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6376 u82 82),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3783,(R (R (R Z7701 u31 31) u88 88) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z653,(R (R Z5268 u42 42) u106 106),Z653,Z653⟩,⟨(R u46 Z1935 46),(R Z5736 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2947 57),Z6626,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,(R Z5419 u93 93),Z1112,Z1112⟩,⟨Z2261,(R (R Z5970 u68 68) u80 80),Z2261,Z2261⟩,⟨Z3352,(R Z6892 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),Z4883,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7300 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z503,Z5030,Z503,Z503⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨Z2770,(R Z6424 u83 83),Z2770,Z2770⟩,⟨Z3829,(R Z7779 u31 31),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z714 7),Z5288,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2012 71),(R (R Z5766 u42 42) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6680,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4330 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),Z5441,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2345 u110 110),(R Z6010 u68 68),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3422,(R Z6939 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z336 7),Z4937,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1600 u93 93),(R Z5559 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,Z6272,Z2560,Z2560⟩,⟨Z3647,(R Z7461 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z545,(R (R Z5212 u42 42) u106 106),Z545,Z545⟩,⟨Z1827,(R (R Z5662 u102 102) u127 127),Z1827,Z1827⟩,⟨Z2836,(R Z6480 u108 108),Z2836,Z2836⟩,Z3880⟩,⟨⟨Z777,(R Z5309 u127 127),Z777,Z777⟩,⟨Z2055,(R (R (R Z5782 u42 42) u106 106) u127 127),Z2055,Z2055⟩,⟨(R u121 Z3059 121),(R (R Z6744 u68 68) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4430 u42 42) u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4785 u93 93),Z163,Z163⟩,⟨(R u57 Z1244 57),(R (R Z5470 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2427,(R Z6060 u88 88),Z2427,Z2427⟩,⟨Z3491,(R Z7064 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z404 1),(R Z4967 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1668 1),(R Z5584 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2647 116),(R Z6328 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3716,(R (R Z7597 u31 31) u83 83),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),Z5239,(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨Z1893,Z5699,Z1893,Z1893⟩,⟨Z2874,(R Z6570 u31 31),Z2874,Z2874⟩,(R (R Z4012 u42 42) u106 106)⟩,⟨⟨Z884,(R (R Z5339 u93 93) u127 127),Z884,Z884⟩,⟨(R u121 Z2121 121),(R Z5831 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R (R (R Z6814 u68 68) u83 83) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4527 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4581 u42 42) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1053,(R (R Z5380 u42 42) u106 106),Z1053,Z1053⟩,⟨(R Z2237 u108 108),Z5866,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3322,(R (R Z6870 u68 68) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4849 u42 42) u102 102) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5511 u42 42) u93 93) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2463,(R Z6192 u88 88),Z2463,Z2463⟩,⟨Z3563,(R (R Z7211 u82 82) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z477,(R Z5010 u102 102),Z477,Z477⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5611 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u116 Z2713 116),(R (R Z6386 u82 82) u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3789,(R (R Z7708 u88 88) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5272 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u7 Z1981 7),(R (R Z5754 u42 42) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6636,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u88 88),(R Z5425 u93 93),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2265 u42 42),(R (R Z5978 u68 68) u83 83),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z324 71),(R Z4893 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u57 Z2518 57),(R Z6240 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7339 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z514,(R Z5041 u127 127),Z514,Z514⟩,⟨Z1805,Z5643,Z1805,Z1805⟩,⟨(R u126 Z2807 126),(R (R Z6434 u83 83) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3837,(R Z7790 u31 31),Z3837,Z3837⟩⟩,⟨⟨(R u71 Z742 71),Z5292,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2019 71),(R (R Z5770 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6700 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4359⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4737 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,Z5451,Z1197,Z1197⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6018 u68 68),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3430,(R Z6978 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z341 7),Z4945,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1604 u127 127),(R Z5566 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2598 116),Z6290,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3654,(R (R Z7479 u80 80) u108 108),Z3654,Z3654⟩⟩,⟨⟨Z550,(R Z5221 u127 127),Z550,Z550⟩,⟨Z1836,(R (R Z5666 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2840,(R (R Z6498 u31 31) u88 88),Z2840,Z2840⟩,Z3884⟩,⟨⟨Z783,Z5315,Z783,Z783⟩,⟨Z2076,(R (R Z5786 u42 42) u106 106),Z2076,Z2076⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6757 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4803 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1254 57),Z5482,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2432,Z6076,Z2432,Z2432⟩,⟨Z3500,(R (R Z7091 u82 82) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z421 65),(R Z4973 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1678 1),Z5589,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2694 116),(R (R Z6336 u80 80) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3732,(R (R Z7608 u83 83) u108 108),Z3732,Z3732⟩⟩,⟨⟨Z609,(R Z5246 u127 127),Z609,Z609⟩,⟨Z1914,(R (R (R Z5708 u42 42) u102 102) u106 106),Z1914,Z1914⟩,⟨Z2878,(R Z6578 u31 31),Z2878,Z2878⟩,(R Z4046 u127 127)⟩,⟨⟨(R Z888 u20 20),(R Z5351 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u121 Z2128 121),Z5835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6831 u68 68) u88 88),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R Z4551 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u93 93),Z5393,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2241,(R Z5871 u127 127),Z2241,Z2241⟩,⟨Z3326,(R (R Z6880 u68 68) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4862 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1386,(R Z5519 u93 93),Z1386,Z1386⟩,⟨(R Z2479 u64 64),Z6204,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3570,(R (R Z7261 u31 31) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z5014 u42 42) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5615 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6400 u82 82),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R (R Z7723 u88 88) u108 108),Z3806,Z3806⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z5276 u42 42) u106 106) u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u7 Z1990 7),(R (R Z5758 u42 42) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6654,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R Z5432 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2302 46),(R (R Z5988 u68 68) u88 88),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3384,Z6910,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z328 71),Z4901,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z5545 u42 42) u93 93) u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2538 121),(R Z6250 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,(R Z7379 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z519,(R Z5056 u127 127),Z519,Z519⟩,⟨Z1816,Z5648,Z1816,Z1816⟩,⟨Z2825,(R Z6446 u83 83),Z2825,Z2825⟩,⟨Z3860,(R Z7808 u108 108),Z3860,Z3860⟩⟩,⟨⟨(R u71 Z749 71),Z5301,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2030,(R (R Z5774 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z6723 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4393 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4770 u93 93),Z88,Z88⟩,⟨(R Z1204 u20 20),(R Z5462 u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6032,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3446,(R Z7003 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z364 71),Z4953,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5573 u93 93),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2626,(R Z6304 u80 80),Z2626,Z2626⟩,⟨Z3665,(R (R Z7531 u31 31) u82 82),Z3665,Z3665⟩⟩,⟨⟨Z557,(R Z5229 u93 93),Z557,Z557⟩,⟨(R u116 Z1847 116),(R (R Z5670 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2851,(R Z6508 u88 88),Z2851,Z2851⟩,Z3939⟩,⟨⟨(R u1 Z823 1),(R Z5326 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2080 u102 102),Z5804,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u116 (R u92 Z3106 92) 116),(R (R Z6786 u68 68) u80 80),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,Z4494⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4810,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2448 u127 127),(R Z6114 u82 82),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3506,(R Z7137 u31 31),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z428 65),(R Z4980 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6352 u82 82) u83 83),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3756,(R (R Z7623 u83 83) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z629,Z5253,Z629,Z629⟩,⟨(R Z1921 u102 102),(R (R (R Z5712 u42 42) u102 102) u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6588 u31 31) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4084 u42 42) u106 106)⟩,⟨⟨(R Z938 u20 20),Z5358,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2196,(R Z5842 u127 127),Z2196,Z2196⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z6848 u31 31) u68 68),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,(R (R Z4560 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5411 u127 127),Z1079,Z1079⟩,⟨Z2251,(R Z5962 u68 68),Z2251,Z2251⟩,⟨Z3337,(R Z6887 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4866 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5525 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6216,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3577,(R Z7274 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z493,(R (R Z5018 u42 42) u106 106),Z493,Z493⟩,⟨Z1773,Z5626,Z1773,Z1773⟩,⟨Z2761,(R (R Z6414 u31 31) u83 83),Z2761,Z2761⟩,⟨Z3825,(R (R Z7772 u31 31) u108 108),Z3825,Z3825⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5283,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u7 Z1996 7),(R (R Z5762 u42 42) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6664,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4702,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z5437,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,(R Z6002 u68 68),Z2334,Z2334⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z332 71),Z4929,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1544 126),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),Z6262,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7428 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z540,Z5205,Z540,Z540⟩,⟨Z1820,(R Z5652 u127 127),Z1820,Z1820⟩,⟨Z2830,Z6464,Z2830,Z2830⟩,⟨Z3864,(R Z7827 u108 108),Z3864,Z3864⟩⟩,⟨⟨Z761,Z5305,Z761,Z761⟩,⟨Z2044,(R (R (R Z5778 u42 42) u106 106) u127 127),Z2044,Z2044⟩,⟨(R u57 Z3034 57),(R (R Z6733 u68 68) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1208 u20 20),(R (R Z5466 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2407,(R Z6044 u80 80),Z2407,Z2407⟩,⟨Z3471,Z7019,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),Z4958,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5579 u93 93),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2635 u52 52),(R (R Z6316 u31 31) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3691,(R Z7547 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R Z569 u28 28),(R Z5233 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1871,(R Z5686 u127 127),Z1871,Z1871⟩,⟨Z2863,(R (R Z6520 u88 88) u108 108),Z2863,Z2863⟩,(R Z3971 u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5332 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2095 57),Z5824,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R (R Z6799 u68 68) u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4821 u93 93),Z247,Z247⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5499,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u127 127),(R Z6136 u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3522,(R Z7148 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z441,Z4984,Z441,Z441⟩,⟨(R u65 Z1703 65),(R Z5601 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2704 116),(R (R Z6368 u31 31) u82 82),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3775,(R Z7663 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R Z649 u93 93),(R Z5260 u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u46 Z1926 46),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2928 u88 88),Z6606,(R Z2928 u88 88),(R Z2928 u88 88)⟩,Z4193⟩,⟨⟨Z943,(R (R Z5372 u102 102) u127 127),Z943,Z943⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨(R u126 Z3305 126),(R (R Z6855 u31 31) u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R (R Z4565 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27894 ok27894)
