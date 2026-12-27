import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s35738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 114362765934666) (lf 90117)) (node (lf 1368103) (lf 1035947770123173978) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 1080992560946430004) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 1103489671985922086) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 900819985864507432) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 7896161336625625464904) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735787) (lf 8191291192222633558024) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 936845489248239752) (lf 1035922479140667403) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819194011) (lf 981879282806980652) (lf 12819194011) (lf 12819194011)) (node (lf 121510599237829) (lf 9371981929517390020684) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 108861718052886) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 1116992771199516683) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 9371999926323713490988) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245066955) (lf 8855491117547673960538) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 7969903258232626429990) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 1080989262411497483) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 7822338321638029361206) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219110) (lf 16443228222) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11611021453) (lf 3359103) (lf 11611021453) (lf 11611021453)) (node (lf 132503030849709) (lf 1080973869248479272) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 8486484168583169130568) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 7674638245168773726220) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 100059182432267) (lf 1220629) (lf 1220629)) (node (lf 1564831) (lf 7527172396562072010796) (lf 1564831) (lf 1564831)) (node (lf 103367511405016791359471638) (lf 8634058127770183745620) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 11140382752) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375612447) (lf 1035937872303685643) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 954873077803057204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087583) (lf 8855491124144743727206) (lf 6376087583) (lf 6376087583)) (node (lf 3195163) (lf 104465416306736) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1117021359509012586) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8486466144289054965814) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801067) (lf 7674476113383164837896) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 3489988619) (lf 1187979) (lf 1187979)) (node (lf 3557187621) (lf 1117009263874179112) (lf 3557187621) (lf 3557187621)) (node (lf 8855378520966094717072) (lf 9371999941716876279880) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507124760752) (lf 7305658332095684329492) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256632915856606773254) (lf 125351036878859) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1507504) (lf 8855355984270085161004) (lf 1507504) (lf 1507504)) (node (lf 9076798001593970114710) (lf 9150666041026793046100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388927) (lf 7305658340891777351716) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2885984291) (lf 1080976068271767563) (lf 2885984291) (lf 2885984291)) (node (lf 118211393167559) (lf 1117004865827602484) (lf 118211393167559) (lf 118211393167559)) (node (lf 1004422578034032798) (lf 1103473177566429196) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457321) (lf 972886383511928902) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 96768634470540) (lf 1035922479140667432) (lf 96768634470540) (lf 96768634470540)) (node (lf 121509793800333) (lf 9371981917422762115126) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 900814488306286599) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 1117018059967332392) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916739) (lf 9150548943038434689100) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 8191093041535610290198) (lf 1859795) (lf 1859795))) (node (node (lf 12416360585) (lf 900819985864507399) (lf 12416360585) (lf 12416360585)) (node (lf 46734412128323) (lf 9150548925446248644652) (lf 46734412128323) (lf 46734412128323)) (node (lf 14564384969) (lf 9150621006130030886998) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))) (node (node (lf 55528088969251) (lf 1080980466318344203) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166964745) (lf 1144031961552699444) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778806339) (lf 1103492969715548186) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 118760007204926) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 122059347443786) (lf 155659)) (node (lf 56628540137507) (lf 1080983766665396314) (lf 56628540137507) (lf 56628540137507)) (node (lf 972888033719779464) (lf 1144046255204073524) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1603336999258325028) (lf 16443031590) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3506547) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 981884780365135912) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 8634031099575349706824) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 118756383326216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 1053936877918584843) (lf 3422724115) (lf 3422724115)) (node (lf 12752076954) (lf 1116987273641361452) (lf 12752076954) (lf 12752076954)) (node (lf 9002984002601856041108) (lf 9150666036628746534988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 8191327228716233981974) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 918844284206678088) (lf 14698111123) (lf 14698111123)) (node (lf 112713432342661) (lf 900819985864507444) (lf 112713432342661) (lf 112713432342661)) (node (lf 999920078253867162) (lf 9372026973210245202010) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 8191327237512327004198) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 1333091880732491784) (lf 1144039658134208523) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129207314784459) (lf 9150503894947532996662) (lf 129207314784459) (lf 129207314784459)) (node (lf 127008828350631) (lf 16443277380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 13758472325) (lf 3473791) (lf 13758472325) (lf 13758472325)) (node (lf 132503030833297) (lf 981896874993221672) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436416017) (lf 9371927884122838220872) (lf 5436416017) (lf 5436416017)) (node (lf 9372022478413690945710) (lf 999900281742016524) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1243039678052057092) (lf 112155286732811) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17114325167) (lf 8412616112101741101100) (lf 17114325167) (lf 17114325167)) (node (lf 135804653084887) (lf 8486529211176512684116) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 1507360) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112407) (lf 1117002667811340360) (lf 4228112407) (lf 4228112407)) (node (lf 56629748359235) (lf 1035937872303685684) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523604047) (lf 9372026979807314968678) (lf 8523604047) (lf 8523604047)) (node (lf 3178785) (lf 7969903263730184568880) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1117024658312331376) (lf 24741897609229) (lf 24741897609229)) (node (lf 12248998395249496195084) (lf 9371909859828724056118) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1630363545429098538) (lf 8191029983444245594120) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 112155286634507) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 1035945568885194792) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 7896161338824648720460) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 999900282278887444) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 128651921014836) (lf 12282159251) (lf 12282159251)) (node (lf 6644359235) (lf 8043735273822407524396) (lf 6644359235) (lf 6644359235)) (node (lf 66526426882133) (lf 8486484176279750525014) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204243271870) (lf 7231916400593078714404) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11208532131) (lf 963886877550231636) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1026937269984591924) (lf 127008023109831) (lf 127008023109831)) (node (lf 9371950412022486253726) (lf 16442818572) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309867) (lf 13557497930) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 1144008871808172072) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989720716) (lf 9150666024534118629430) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856929839) (lf 936849886690279432) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731785) (lf 954857684640038919) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 1117019159478976552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 8634058123372137234508) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 8191102048734865047574) (lf 2040053) (lf 2040053))) (node (node (lf 101165137297544) (lf 918834384642424839) (lf 101165137297544) (lf 101165137297544)) (node (lf 55531042054213) (lf 8634058105779951190060) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711885013) (lf 9150666042126304673878) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 130852890460196) (lf 3383707) (lf 3383707))) (node (node (lf 29139809902597) (lf 981902375571374166) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852041) (lf 1080983764853276724) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913024035) (lf 134704133701664) (lf 6913024035) (lf 6913024035)) (node (lf 3178813) (lf 8191327254005001420868) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 130855843250256) (lf 548883)) (node (lf 819750800901554310) (lf 1144034160575987719) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829174317131) (lf 7896107283534492270646) (lf 58829174317131) (lf 58829174317131)) (node (lf 134155788370084) (lf 1103489672657010736) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1116992771199516712) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8043744296414825070664) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 6272586616372495335436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10134659219) (lf 1116987274648551468) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 7822239236948668891180) (lf 1564735) (lf 1564735)) (node (lf 52232775721031) (lf 8412679184486756958292) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 93468823470106) (lf 17114783927) (lf 17114783927))) (node (node (lf 14765211796) (lf 963880277192015883) (lf 14765211796) (lf 14765211796)) (node (lf 125908377247941) (lf 981884780365135924) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853197) (lf 9150621013826612281444) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 130853024677926) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 1117019160485757030) (lf 11745468587) (lf 11745468587)) (node (lf 129207314768067) (lf 8412670160794827784246) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720846534) (lf 16443326538) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 139275) (lf 109960223064075) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 1080976068271767592) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595533) (lf 9150611991234194735176) (lf 132505178595533) (lf 132505178595533)) (node (lf 202317723713584) (lf 108861046964236) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14295408787) (lf 116557561364532) (lf 14295408787) (lf 14295408787)) (node (lf 17114325175) (lf 9150485875051465343020) (lf 17114325175) (lf 17114325175)) (node (lf 122609976631495) (lf 9371972926716181774420) (lf 122609976631495) (lf 122609976631495)) (node (lf 1999068) (lf 13153894432) (lf 1999068) (lf 1999068))) (node (node (lf 14966579355) (lf 1144024264971190283) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 1144024264971190324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122610245099727) (lf 9372063014101892137072) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293473) (lf 118759067680816) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 94561490010152) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 9150566945342316298294) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 999873890375434248) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 119855827861544) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 1026940568519524392) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 8634031101774372962380) (lf 5704933395) (lf 5704933395)) (node (lf 1666396739890462770) (lf 8191246162823429537812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782210711) (lf 136347495333895) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 8855392013067104190508) (lf 15235326147) (lf 15235326147)) (node (lf 5973385289) (lf 9371927891819419615318) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 999900283352629284) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 981901273039798283) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 1117009263874179124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 5973352481) (lf 1103490770289606676) (lf 5973352481) (lf 5973352481)) (node (lf 3211569) (lf 14899675230) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 116553870114856) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 7896125307828606435400) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574767) (lf 104462731952136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436088337) (lf 981879282806915079) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 1117024657037197352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 8486529206778466173004) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 118759605059720) (lf 981884780365135879) (lf 118759605059720) (lf 118759605059720)) (node (lf 55531042021381) (lf 8634103141776224976940) (lf 55531042021381) (lf 55531042021381)) (node (lf 52232909905995) (lf 8634103167064992415834) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 1035945568885194763) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502125765) (lf 1053967664244621364) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772459235) (lf 134702523777060) (lf 15772459235) (lf 15772459235)) (node (lf 3309887) (lf 111063962566726) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1035953265466703883) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8633977046484216512566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808365639) (lf 16443113520) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9887797105876965343236) (lf 3539321) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 981894675969933352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436465225) (lf 8855401035659521736776) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485231) (lf 8191093036038052151308) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403111059) (lf 1144008872412823596) (lf 10403111059) (lf 10403111059)) (node (lf 1432213954964602910) (lf 8633895976193365557292) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 47834326425623) (lf 9150548947436481200212) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957162926262) (lf 101166075904032) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302559) (lf 981894679258415176) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 1080963973643681844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810637) (lf 9371999957110039068772) (lf 1810637) (lf 1810637)) (node (lf 3277079) (lf 114360618450986) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 11745452195) (lf 1144040758250029158) (lf 11745452195) (lf 11745452195)) (node (lf 8634058123378647646346) (lf 9150539923744552026166) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1108016365720617126) (lf 16443441240) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647179) (lf 136348502523915) (lf 647179) (lf 647179)) (node (lf 12282388643) (lf 981901273039798312) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 9150620998433449492552) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 82473304375316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 119852807651339) (lf 14295408773) (lf 14295408773)) (node (lf 12752191664) (lf 8043699245025388494892) (lf 12752191664) (lf 12752191664)) (node (lf 8191327264458147414166) (lf 9371981933915436531796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640382) (lf 999910174259494944) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 999903581552459926) (lf 1026932871938015243) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1026932871938015284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612319) (lf 1103490769484300296) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 936856486981271620) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 954857684640038952) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 8855464076158700388406) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857656139946) (lf 7305658325498614562824) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695903) (lf 131950724382760) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1117012562409111592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586627) (lf 8043744298613848326220) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 118757188632596) (lf 2007219) (lf 2007219))) (node (node (lf 14563860629) (lf 139646432870407) (lf 14563860629) (lf 14563860629)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 119311441764553) (lf 9150611998930776129622) (lf 119311441764553) (lf 119311441764553)) (node (lf 3285391) (lf 108862657576996) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 1035944469373550603) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1035945568885194804) (lf 48933166964805) (lf 48933166964805)) (node (lf 193519952724000) (lf 1103489670912180246) (lf 193519952724000) (lf 193519952724000)) (node (lf 3391797) (lf 111063425695806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152083120300038) (lf 3441009) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 126450682724392) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 8633995070778330677320) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 8191246156226359771144) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 1026915279751708679) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 900814488306352172) (lf 16711622839) (lf 16711622839)) (node (lf 1531272257522516036) (lf 9371972922318135263308) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 104463671476246) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404368998033136959498) (lf 1035927978913873974) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 112713432342723) (lf 8634112148975479734316) (lf 112713432342723) (lf 112713432342723)) (node (lf 1558295504352788506) (lf 8634112174264247173210) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195149) (lf 7674737338654227218470) (lf 3195149) (lf 3195149))) (node (node (lf 125355869642914) (lf 1117010363385823243) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 1053968763756265524) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007363) (lf 1103496268921569316) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 118760544075846) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8781587038866296668234) (lf 155653)) (node (lf 30239321546787) (lf 1035947767908483083) (lf 30239321546787) (lf 30239321546787)) (node (lf 972891882211819716) (lf 1117021358502264884) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 195719848542276) (lf 1103496269055787046) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 918834384642424872) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 8043735289215570313288) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 114358336749576) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 1204243) (lf 1204243)) (node (lf 12013887643) (lf 1026915279751774252) (lf 12013887643) (lf 12013887643)) (node (lf 121510330671253) (lf 8855491109851092566092) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 111060741341206) (lf 7986667575) (lf 7986667575))) (node (node (lf 1794203) (lf 1144014369366392839) (lf 1794203) (lf 1794203)) (node (lf 125908377182403) (lf 9150666019036560490540) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245066907) (lf 9150639022727563657306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 111061815083046) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 1117018060974129252) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206509478091) (lf 8043699250522946633782) (lf 129206509478091) (lf 129206509478091)) (node (lf 13208400238163494748198) (lf 1103490773510832196) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13758505101) (lf 3383707) (lf 13758505101) (lf 13758505101)) (node (lf 16174686383) (lf 1117002666804314152) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 8634058121173113978952) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 882806691430170636) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801122323) (lf 109960223064116) (lf 46732801122323) (lf 46732801122323)) (node (lf 2089151) (lf 7822320301741961707564) (lf 2089151) (lf 2089151)) (node (lf 122610110882003) (lf 8855419056655101018196) (lf 122610110882003) (lf 122610110882003)) (node (lf 25233924184) (lf 11811553312) (lf 25233924184) (lf 25233924184))) (node (node (lf 2080595991) (lf 1080973870792310856) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 963880277192015924) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6376054863) (lf 9150639029324633423974) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 7453367408067613327408) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 3288703019) (lf 1117021358502264843) (lf 3288703019) (lf 3288703019)) (node (lf 42336231399437) (lf 8634040096878999814198) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 7305577260705321746440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 100064618266664) (lf 1187975) (lf 1187975)) (node (lf 3557187605) (lf 1144030862041055272) (lf 3557187605) (lf 3557187605)) (node (lf 1080978823360118928) (lf 9150666034429723279432) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16174940336) (lf 8191102047635353419796) (lf 16174940336) (lf 16174940336))) (node (node (lf 10256777031044682629126) (lf 126452897726516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4765294659) (lf 9150503889449974857772) (lf 4765294659) (lf 4765294659)) (node (lf 1777753) (lf 9372026969911710318676) (lf 1777753) (lf 1777753)) (node (lf 140204310257855) (lf 7453232293481722200100) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2886000675) (lf 1117004866834595916) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 1144026463994478644) (lf 127007486189767) (lf 127007486189767)) (node (lf 1144036915530088606) (lf 1103478675124649996) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3522857) (lf 999907981276201030) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 95119165653132) (lf 1053936877918584872) (lf 95119165653132) (lf 95119165653132)) (node (lf 990906280989769924) (lf 8855491097756464660534) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856929895) (lf 96766150443016) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 900814492534374444) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 1144039658134208552) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 9371909871923351961676) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 90170020102166) (lf 1859763) (lf 1859763))) (node (node (lf 14563844233) (lf 900819990092513334) (lf 14563844233) (lf 14563844233)) (node (lf 55531042021443) (lf 9371909854331165917228) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711885015) (lf 9371981935014948159574) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 8191327236412815376420) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275619) (lf 1117009264881107028) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 1026940568519524404) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806307) (lf 16442933274) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 108864805060676) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 118761215164496) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1117012562409111559) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972891882211819656) (lf 1144050653250650164) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 195719848296484) (lf 1103512761730449446) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1026920777309929512) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 8855392028460266979400) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 122054918258696) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 1812127763) (lf 1812127763)) (node (lf 11946770586) (lf 1144008871808237612) (lf 11946770586) (lf 11946770586)) (node (lf 9003002017000365523092) (lf 9372026965513663807564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 118757322850326) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832328853) (lf 954873081225707592) (lf 14832328853) (lf 14832328853)) (node (lf 125908377215173) (lf 918834384642424884) (lf 125908377215173) (lf 125908377215173)) (node (lf 999920078253801626) (lf 9372063002007264231514) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 118758396592166) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144039659006836836) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 9371864823832450269238) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726941351) (lf 1103512763743715396) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 1026932871938015272) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 8486529204579442917448) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 12349177868) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 112159514787892) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114325151) (lf 8486403088396713525292) (lf 17114325151) (lf 17114325151)) (node (lf 122610110881943) (lf 8634103163766457532500) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 12751192096) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375596055) (lf 1117002668079775816) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 1053952271081603124) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 9372063008604333998182) (lf 8523603999) (lf 8523603999)) (node (lf 3211553) (lf 111062486171696) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 1144050653854679160) (lf 3020251149) (lf 3020251149)) (node (lf 1495239061920104460) (lf 8412697182392592056374) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630363545428901930) (lf 82472499068936) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 116553870016519) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 1053959967663112232) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839167571) (lf 8043735291414593568844) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 12349243412) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 128649974415371) (lf 14429642899) (lf 14429642899)) (node (lf 13356277955) (lf 8412670155297269645356) (lf 13356277955) (lf 13356277955)) (node (lf 5973401673) (lf 8634058128869695373398) (lf 5973401673) (lf 5973401673)) (node (lf 140204243140798) (lf 96768029491236) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 11476967587) (lf 963886874261880843) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 1035944469373550644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376071249) (lf 1103472078591655956) (lf 6376071249) (lf 6376071249)) (node (lf 3326251) (lf 13960151120) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 100059182432296) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 999900281473581064) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473609) (lf 954857688062918700) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1080992560946429992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 8855419052257054507084) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 91269531746326) (lf 2007269) (lf 2007269))) (node (node (lf 118757323341960) (lf 954863185621057590) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042086981) (lf 8855419034664868462636) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711885001) (lf 9372026971011221946454) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 828759099599880230) (lf 3178761) (lf 3178761))) (node (node (lf 55528894308389) (lf 981902372551442443) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039095364) (lf 1117012562409111604) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7181459523) (lf 134704670638112) (lf 7181459523) (lf 7181459523)) (node (lf 3309885) (lf 118760409858116) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 122060286967896) (lf 548899)) (node (lf 1035923583015338118) (lf 1144034161180262490) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 8043681236124437119030) (lf 58829979623499) (lf 58829979623499)) (node (lf 1099004218327990436) (lf 1103490772168654896) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 918844280247222312) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845519) (lf 8412679177889687191624) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 84671790792716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 7896026213243641315372) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232775720983) (lf 8486466160781729382484) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 12349292570) (lf 16577781975) (lf 16577781975))) (node (node (lf 14765211788) (lf 963880280748900424) (lf 14765211788) (lf 14765211788)) (node (lf 117111747289221) (lf 1026920777309929524) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810651) (lf 9371981942711529554020) (lf 1810651) (lf 1810651)) (node (lf 3162391) (lf 12349423658) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1117019159478976523) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 8486457137089800208438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108016365720846502) (lf 1103503968455868496) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 112159246352395) (lf 253969) (lf 253969)) (node (lf 3691405347) (lf 1117004865827602472) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595529) (lf 9371972920119112007752) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792661942320) (lf 114358605185036) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1220741) (lf 117656804573236) (lf 1220741) (lf 1220741)) (node (lf 17114325167) (lf 9371846803936382615596) (lf 17114325167) (lf 17114325167)) (node (lf 122609976631447) (lf 8634112170965712289876) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 999907975236206624) (lf 2089087) (lf 2089087))) (node (node (lf 12819095703) (lf 963882476215304203) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 954875276826345524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699612375) (lf 1103472077786349576) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 12752191550) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 819749693805658152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301387) (lf 9371927874227233570870) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411765419) (lf 9127067656) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 125351036780551) (lf 1433735) (lf 1433735)) (node (lf 11437260579116744491030) (lf 1035947767908483112) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107619411) (lf 8855392030659290234956) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 108861583835156) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551422750854) (lf 136348502523956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 8120901717) (lf 8486529212276024311894) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 12349374500) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1026937272333533268) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1144030862041055284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 193520355442768) (lf 1103500665894404116) (lf 193520355442768) (lf 193520355442768)) (node (lf 3244337) (lf 1071978769453793374) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 117653515960360) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 8043699260418551283784) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 107761266884616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 981879285827190828) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 1144046255204073512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972369429) (lf 8634103159368411021388) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 999900282413105174) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605043336) (lf 981884783385329718) (lf 118759605043336) (lf 118759605043336)) (node (lf 97926090784102505085681668) (lf 8855464070661142249516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1558297154224275530) (lf 8855464095949909688410) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 12349390886) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565667) (lf 1035945571368353878) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1080989262411497524) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369789635) (lf 1103486373316771876) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7969930297422576746566) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 1053967664244621319) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 8855337975369133785142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 56631493189671) (lf 134703463465030) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 1026930672914726952) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434569) (lf 9150548940839411433544) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 90169349013516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161207443) (lf 1144008871808172043) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070564040734) (lf 8855256905078282829868) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 52232641372183) (lf 9371909876321398472788) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 11006148640) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 1026930675263766600) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 1116992771199516724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 9150666049822886068324) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 118758665027626) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1144040757645852683) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 9371900852629469298742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870067985174806694) (lf 16443490398) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 94567060045864) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 1026937269984591912) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 9371981927318366765128) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175186128) (lf 84672327663636) (lf 16175186128) (lf 16175186128))) (node (node (lf 1237015) (lf 119856096297012) (lf 1237015) (lf 1237015)) (node (lf 12752191664) (lf 8412634126500250615852) (lf 12752191664) (lf 12752191664)) (node (lf 9076798002144061571222) (lf 8855491114249139077204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563509310) (lf 13959299104) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 158331889238032) (lf 1035940071326973963) (lf 158331889238032) (lf 158331889238032)) (node (lf 113812943986883) (lf 1035940071326974004) (lf 113812943986883) (lf 113812943986883)) (node (lf 140202699579599) (lf 1103500665089097736) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309863) (lf 999906881764573252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 963864884028997672) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 9150611981338590085174) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857655943338) (lf 8191102041038283653128) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 136348502523944) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503480342) (lf 1144034160575987752) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6107586579) (lf 8412679180088710447180) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 84672461881366) (lf 2023651) (lf 2023651))) (node (node (lf 12416376969) (lf 139647037456436) (lf 12416376969) (lf 12416376969)) (node (lf 15235375299) (lf 8486466138791496826924) (lf 15235375299) (lf 15235375299)) (node (lf 136903762043093) (lf 9371972927815693402198) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 8191264186018032074788) (lf 3318163) (lf 3318163))) (node (node (lf 8338730055520019054755) (lf 1053958868151468039) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1053959967663112244) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859683) (lf 1103503964563554326) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 114361960628286) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (node (lf 7449600047) (lf 131948911951912) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 8855355999663247949896) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 108860778528776) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456905) (lf 1026915282100977708) (lf 11879456905) (lf 11879456905)) (node (lf 2039993) (lf 918828887084269612) (lf 2039993) (lf 2039993)) (node (lf 1531272257522515988) (lf 8634112166567665778764) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 107762206408726) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302683) (lf 1053942375476805639) (lf 1302683) (lf 1302683)) (node (lf 117111478853827) (lf 8855473077860397006892) (lf 117111478853827) (lf 117111478853827)) (node (lf 12765570287405265141786) (lf 8855473103149164445786) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244301) (lf 7969885243834116915238) (lf 3244301) (lf 3244301))) (node (node (lf 125355399856260) (lf 1144031962157006934) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 1080990361923141684) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504007331) (lf 1103500666968145956) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 130855172161606) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8191327257303536304202) (lf 286725)) (node (lf 30239724216359) (lf 1053962168632688730) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 1144042956669141044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 195719848542244) (lf 1103500667102363686) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 954863182198259752) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 8412670170690432434248) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 8781587002582412951560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 1053936877918584839) (lf 1543675923) (lf 1543675923)) (node (lf 12752142506) (lf 1053936877918650412) (lf 12752142506) (lf 12752142506)) (node (lf 9003002018649834406084) (lf 9150639015030982262860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 114359276273686) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 1144014369970962486) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 9372026947921477763116) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610245001371) (lf 9371999951612480929882) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 114360350015526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 1333088032240467976) (lf 1117018061242564708) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410282221763) (lf 8633995060882726027318) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400242012120989734) (lf 1103496271069052996) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 1144024264971190312) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 8855419050058031251528) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762365821102) (lf 909828289194442764) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801122309) (lf 112155286732807) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819292319) (lf 7896107278036934131756) (lf 12819292319) (lf 12819292319)) (node (lf 119311441748167) (lf 9150566961834990714964) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708437720) (lf 107764488110112) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4228112411) (lf 1080973871060746312) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 981894675969933364) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 9371999958209550696550) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 7674737344151785357360) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1117021359777448042) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8855401025763917086774) (lf 44535388872717) (lf 44535388872717)) (node (lf 58830516477995) (lf 81372987424776) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 109960223064104) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 981902372551442472) (lf 3557072917) (lf 3557072917)) (node (lf 1080978823360086160) (lf 9372026963314640552008) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974947) (lf 93468420816916) (lf 974947) (lf 974947))) (node (node (lf 10256777044238822162438) (lf 126450682724363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033730115) (lf 9371864818334892130348) (lf 5033730115) (lf 5033730115)) (node (lf 5973401685) (lf 9372062998708729348180) (lf 5973401685) (lf 5973401685)) (node (lf 140203773386943) (lf 7969741127546529169444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3422871587) (lf 1117004865827602443) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 963886874261880884) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144036915530023070) (lf 1103490769752735756) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 13289062470) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 96768634421388) (lf 1080958476085461032) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989769868) (lf 9150639002936354357302) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574827) (lf 882806691161735176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 918828887084204039) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 1053968763756265512) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698602707) (lf 8412697194487219961932) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691))) (node (node (lf 14564139157) (lf 900819985864507403) (lf 14564139157) (lf 14564139157)) (node (lf 46734412161093) (lf 8412697176895033917484) (lf 46734412161093) (lf 46734412161093)) (node (lf 136903762026697) (lf 8855491115348650704982) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 118758262374436) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 1117009263874179083) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 1035947767908483124) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181492323) (lf 134701180551200) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 7969930296323065118788) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 122059750096976) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1117012562409111563) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211803272) (lf 7527172402059630149686) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 125909316706469) (lf 1103489672254357546) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1035927976698888232) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 9150539933640156676168) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735759) (lf 8781650052977196253192) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5570224147) (lf 1080958476085461003) (lf 5570224147) (lf 5570224147)) (node (lf 434221) (lf 7379517379178834346028) (lf 434221) (lf 434221)) (node (lf 9003002018649834291348) (lf 9372062994310682837068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 122055857782806) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328845) (lf 963880277192015879) (lf 14832328845) (lf 14832328845)) (node (lf 117111478853765) (lf 954863182198259764) (lf 117111478853765) (lf 117111478853765)) (node (lf 990912328639266970) (lf 8634112179761805312100) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 122056931524646) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1053968763756265483) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129206509461699) (lf 7896161326730020814902) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407143297191) (lf 1103500669249847366) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758734477) (lf 9060024331) (lf 13758734477) (lf 13758734477)) (node (lf 1080961229026328720) (lf 1035940071326973992) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901283135817486237712) (lf 8634103157169387765832) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 104463000387596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220755) (lf 116557292929076) (lf 1220755) (lf 1220755)) (node (lf 12819292335) (lf 8633977040986658373676) (lf 12819292335) (lf 12819292335)) (node (lf 135804250415303) (lf 8855464092651374805076) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905573990584) (lf 972885277557686304) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375858207) (lf 1144024264971190279) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1080973869248479284) (lf 56630687899719) (lf 56630687899719)) (node (lf 69825364451415) (lf 9150666053121420951658) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 114361021104176) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 3288703013) (lf 1144050653250650123) (lf 3288703013) (lf 3288703013)) (node (lf 1495237412451287052) (lf 8486484158687564480566) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630361895557480490) (lf 7305604282303086018568) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 116557292929064) (lf 1433739) (lf 1433739)) (node (lf 34638307680279) (lf 1080981565829988392) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107603027) (lf 8412670172889455689804) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 104463537258516) (lf 811059) (lf 811059))) (node (node (lf 14429708439) (lf 128652189450292) (lf 14429708439) (lf 14429708439)) (node (lf 13624713411) (lf 8486457131592242069548) (lf 13624713411) (lf 13624713411)) (node (lf 8120901719) (lf 8855419057754612645974) (lf 8120901719) (lf 8120901719)) (node (lf 140203706269886) (lf 882806693040783396) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12013838499) (lf 963886877818667092) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1053958868151468084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376071201) (lf 134702523645972) (lf 6376071201) (lf 6376071201)) (node (lf 3391789) (lf 999917876880851032) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3506539) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 109955995041832) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 9372062982216054931510) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897103) (lf 12349145096) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957257) (lf 954857684640038923) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 1117021358502264872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 9150566957436944203852) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 93468555034646) (lf 2007253) (lf 2007253))) (node (node (lf 118759605059732) (lf 963870384875814966) (lf 118759605059732) (lf 118759605059732)) (node (lf 46734412128261) (lf 9150566939844758159404) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117012018962530504) (lf 9372062999808240975958) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211529) (lf 96768163708966) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1026938371845161046) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101460469257547055112) (lf 1144034160575987764) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7181459491) (lf 134705073340448) (lf 7181459491) (lf 7181459491)) (node (lf 3162431) (lf 122058944790596) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 8781650096957661364312) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1144034160575987723) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 8412616117599299239990) (lf 58829979639883) (lf 58829979639883)) (node (lf 134155788124324) (lf 1103496269726875696) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 42334217707533) (lf 3473785) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672361) (lf 954873077803057192) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 8486466154184659615816) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 8781343810401557757964) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 8043600165833586163756) (lf 69823216672799) (lf 69823216672799)) (node (lf 48934106488855) (lf 8634040113371674230868) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 108861986488346) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956615032972) (lf 981894678989979720) (lf 120956615032972) (lf 120956615032972)) (node (lf 125907840311429) (lf 1035927976698888244) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 8855491123045232099428) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 108863060230186) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 1117019160754192486) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 8634031089679745056822) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071983720075411622) (lf 16443375696) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385041) (lf 117656804573195) (lf 385041) (lf 385041)) (node (lf 3691405331) (lf 1144026463994478632) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 8634112164368642523208) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792661942320) (lf 8191327223218675843084) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1745045) (lf 119852807651335) (lf 1745045) (lf 1745045)) (node (lf 17114325151) (lf 7822338316140471222316) (lf 17114325151) (lf 17114325151)) (node (lf 122609976533143) (lf 8855473099850629562452) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438225983) (lf 13288128544) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579351) (lf 981896874993221643) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 963882476215304244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122610245099679) (lf 1103478674856214536) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162407) (lf 891820490707484740) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 900814488306286632) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 8486529194683838267446) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207851638955) (lf 90169080578056) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 126452897726504) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1053962166686400552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151171) (lf 9150539935839179931724) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 8191264177221939052564) (lf 2007267) (lf 2007267))) (node (node (lf 10134659209) (lf 136347495333899) (lf 10134659209) (lf 10134659209)) (node (lf 14161600707) (lf 9371900847131911159852) (lf 14161600707) (lf 14161600707)) (node (lf 66526426865737) (lf 8634103164865969160278) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 104464611000356) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 1026937269984591883) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 981902372551442484) (lf 1646665) (lf 1646665)) (node (lf 193520355442720) (lf 16442884116) (lf 193520355442720) (lf 193520355442720)) (node (lf 3309873) (lf 15973417070) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 119852807651368) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 8412634141893413404744) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324271) (lf 7453376393276635529224) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940489) (lf 981879282806915083) (lf 9731940489) (lf 9731940489)) (node (lf 1515703) (lf 1144050653250650152) (lf 1515703) (lf 1515703)) (node (lf 46734814781461) (lf 8855464088253328293964) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 12349259798) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 981884780365135883) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 9150611975841031946284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1558297154224275482) (lf 9150612001129799385178) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 1071957877524906022) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 1053959969877868630) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 1117018059967332404) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369789603) (lf 1103489671851704356) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1053967664244621323) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 9150485880549023481910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029808136231) (lf 134704671424600) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887797121270329483274) (lf 3219847) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11216124826914795094032) (lf 1035937872303685672) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7583965263) (lf 9371909869724328706120) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452463) (lf 91268860657676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 1144008872681259052) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 9150404810258172526636) (lf 1564855) (lf 1564855)) (node (lf 103367511432038939215151174) (lf 8412697198885266473044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 891803990382395424) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846487) (lf 1026930675532202056) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 1144014369366392884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 9372026978707803340900) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 12349472816) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 15771984035) (lf 1144040758518464614) (lf 15771984035) (lf 15771984035)) (node (lf 1679437) (lf 8043744286519220420662) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 16443621486) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 3489988615) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 1053958868151468072) (lf 1466531) (lf 1466531)) (node (lf 1080978823360118984) (lf 8855491107652069310536) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175186096) (lf 999880487445200916) (lf 16175186096) (lf 16175186096))) (node (node (lf 47832446984211) (lf 125351036878855) (lf 47832446984211) (lf 47832446984211)) (node (lf 1556664) (lf 8486421102795223040044) (lf 1556664) (lf 1556664)) (node (lf 9076770979996205891734) (lf 9150639019429028773972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884026638398) (lf 999917870841004064) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1335331) (lf 1053954470104891399) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 1053954470104891444) (lf 118210990497987) (lf 118210990497987)) (node (lf 140202699579551) (lf 16442785800) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326247) (lf 13154844740) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 981879282806915112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 9371972910223507357750) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207784521898) (lf 91268592222216) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7600842271574581133446) (lf 139646432772103) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 1053967664244621352) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 8486466156383682871372) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 999881586956828694) (lf 2023635) (lf 2023635))) (node (node (lf 14563860617) (lf 139646432870411) (lf 14563860617) (lf 14563860617)) (node (lf 8338874188302428700867) (lf 8634040091381441675308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14564384981) (lf 8634112172065223917654) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 111061680865316) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1053958868151468043) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1080981565829988404) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913040483) (lf 16442900502) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8781587032269226901566) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 136347495333928) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 9150503904843137646664) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 8781541966586139164680) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 14026940553) (lf 14026940553)) (node (lf 12819259563) (lf 954857684640104492) (lf 12819259563) (lf 12819259563)) (node (lf 1531270608053633044) (lf 8855473095452583051340) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 7674737329858134196246) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698143899) (lf 1053942375476805643) (lf 14698143899) (lf 14698143899)) (node (lf 125907571876035) (lf 9150620983040286703660) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610379350171) (lf 9150621008329054142554) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 8191246172719034187814) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284114751620) (lf 1026940568519524363) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1117019159478976564) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772442819) (lf 1103503965503078436) (lf 15772442819) (lf 15772442819)) (node (lf 3342661) (lf 7969930299621600002122) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 118760812511306) (lf 548869)) (node (lf 56628540153895) (lf 1053962168901124186) (lf 56628540153895) (lf 56628540153895)) (node (lf 936859236700815496) (lf 1117024657037197364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1603336999258325028) (lf 1103503965637296166) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 3473779) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 963870381587218472) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 8486457146985404858440) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 8191327221019652587528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 1053936879865249836) (lf 1812111379) (lf 1812111379)) (node (lf 12752142490) (lf 1080958476085526572) (lf 12752142490) (lf 12752142490)) (node (lf 9003002018649834406036) (lf 9371999943915899535436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 8781587010278994346006) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698143899) (lf 1144014369366392843) (lf 14698143899) (lf 14698143899)) (node (lf 125907840344261) (lf 9372062976718496792620) (lf 125907840344261) (lf 125907840344261)) (node (lf 999920078253867210) (lf 9150666044325327929434) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 8781587019075087368230) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508168) (lf 1144039658134208519) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 129206375243971) (lf 8855355989767643299894) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526567) (lf 1103503967650562116) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 16174686381) (lf 954875276826345512) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 9150566955237920948296) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 936849886958714892) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1243022085866012676) (lf 112159246352436) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 17114325175) (lf 8043681230626878980140) (lf 17114325175) (lf 17114325175)) (node (lf 122610110881991) (lf 9371927890719907987540) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708437688) (lf 122058139484192) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6375596059) (lf 1117002666804314119) (lf 6375596059) (lf 6375596059)) (node (lf 47833655337027) (lf 1026930672914726964) (lf 47833655337027) (lf 47833655337027)) (node (lf 6376054815) (lf 9150666050922397696102) (lf 6376054815) (lf 6376054815)) (node (lf 3293467) (lf 108863462883376) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 1117024657037197323) (lf 3020251173) (lf 3020251173)) (node (lf 1495239061920104516) (lf 9150548930943806783542) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545429098570) (lf 7305586267904576503816) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 112155286634503) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 1026938369496236072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1080978823225868432) (lf 9372062992111659581512) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 96766955749396) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291965446) (lf 128649974415367) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5033746499) (lf 7896161321232462676012) (lf 5033746499) (lf 5033746499)) (node (lf 48934106603593) (lf 8412697199984778100822) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243271902) (lf 91270471270436) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6644097059) (lf 1117004867103031372) (lf 6644097059) (lf 6644097059)) (node (lf 127008023044291) (lf 981901273039798324) (lf 127008023044291) (lf 127008023044291)) (node (lf 1144036915261587614) (lf 1103500665357533196) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244331) (lf 936859785516154954) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 9371999931821271629878) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929871) (lf 891813890416492552) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957261) (lf 918828887084204043) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 1080990361923141672) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134467) (lf 8486484170782192386124) (lf 14430134467) (lf 14430134467)) (node (lf 1108019663920054450) (lf 7969741119849947774998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14564139145) (lf 900819990360948790) (lf 14564139145) (lf 14564139145)) (node (lf 55530505183301) (lf 8486484153190006341676) (lf 55530505183301) (lf 55530505183301)) (node (lf 14564368585) (lf 9150639020528540401750) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 122056797306916) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 1144030862645379156) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 1053962166686400564) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913024067) (lf 134703328296992) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 114362363281476) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 8781650092559614853200) (lf 286739)) (node (lf 127005875298467) (lf 1117012563684425818) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 7822320307239519846454) (lf 1663051) (lf 1663051)) (node (lf 134155788370116) (lf 16443064362) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1080963973643681832) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 9371900862525073948744) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 82472767504396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3422773267) (lf 1116987273641295879) (lf 3422773267) (lf 3422773267)) (node (lf 21206827052) (lf 7527091331768779194412) (lf 21206827052) (lf 21206827052)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 130851950936086) (lf 17114783959) (lf 17114783959))) (node (node (lf 10335977612) (lf 963880280480464968) (lf 10335977612) (lf 10335977612)) (node (lf 125907571875973) (lf 963870381587218484) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853205) (lf 8855473108646722584676) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 8781650069469870669862) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 1080990361923141643) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 8043735279319965663286) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805189808295) (lf 16443293766) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 9060122635) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1053954470104891432) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 8855464086054305038408) (lf 114912858317001) (lf 114912858317001)) (node (lf 202317723713616) (lf 107761535320076) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14295408787) (lf 116553870114827) (lf 14295408787) (lf 14295408787)) (node (lf 12819292319) (lf 8855337969871575646252) (lf 12819292319) (lf 12819292319)) (node (lf 119311441649815) (lf 9150611997831264501844) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007261) (lf 999906875724562464) (lf 2007261) (lf 2007261))) (node (node (lf 10671579287) (lf 1144024265575612488) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 1117002666804314164) (lf 56630687883331) (lf 56630687883331)) (node (lf 105785658223678075989245982) (lf 9372063010803357253738) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 8191327243009885143088) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1144050654123114616) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920055308) (lf 8855419040162426601526) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13355938164155175485482) (lf 891787497707929608) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 117656804573224) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 1117010363385823272) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 8486457149184428113996) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 107762072190996) (lf 679987) (lf 679987))) (node (node (lf 14429905047) (lf 131948911951883) (lf 14429905047) (lf 14429905047)) (node (lf 14161584323) (lf 8634031084182186917932) (lf 14161584323) (lf 14161584323)) (node (lf 66526426882121) (lf 9150566962934502342742) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 936849888569327652) (lf 3162371) (lf 3162371))) (node (node (lf 15235063971) (lf 981901276059746388) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 1080980466318344244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376005665) (lf 1103489670777962516) (lf 6376005665) (lf 6376005665)) (node (lf 3178801) (lf 14497022040) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 112155286732840) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 7822338331533634011208) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 7305766411889671651336) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288604689) (lf 954857688331354156) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 1144042956669141032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8043744303020015894674) (lf 9371927886321861476428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 96767089967126) (lf 2023543) (lf 2023543))) (node (node (lf 972878684649324680) (lf 963870381587218443) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55530505150469) (lf 9371927868729675431980) (lf 55530505150469) (lf 55530505150469)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275589) (lf 1035945571099918422) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455614661) (lf 1035953265466703924) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023779) (lf 2007072) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 130855037943876) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 130856380121176) (lf 1106053)) (node (lf 1035927981531652230) (lf 1144034161448697946) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 8486403093894271664182) (lf 58829979607107) (lf 58829979607107)) (node (lf 1892455) (lf 1103500667773452336) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3506553) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695639569) (lf 963880277192015912) (lf 62125695639569) (lf 62125695639569)) (node (lf 5436465229) (lf 8634040106774604464200) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485263) (lf 7453223273088327909388) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161191059) (lf 1144008871808172039) (lf 14161191059) (lf 14161191059)) (node (lf 1432179319744348190) (lf 8412535047308448284716) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 52232641470535) (lf 8855401042256591503444) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 118757591285786) (lf 16577650871) (lf 16577650871))) (node (node (lf 14765162636) (lf 981894675969933323) (lf 14765162636) (lf 14765162636)) (node (lf 125908377182341) (lf 1053942375476805684) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810645) (lf 9150639028225121796196) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 111062083518506) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 1144040757645852679) (lf 15772000427) (lf 15772000427)) (node (lf 8634058124478226456714) (lf 8855392018564662329398) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108012517094375590) (lf 1103503968992739416) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253963) (lf 126452897726475) (lf 253963) (lf 253963)) (node (lf 1499315) (lf 963886874261880872) (lf 1499315) (lf 1499315)) (node (lf 114912724066449) (lf 8855473093253559795784) (lf 114912724066449) (lf 114912724066449)) (node (lf 202317723467824) (lf 118756651761676) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14295408773) (lf 119855827861556) (lf 14295408773) (lf 14295408773)) (node (lf 12819308721) (lf 7896125292435443646508) (lf 12819308721) (lf 12819308721)) (node (lf 9076798002144061571270) (lf 9150621005030519259220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720444884563640414) (lf 972888576092618784) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966841503) (lf 981896878281670732) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 981896874993221684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202699612367) (lf 1103489669972656136) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 909834889216999492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 918828887084204072) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 8634103147273783115830) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857656139978) (lf 7010510420318724866056) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 128649974317063) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 1080983764853276712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151123) (lf 9371900864724097204300) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 114359142055956) (lf 2007251) (lf 2007251))) (node (node (lf 12416376981) (lf 136348770959412) (lf 12416376981) (lf 12416376981)) (node (lf 15235342531) (lf 8043744281021662281772) (lf 15235342531) (lf 15235342531)) (node (lf 8120901705) (lf 8855464093750886432854) (lf 8120901705) (lf 8120901705)) (node (lf 3260675) (lf 8191237164420267802660) (lf 3260675) (lf 3260675))) (node (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1026938369496236084) (lf 44535120453701) (lf 44535120453701)) (node (lf 193520355377184) (lf 1103473178237517846) (lf 193520355377184) (lf 193520355377184)) (node (lf 3375413) (lf 108864402407486) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152082650513412) (lf 3408241) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243495) (lf 125351036878888) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 8486421118188385828936) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 7969885227341442498568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 981879286095626284) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 819749693805723692) (lf 16711622839) (lf 16711622839)) (node (lf 48933972254741) (lf 9150611993433217990732) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 8191210135125922136086) (lf 8121147447) (lf 8121147447))) (node (node (lf 1270031589404983306) (lf 1026920777309929483) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 97926681115941660810297348) (lf 9371972904725949218860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1558297154224209946) (lf 9371972930014716657754) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178765) (lf 107763280150566) (lf 3178765) (lf 3178765))) (node (node (lf 94569074278532) (lf 1117010364392734806) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 1144039658134208564) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772475619) (lf 1103490771363348516) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 8191327255104513048646) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1080989262411497479) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455107) (lf 9371846809433940754486) (lf 113813212455107) (lf 113813212455107)) (node (lf 13208400242012121219142) (lf 2007224) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 1053952271081603112) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 8412697192288196706376) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762366017742) (lf 7231916387398939181068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 100064618266676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564847) (lf 9371765739143089799212) (lf 1564847) (lf 1564847)) (node (lf 103367511432038939215151126) (lf 8486484175180238897236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924214) (lf 999890383049900064) (lf 25233924214) (lf 25233924214))) (node (node (lf 4228128799) (lf 1035937874518523976) (lf 4228128799) (lf 4228128799)) (node (lf 8412670170696942895236) (lf 918844280247222324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604059) (lf 9372063007504822370404) (lf 8523604059) (lf 8523604059)) (node (lf 3162395) (lf 1071957878195994672) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1080992560946429963) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 8412679167994082541622) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801099) (lf 7305541231908302716936) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 9060122664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 1080980466318344232) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 9150639012831959007304) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507124760752) (lf 90169885884436) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47832447049751) (lf 125353386082356) (lf 47832447049751) (lf 47832447049751)) (node (lf 1556656) (lf 8633995055385167888428) (lf 1556656) (lf 1556656)) (node (lf 9076798002144061472918) (lf 9371999948313946046548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310388959) (lf 14496235552) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2617548835) (lf 1053954470104891403) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1080976068271767604) (lf 127007083520195) (lf 127007083520195)) (node (lf 1144036915530088654) (lf 1103466580496564236) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3424553) (lf 936857586492899398) (lf 3424553) (lf 3424553)))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 96768634470564) (lf 1026915279751708712) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510062301325) (lf 9150620988537844842550) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071985919098699946) (lf 8781397851398063046664) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 139647037456424) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1080989262411497512) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 8634040108973627719756) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 10066591766) (lf 2023603) (lf 2023603))) (node (node (lf 14564139159) (lf 139647305891892) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 136903762043081) (lf 8855473100950141190230) (lf 136903762043081) (lf 136903762043081)) (node (lf 3350935) (lf 8191291207615796346916) (lf 3350935) (lf 3350935))) (node (node (lf 29139809902627) (lf 1053958870366240852) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120453641) (lf 1117010363385823284) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181475939) (lf 1103475377529241626) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 8191327250706466537534) (lf 3522869) (lf 3522869)))) (node (node (node (lf 900799099506311300) (lf 3506545) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 139646432870440) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 9371864833728054919240) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 7969903241739952013320) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027202705) (lf 1035922481355735084) (lf 14027202705) (lf 14027202705)) (node (lf 12819259547) (lf 963864884029063212) (lf 12819259547) (lf 12819259547)) (node (lf 1531272257522401300) (lf 9150621000632472748108) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 8191246163922941165590) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269907) (lf 1116992772206690358) (lf 1269907) (lf 1269907)) (node (lf 117111747289283) (lf 9150638997438796218412) (lf 117111747289283) (lf 117111747289283)) (node (lf 121510733373595) (lf 9371981937213971415130) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 108862791794726) (lf 3326221) (lf 3326221))) (node (node (lf 125355869642884) (lf 1026940571136852058) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502109321) (lf 1144040757645852724) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772442787) (lf 16443015204) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 8191291228506517274698) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p35738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac10b423f811e08fa283c6ed0a0d0f3603683cc82a701a40a946158dd61852309c6eb0c251436376850c8a131bb428445058dda1412285c6ed0a1501fe033807e8e4f1ba439347298dd21ca21e7c06d079d0f4603683d0879701b41e551518e0e41d2820c3532081453e026903a843301ac10c514d8f5a06ea8a5d10300e1452612081f6a28f02140838176a1bb17f401947d181d64372392c55f0e121c923e2c7d10f8943ee0d2806305a243ea1e9c06d07a545162e285c7228713942c651418d021d323f8c8430fe144fe2d28b56902b1fcc40a479f91361e7a89ec48708c944ee0828140a27302340d89126a26f07ac8185135839207ea899c14d0a7944c61e2853ca25f0a24354512d80ce013403f512b891e18ea3c3c7a9037502fe3c380bea25303fc24180dca24f03fc24280dc8ebf1d7c04d479190e21e42892c4131531448e06e80f7032d44863ff876a8eb7017c044875b1041352e6c285a51a9542de13890b6a23f2004408c89d10214476047827d01b910de048843685530aa406e50d58e6a16ba401c05f22391e1605f90d502851e0605f87810f0a226c445876b1006447603980070761446607b91188877024421d511b95ce2bac3398af2a23301ac13f80dca22f00dc04d482188da017c1a383df076512b641084aca22b12e406e478b8f1602fa889c05f0285430e3c080be9107227c44186d08f77017c10e803b00e1003e3b787d2800703a410f826b00be000c42187bb0416003c00290c28007017c3b9879b0005444639a831a8fdf21c43f7510f8f2e1e8a864c015017e43243a947c990861f22886c2830d511fee44587faa217072c13048098fe620223afc75f017d44260298259220f072c0fb47838f0602fa882c2830d75440e86f81baa203072486750ff80be038404b807321fb1dbc3bd50fb8216050287cc4d30b3a15d243dc06b10f543de26684f8845b021c11650f5a1da43ce11187c1112943c602f80e9033a06ec0a087970f591df63e488430ef943be13f82108f8321f43e047658eca20aa43dc27f10f543b6378871ea1d7229441cc89f1071131e2ea84c70e41224644988908f131e2405f50e9906a213c4554825913e2092873c6fb0b4a1cea450c8a31142426a3c6c78d113a1db2872c48701b9438e24985c4a1c307240fb47b991161ee286fc7ad0edf222c3b750dd80c6087c01c80708ef322743bc50d3a052214285cc605100f1b4485c88508f6b1edc44e87c48ebf1e0444d87768eb7202405f875f0f151d463da87bb0ea21d6c3b5880721a5436e3c280bea1a7434c03a50d99116200a001c0710006050214dc29b017d1f4644e87d0a1af024424080dc8eb31d6405f479791161e5a86ac79711161e123acc7590f0d0a6e3c4829b0fab1d6c3ea50d3800e0eca3c9c89b0f25434603890b5817e42d43b550cf851601ac16f82108f4b21c43d247998ffe1ea23acc7590f32050285fd0bf0f6943360d18140a197226c3da47a1913a1e823ffc89b0ffd432644e8782a18f03bc862c1bb017e42d43d450c3828201c4860c793217f226c3b550bd8376049c3d590bb913a1e3285cc8a31101219e45281ff913e219a0fcc1f9003a07fa85bc1c304151f3e14c80bf0f9e42d644d8780a16701ac145887b839208423b1c76310f542c637887690e7142be00f803103ed0ff602783fca15b03ec156502b8de240aa855c6870e9142a638b82f5029e0ae417650a78aae129c82d47e78dda0e142ca85048ecf1d9c3f350a58dda156c39441d583a6075437350678b32419a851c4fb10561c843b2c765112d1da63b488a0a143053c177509f814611a284ec6f30e39426e378873aa133223c3ecc89f0fb11da63b4888d0e41425e25385d2a12b1bfc1d6851ca1271bc43905091a08600ca847c82709f5423637e873a8fc3228c3f0508b8ba6209444f8848a11304d40c850878dda13742ae8597026a141a842c4950d75420e26684faa1031644398507f8e12158c83a507d8562081c16a4885910a1b42413c893104d41ee3828748a0f3208c41bc8a3106d41de41b88a3111941d637487248ec31d843f282d6a0e71b4441d8893110941c628e8823105f228c417506f860e0c2415e823ea0db0cfc835c2ab05460372834c1d9051208fa833c0a30325419636a9034a0c70a1411f5061899a136c1b980150fee226c3a7505f8b2210a4231505d8e6e1abc45088a310e9416e38e90598ba6131e4488893109512f625e80c9098d183e375860e8a8f151c82bc4cb09f1415600d802f0735414e0e681cb06154146183830b011e072c143823ea09f0c8c183453f86a614fa826c09109120d4c21d47ed91361fb2825c3dd1cf54126402904790e21e62822c0cf01aa00ca821c1cd039e1b9a820c06d09120f2a81fc6bb0d860a0c81ec49301b91cae383872a8baf167c2eb472d8dd21cb281dc06701f601fa2e1c2830d4d14fe0488489086514e629f86dd0a7116fe2e180d90b7d0ff603380fd07fa01fa81cc06709060fdc1e650378dae40d62cc8730a067104c32550318e3e1814817c88f10a7227c429502d882615e2815c71f0e722234814c8a31141409e37086dd0c6e18c41468210a04b15342a98d16a047155c39150218dee1c82271c4e109c600ca10cc1d1050a086280fc59d203b134c2b950198a96127c80c501b840e088a80cc3ad07d5) (ReplayFast.packedGroup 6 0x486491c85770e76280c188858f026204e44a281830b1a0c1c15786e3057a0b1c01981dd08620d3451691ed0c26286291cd22713b220e490c8a2f1476166c2cf8a030b1e488a91ac5f5006548c62cf8576a433021404484c909be4862913c495024202240438553246e280c9138849104a07fc27d84ff0d960d7c91a52278242154c91b8a032462489a91bc08501124744266908fa11e20ea91ad2331376417c91752318b26173c2a98a2f14761bc40c1819300a248c4390523386be0224043836b0c9a28648c98a2ca46304845178a3b0de222dc0408089010e223c446882503fe40a427d873b09921b2c188858d060e045415e8033086248be3268a2ca44f154c2ea8a2f147616944f8859f244e280a916c88f0e4148ae2c892298dd61cc2913c4e50b3648962c9922383061622910c8491096209444884fb0d8e1c8290fc5f50be600ca90ec55309f604840cb521b89be161a154c089010e192a150c2a1055148662bc8a02a42f1a3c06e521591224082909c1350a0d4846191874ca41f1d2c906c6d30e61482e36b8730a413021404485970b26280c8e889d8a3e30a9c19f51d9846e1962517c085011228bc51691d90e621bb436c86eb13b228648f6886d209e20fc0c191d1140547668ec8085011247c4436883f0b26280c2bb92078b364816191874aa4071254900c2a70d8547c65178a2d23b2022404391f0a3ff05940c851fd8be21842517ca2f06461cc436c8945061a24048fdc237060928be8ec83230e921a0451780850112165c2c9859913b2280c4dd91d123e647e640e883ca3ef0a9c35f51f5839608fa8f9c089010647828f8c64b23df19848ea51ed8112021c8e951eb861a25128f4c3230e961d24182828909261a8a8f3c64d23cb1c748f1c89110d14786251844aa3bf1d0c18351d98e1e27c43828a330a9a1bbc36f808523b2280c8eed0f923b7475c41d51d98306413a8ebc8910e4147561918748a3a7177c32651d1899a15e2005d0db001608328e7c08908f2203a8e6c01b03ed472e2c8858ca3930d2c1f883caa2f306ec8bc8096a38f015c0fd4ef78346069c0d28ef69d4303b407080eb1d4147161d991c3a24201d28e0c7930eed46fe37581faa37b17dc32b51bb8f121fc418b51b9807a0f6c1d991b7a24201ca8dac2830d72121c35151b38b6213942c351b18e1e1d228d7c1a905a205023bec27103861df28d6c0e70086111404d51ab855a036c26051a9807601d286ec5ff21b9469e2ca91a58dda1cc28d1c5970e610d5e1e9840686ab0d5c1aa86e6a3430d441cd519f89060f328cec3f507a1466e430883b0ae546663468746a32f13342b95195848207e285fc1bf0f76082e85f820aa32717c430751918d02196a8c7c1a502ed463615b830aa3170c8406e5189850206dc893503d836e40f28c3c7af0ead461635386a5230717dc32e51818ab213743f3517f86860ec28bec68301b904460888152a2f7016c1cd51798ef21eaa8b8c49322e140f6147903ca2ef17c432e51758f1e1dea8b9c48f079545c63a2915e913f092444f516f888a02628b6c03700e145ae01881faa2d3120c1e55167828645968238756a2c70d2c1cd51618dd21cc2256c80f0959457e14786a6a2bb13dc094515ba0a607da0bcc143221e05e23c8c7910ead45661a583d2a2af12441a583cca2ab0d0c1d9513b89060f4a894c70f0e8d445e2ee9030a22716640c850ff906a1b4286ac8370ae5430e085819b0eee1e7c0bb5061833600e48a5504b81f2117405748a386960e7a44fc04103821df604b877d045d0d461a8834f0dcd227642685d29137165c0c94893899a0bc61b284f885d30ba436f82f08ebf020c3af488b89b241823adc4750eb51d460328750911311fc86a4887810643fa442c19d22752206036912890fb06748894003833a000a439c083222d21c61f4904a80eb017c03a407180be01c203bc05f00ed01ce02f807280f3017c03c4177810a05da105c0630415026e041809a845f021c1174179810a05e21dac06507690ece03283b2812f020c04b441b8112106a1d8c06507610ee603283b8876f01941db420d80c608320a1c061028505160308144828f01840a3414180c2050220cc089083102660418098813b020c04e486b8946111a20ec08908391c96374872490c3224c442485591262182419c89310651f9644987e48f7f224c3df484f9126215240cc89f10311f3644f87cc8eab222c3aa478f91161e3a407c89b21851d3e44d874e8feb226c40747df8fea1f7a3e1c7f50f852136427884c907f213c41f4835909e20d2415c84f1055207e427881e901b213c406486590fa21aa431c87d10c5207643e881c901721f4405485790fa215a3f4c8a30fd121764518864908b228c42e47f38fe621ca421c7f310891ff63f987fc8ebb210c3ae484190e221023d7c8710f5d1d4e44e87528ff322743fc47b3913a1eca368c8890da11fae44386d08fd32204368430f8fd20c3a3aec7eb061d00563ae80148eaf1d5c00a47558eaa00523a9c75300291d3e3a78014a29703a402f914aa16f018c85b50cd8216018486651538b2e42228a3c19b228d43be03590eea14b1c248525069811e41a2831c08f20c51cae374872a8867024421940af811602ba308c6eb0c2108460358210886b024421a4439812210e210ac06b0429084e0358212842f)) (q (ReplayFast.packedGroup 6 0x1fa99cc86510794cde17a833ca66b01ac109802901b94cce44788530c054cc6343932f8e1a1d1a89dc4dd0e2e1b9a416c409227610323efc36909fe20a441688570fbe1824996c6cd058d4cae1b493298bbe180a993c711064e1d2a992c3670c05426699288570c0a1b14366871f21320b1a992c7db112a0b1c364871ea63f167c98f86cb0d8e4c8e323932190ce1cda98fc59f263b49c4985531b83d60b1c3ed87dd10ae20ac30286cb09f54c662a8931786d2495a98ac6cb09ea1822989c1930322014405753118bde183a987c81f10b14c36308860f00b649621d1c6650bbe0e8c323530b8b3e15ca984c5df10a2217432353078cc617943235305815a0982981c37d071e00ca8c1c091011e460a980c2910d614bfe4278878a5fb081c7b952fb8ad21ca297ccf931d5609147ce52f7905e147a855c70d21554bd60f3860aa5e7128435752f1812202342c9858aa5df1c1c39352ed8b3619843a652eb86d64ba636892e7905613e2972c413203d4b8e2cc8464a5c3198439c52df8ac214ea96ec6610e914b6e0458019011e00a40fd8262a5b3022c0478260a5af022c04782a704c14b562ef8604a5a7104c2b952d188261932967c08b0032023c0148731237e098a966c019005207ea3b3c7670e3d4b2e048808f2321226637b88988ec31d84453489985ae1c843b3c76711314b2641592c7912e4082962c59f0ae94b0e048808d22854b0601b807321fa21ca95fc861114d4af606680c105594aee34086be8ac71c242b18728a5730a140e88212a56f09fc88f52b580aa02ba959cabb154e0d9c54a52b18dce076418552af810e09a43c4511f8392084a1dcc475068e0ee488f841ca55b03fc26152ab80c606fc3a752a9886a10ec802c59113413a062e685d11d013fa602892a69e5f3fa42e585d11e5d3fa67f485cf1e593cde79c90050b9e3cda79cc5cb0ba23ce2953c0f704ae02ba952c6f90e714a8e24883d0a5433aac01f8eca91432284446529f899a15d294ec60b253740bc38f5117991a321c88b8c84a51f01a4947522389ca488a94cc5df0c114a5e8f18648a52b1ac4949c763112946de8db83b0a52343ac2ba528f80da14e2946c4910e8d0b6e23783df23860eda169c2d30d920b6a945c44101314576022915ca513023c14380dca50f0a2c108478d87ce13dc039878d02511d4e3a9876c8f0b01843c2510f834605dc8878142a50b016c01952838bf24a0638a86e6a4ff0a9405282608f8b09a414c87c5045949f60d7811902a549ee2939279891e0f428f6c48923d949de13f82aca4eb1924939c31104560c12938c83f115620f443286650c8e49be3628736a4db0c74935c2b7060949a62cc924ca4c7124c2e15253887e174a85cc9f106220cf251dc5dd0c0928ce265854509f528be310884510a127c626589f09433177485c4a03909a22aa4f8c54521ce13ec4ecc827114d26ee3858726934313942c448b78cca1ce2224c9a124c6280c5178a3b010a0224918883b104e49a44ec84cd1376286445b8a3308921c9483a89f10db61514927c60f06be13e24ddd263140602240428a2f147648c441e881d24d22764041924f0b32494c4dd5269916e28cc933c6e9234526869318a03145e28ec2a188b714660214044859f246220ec41c8827106621242e985690ad6158c4ec89a113e213342a386fb07ae1472932c4df0fcd498e45b8a3324c3164c8b0525f89be14128f6c353079911264d08a2f147602140448083249e11244ec85950b1e26ec8f68a028747180c427886887330e6400f83a2a4bb03e4057525b80aa115c92cc34d0735493e45b9161146548263849074889348240448083107a20749278a030b2226ec24f83650891493e41d88270aa222dc51984cd09f20d7c1b48a190c1e1b6c83a51ed893e48c441e881d089547ae2cf85d4945b163c26f85069203223c84948b7916e223c92748b7916e28640ff890123da28b2480d259107228bc51d8085011248c450191eb12021cc40428087046e060c6ef52599072482292bc82510a6180c36584f8a4a70dac2265233899648be41284f8a433137c28548b7a49e223c0ff8839103222dc90c89d9245e494c4dd835f0c1e176c91952538112493c4478839010a22dc40c921913b24744501859123d62404926c0ad032d48be044924f111e20e404288b7103248644ec91d11406154c446902903fe20945178a3b010e13e426486cb24a626ec91785910de217c42148587249a195a92ac6610e6d494e927888f10320224041844ca43328bc51d80850112020c90c92311406163c285835f07160e444d089bb093e1122928c14f0e2e150291ed23d0c9514261c584dd0a11493e51790ed14754936330924b8b361cda924c8650c99491e37086110c1e016c1a7839aa48b137428352438722184a91fc717029e0bb291dc2370615192e332864aa46f17c432b52218db21cc245bc13513b2154c0909221024222dc09a89d90aa648ec91b8a030112020c04385d30b3648fc4478819104a07fc27d86cb089619344dd8a2d248316442148586a47f28bc51d813513b2154c849523d90ba205a91dd237140628bc51d84c909ca13ec4f89239904a1694913c8490ba522de91389d9116e153484389f0928b0e2c30748b7a44e27640908a2f14761bc445b8081010a022438e888f111a1f6441c81ff2052) (q (ReplayFast.packedGroup 6 0x221443e820504060e9c1d590c88753067407491028177020c0df80bb0f760e9c3a940bb837e087404180e10f761dac3c990cb2556050c1d480bb04190b3e31c83df1e7618e41ef8ff3041204141ea93a90a0211847598efd10fa4db41674eb3804a005c1cd843d00723acc3ca53a98c720f7c9d0c3db1fcd3ace3bc93971d654e7649983ad1285453673e8e249fe708240908fa580d2019c0b54f7981aa030c22e84be88c3009400b846127593bf60d5851b028522b67f183e51fe918e631c806d1e6918e68a6939d0c7208241ea806d00d601a40bc8f791dfa3e9408287d1043e09ac3b5879310fa152c7f988ad275d4e769d483370c724e7410493a1020a01b487882d11fad1d9626586f50eca1c729d7c19d020a03a401c805d0ed61db43c9880f217621f4094850f09e2168c9b6856ca75b14041cd53ab8b2211929d4c209274f04849d2c06900ce05a29d1c779012d4e86034806d1e01453610483d501aa030c25f914d206a04849cfc72f032d453606a80c307aa12fc036845f22994e76036806b1efd05e62e78178a73700fc9cbc0e301314e2694789f69c8b1e3c3d1463980ce01b473d4209841218e49c480671c894e2631c9388a6b301b40338e7b1ce60f5c7414e4582ca3912767d2930d5d22ce16880028c733b3c45993970c7122ce9ac806d1165026e127809aa73322543914ecf87b64d64104806d11660594767539782ca08229c9c66b0c3d4e1e1ea80d5018612fc22d935ea6b30f549ac935f9cfa1cc29acc3d5004a005c10485010b320e6a727c6e50dbe15026dcc6f50e411d963b284f8841336e41ea820901aa030c723c599097d0826104806d1c8e393a740d29321d9391e0338e771c8e0f747414db987aa01b43988e7d1b723a0471683e71c453a061ed83e11fd539de1f093589c9f39bc2cd806d00ce393c7408e76a6b30f7c805514d9c5e1cc285fc21d217d43fe45090ec9b7301b40338dbb1b720f646db4f598d221d2273ec025002e1bb4375839e9ceb1c449ac4e6f9fea0fa47fc41c5838e07143f44e638e3a140e3f4888c8413082428193869cc3201486c904721b600240a14e4d840e236a281d36d0a0608240338e6d02ca0824723c0671d11390e2f786109b9f1b8436d853c8ee3398c72e45038aae154409a89e28413373c3b88e4326da01b471782090aae15441f389e31fc6140c3984e439b9e1dc41ed83e11c8605947f54e4387c20f543b88dcf02ca03540618179201612fc22d8e390e61373e0bc83d501aa030c31c83db1b9e3b5c7218ece8c7301b476946358c721b6c31a4dcf804a005c37686eb073e373a721d35f097d22ce7de83db1f891fce1ed8fb88ee305e43b88fcb07b60f5406a80c3097e3ef470f935e8ee301b47e2417980da4e4c0bc8fc4859f143c2b64179a72601b4034817911663bfa0bcd393059e01b40bc8ed28953020c01b80990ef61ddc3b78797101e01c4102814082f31dc41ea936d09524e4c0bc87f30ada13c4036810511663ccc0ce8039025238fe3c7914c916705e43b883d526da4e4c3f9856d0dda0354068938b0b811fce1f4806d1ff11b2636786c90a391dc60bc9393093e12a4167850f00da01ac034801700463dfc7808ed3020a3cd443e8795208e1de43b887bb0fa23d647d381f70482096c4398eb08cfb1c4c9ab467b8de21cda26ac4290cad0b3e0bc83e92726082603681651ff105e69c9806d00ce05e42e88e4e82f3129c24f939300ce01b473c88b300d639640348e47093212a41ea936d01aa034402e80251cee05947218e4f020a06740bc850f0ada17042e3856f09be163c399850b1c9a1d6486d87830f160b3c16888110fe639bc3a28e7d0cf619f431e85e5041243fc26a8755083200fc73a8e3f08ae10d2726c06b00da019c72c827904ee39f43a28e6e82f3019c03680691c8e0674082806b1cb20354068878504f209c413b8e7d1cc239bc3a285c50ade0c040bc8e4c9167019c0368db9206a22ca9cac0ad08d14e4e1eb83df07aa019c01280171b7a39cc9c9903507354e4e03383dd07be3a241eb8e730a024e466de8730a6c31c349b0538f868e10629c6c4cd09f2208c41b91470ae94e2e2c78730a2eb02648ba81289ccf3ed4733538980ce39b29c3c0671c894716009800523894e1603480671c95394e0338e52a7071c143935381a6ca17029b6c2fb0e4e4db47e8537f8bba180a9bec2a706814dde9bb88cc9f6b0f7c1f28fb4a6f71c2c17b8726a6f30ac49bc51b9868646e29b7c0d501a201b403485c726de17129bcc5dd14761c04403537793ae081c4b5536d81aa0344384936ca6eb1c1483a537380da01a40338e871c92145473c537193de25b410388cea6df139429e536d8e0a171a9b5d3670e754da639b9367913a22aa731c21b1cc54d962c9818303214d8e1688f2aa6c301b403586870c714d7e22d8730a6bb0c8c19f535b8b261cc29acc06b00d20cc415b82f2a6af01b403593558bde18da9a9d319244d43fe37f90ff21294d462bf8432a69f007410848038ee220141ef88028cab194c32a86308ea31d44106534d856e0c1a9a5c593032d4d261a183d907614d1e13c820c902711b421f841906e61fec409534589220f329a1c6930bee18c29a0c34d08654cfe3888748a67b07541085111835a09ec88851b38b2210848d941798346042c0bc533b81ea) (ReplayFast.packedGroup 6 0x49362cc840f22c2300c6028599211e0484926540b815a166404882a723ee502422884b9281605ec06e44a98bca1bcc254547790562162a3ac1d903961842a1fcbc7287e2f32a39d44127bf4f7c453464f899a50b441d883d104e219427e864f06be4c446d35471870e4c42a37c891212551b68538baaa8d717948395469869a183aa33c6cf09f5519680f9079146541de83b9020a8c70c749a65461891a1a92a2fc88f0e3d423ea1684cd0aa6423aa1fd43f17a5517632586f126bd516e5f5931f18154926924942ca8b322443915457911e1c8aa2ac5532041514e19193c6a8a34f5c983544f892a1abaa26c31102ea0c1aa25c5ef286d4c86a188d351a461be4327859f264151260ff944790ee1abaa22c2fb0e4d510e25386aea8831be43358736a87f4c7c5e7543d8bbe4aa2a1dc1eb147550e651d86b104361882699cd331a7550de38386309a6719ac69954358cca19cc65b543385f60cf2a18c6650ce634d2a17c59f0b4a343a640c54d0aae3202a16c4cd26155036266930b0de25032a15c4f90a3a0f5c2e9542980660afca13c4e90dcd509624684b10d75508e26691d120f213e2a10d20d2331507e183831121fd50763398096a837495c44754198b3e360aa0bc335241d505607984aca827167c87f5411906e211aa07c01f03f5503683b871ea493177c924883ca8171cc423486d90972462c18354098962501e24686bea80b154c27f540383d64262a00c2a504c94ffe2c88183206e16229fec6631a7122864508720a7f70eb430f464f8bca19cc32753f98cca025a9fbc86110d219329fac1cb0c254fce1b48546a7e33acc65e53efa41616229f6c66521614fae02d846887130e2423453e98ed2439a9f3c64b0cca4f9643288a90e714f8e1ca93e183ea184a9efc89121d94f7633592a4a7b70bd417453d98016248a9ebd1e3213948be9178868a7ab15442a98cb0a7a715442a98cbea713150c2a9854527114f463789030a79f1b2c32653cd82da0ffc0b453cb8016262a9e4c2890d794f1e3a6874b0e1a3dda9e2c7050e954f0e2a885530a8a326a71bcdef1c76173c71a4ded9c6e172c2e88deca7830a2435253bf8de21bdc5ce53bd8aa615145ef53bba12640845ce4e379bd6173c71b53b98aa2154c5d7412b808a04aa6ecc48d1bb14e4e37c9392900703b44014813868a204a16dc0ed05b51d6e076875a915b1254456409b8082026a98fc665263d44ee376913aa2df039c8b7510f8216443a9dbc273045922260d68888910f00dc44353b58b264ec29a3c58f268d21f60d8887ca72b16649ca52fb85f64bea93bc0fb24ed488e2c99222910b0184442487381c221ca99dc049267541a63289068a75b4eb4057801d003e08fc9d9c0db08691d4630e8750a763060c2c553af83061624372830aa75b031c064823f006210d29d4c493272f0a2406e5391826a142a9c6c4a30ba54e1e36f8304a70b0a4419f535f90d24d66448871ea68f060c74f53338e4e41d4319863105160b7c24785272392184c957c1c904212436186890ca5570adc17552a983d61812917c84f0c0947168ed901ea36f207c43f51798d8a19328b4c70d23a94536193933ea293158429c510383ce28ea870c27f042d04ae27b812a8f0300b400d81fa80031e04000800d236d43060e48214a0c710cc8bb4ff38d6e4a4c3914fef8dca0bba7d1d0c100e53e0e02690e09ef30d0c1da4f77891a0a2432986a28ea347143a84f49892606dc3a285c49e773f247ea86431f253cc61b59298915b0f7c4564efb9d6632ec3318cc09d6719ac3328cb49cef1c542f786309cdf0c2c12a905090e339bc74188711d1139be73b8e6e9d5f0dac1b48a929d3f137c2c44e9d81ce11cc3af4e7d8dce0d44729c5fb0065025e37880969c8f0d2c8b44dd98ca64aa2517c1d120c521f624585850b891a862fe84270cad1a7e34f80db0d411f4611b825e8f93177451d866b145d1eee13f82128f3f021408581a321911d4e37985dd26661c7a31cc5530a9a2722254c5030e3d118630e93468017002c31c83d508c20f6c1ef84a90ea61cc4034879f08b63bea3cfc0691e091d4e1ea83df00d2035406184bf1e0914062cc8196895301a473e8dd888c3002c9c243ab8dae1b4c2a04179899a48ba04bc7690e6d002e04b800b1ca5025e005809702f24e1c1d5445f8ade17021d5c0671d050ea60ce80ef0f090e9e0fb8612859f16642334209845a1f2495740978016025c9ac40bb81c645e204bc3d501aa030c72380672721002e00582cf0c720f6c9c38f3080170b3c31c83db041204141ea80d501860174074819d012e12fc262843d08b6117c22983a90016118474f8fa308ea12a204bc2cf0c720f6c10483d5074e025c7bc8e290e61025e1ea80d5018612fc21e84c500ba002c07483db007204141d584611d3e025c05d8f4888c3067407481050d723abc7f7847d09510eae1ea935e874f0b3c31c83db04123fcc1ea80e90072150c08280d5018601ac25f843d074e0ea42288e9d1f064e5c8ba8475068e1dec3bb87970f3e1fd477e938d08310ea60358f76874f035406184bf00d611747bb42cf8c720b3c1ea83db07be4534398400b833a03a408287d1043e09ac3b5876f0f26432c43e83ad0756002a04bc08301d200e402e801700460ea403883a70f2a1de48a48096874f06740748039020a)))) (q (q (ReplayFast.packedGroup 6 0x53e426694fb061a5382a7dc5df107a20fc43291d3061a08ac9368b1d05621bf436854f9861a2db2a7ac30d16e953be20794ef29e253d2a7bc2b11cc553d62078553292e0c342ef86f10e42223c42981ff2656191ca758b26a9e70dac92b54efa81a539e1868b64a4ab483c207925517ea2fac92485df099a50b42cf822b107620fc93688ab1736423437e831129ce218292ac40f292e4954a7794f1899a177c378942d0b3e20ec41e883f10c2219445582af23a649cc84d54ef9602154ca3ec5df2126223c42981ff0c0a091c8e952558de2103c5f1942d0b3e51f441f84551156495435d54b583ce40c2907d4b529da483ca58c30d170d483e266904d081e52c4a7785df061a40dc2cc87310db21b4c907883b107a213c432932b0c8e53ac599520f8aa6474480f817516c6518c1838541163e0c4409d920ea963103ca77830d168a154ca5854ef861a2ddaa76c30d16dd52d62078bf717da302c2ef84cd0aa652c45e190650b321cc436c94b5107620f442788652656191c5d894eb8cc252daa5ac55317da516c826840f23a2407c0ba8be120ce0c2c183822b145e0c8494491d3091a21a49908891296952c61b594b1105213e2a74d3ef054e501c20f8436a8135024982441f883e4c12a73c2af060953961158262a9c700c411f54e1a85a2db2a6fc5430815537636986d50c61536e0ba94d9855e0c2aa4bd497086d535e0f28abaa9ab08ac8e954d38646517298ac22b24d913ce1b585df058a4c5479884f3100d0bae15b926d063a1c2c17b8a2f05d553460f58a6884a30dac12854cf803a43baa66c7072889532e2d28736a993061c19a85890dba1d2aa63c845111953162ee86f32061530e15887010fd150ae1038f46972b1bcc5ca52358c2a18441ca9234a20b4414361510da21a1b0a41ac84d106a20ac37d84cb0b4a50aaa60c6e320a152fe5bf94bd861a300aa5dcc0b0ce62ff2a5cc713078a14daa5bc4b50d7552d684e8bfea9671c143a354b18bbe20744328447293a191aa57c6610c8d52b6379871ea9572d3c1868bcca9531254a53c6610d7d5266301824b29314ebe2c993aea92f1234a4b43a78062007c1d354a58bca19cc32354a3909e180aa50c30d169d0946434886d109e207c79882510899527e26484fa874f0d6c1a683a6a837154c1b5941b213951bea3788a6a93b1984842549b8c0640bc8495499a61e1132a4bc4810d75525604893030c1e18541ad81f50065501e2409406a62b1c844478853104a4c5427c54938dbe413aa48c6610d79523e2a28d58a91b0dac82b54898e2618c2941c2b7250552161a98489086951ee3728306a7df164c0c193eea8bb4e1c3a553ff899a132c6a3441fa8ba4ffc20f545da7fe5022a27c4530e614f3e21d848d0d754f1e24084c4a6431c4c31d520f856222628f3c5a51a8d41e600589ae95ab002c4d4464f9072489a20fc64f083e479c056822b081e514c56a9079241e4c84a2e93c710d2224438f90230de6323ca388d38a78f166432686c50d961c7c4478839278e15e2990d20f0b32350c99094711916523c811520f9a4651746935079815a16641159079241e4c7c69885df23a621a442792a91585483e1158d2d1a86474c436883f290941e66918d27291a347256ac0ad081e154c90787228c9f107c3278599081e514c8b08d451a824c7c692464f883e479c2cc822b081e514c8b08ad5289e51ec83c864b279e193a83cc40f1b624c1c6d59471198e154426680ad0b3249a40c9812102ea13ec83c91d0a89f361c6c5864b0cca07fc43b9443194e0e1ca27939495ab16648b0840f15aa51ec32685df1b36192c6cf4ad58b3245842078d751b0e362c2ef864b10d2213c9548ad894830ac4163441fa3ce2904119823128b6514c56a8d3b1a4234fc378859f214e32240568599012249a40c98133025a05ec019834d083e4e54a40c4b701b92b560568ad527a602b4a2d8d850de21c7c447921d0fb22094367809124d20484099812d058e501401981dd06be0d6c3094ad5815a4f4c56a545b804a52029e9c4cd29112b560568d711b0a1bc42a9871d111e487442986cb25522b52520c59928a6524452091611a792906119904d099a1664048840f22c236b46d7859f285a20ec41f8827115651046d1945b1482150c9e985451ace45243899269029614dc09984e7006552462cc91611b0550261189408a91f223c41c9485a78e48c2a05c14f22915026a4282a728165024012843aa913154c90e8722a8b713ec9e7c12124d14936a2d8c06a3cf51fc8f3520f911e48740ff93cea3cf08ac20791e7241e4934a47949103fe51ec43b8bc9179e52245e954918c9a177c5fb864b17e5523e5f18be917da5236325948910ba21d2a45c59922c151ee0568599081e51eaa44c66507461abc1af84952729483e8f3920ea90f1bdc38f547b90da20fc8e893c782ea064a907c0ad0b32064c18093c6a3cf08c405685990456483c926948523ce24b4a0551e78b324584056840f23ce1334924947d0b322fdc2ef864d28f621a2924cbf52492302a8f3c59922c2103c5f18beb17da177c2a986f123cd521605685990122123421d8025069a4e5425c80dd290705ec0c9524d97ce49345e6520fa41e0c040c9548181aa10ea90ec599111e209490e547f8b3248a2a3ec4cd0b3250b441d947b904e4872a3cc35f2729) (ReplayFast.packedGroup 6 0x5032af5d1db2bd3133496255e78b66488a94bd2970e3d579674c8bd0abc70c3459855e18aae323aaefc2952a95577638985c50a62124c31d55db857a0c12aecc5511839575e15886f705a9575637185f52a415696183830900420af4ad255d3aba62ebc2a88bd0aba74ee42ab8ba0aba3439c8468c46aa87032caa155c18916171a9e1cbc72b6a2f12010c08d0042566a640d3c319025702ae7d4752b49573601684ef2ad1572eac58304ab93008c0ed823901b95696ad29592ab8f0c34ac655c5879618d2ae1c08d00525482ae0cd190a963232630c6f10dee1bcc63055bf8946129c5cf467d8dd6390c33e87132086564aa97c6eb0cfa54baadecc050b3e2f9aaddd5bb0aae152c5ef55bb975e56e62a68ba2ab6f2fac2a68bd4aafb1c14191920520f6124c2e080cb2af956d687c859d0c9d56ce2b9959982ea5662ad8c5e50cc61922ad7c6f70dea2e3aad6c5d3282215daad5cbe70b3a2f6aad4d5a717da16745f055a78b4a167c5ea553f882654faad2c0d3047d568e8108b98ab3b2ef4ace8bb6ab4309f4acfc0f70559567687c902d176949366018beb1782104c926559b860e0c24047958aab33166cac3559796da2d0c5c1841309463ff2acac08d011e0c22ac8c5970a0e1b74ac89204ab27562c019817f2a4156460cb8191256a05ecac7c0c90b8156365b690f916c1562e15e82bf006555ee1848307011e55eaac4c0db01920ab2ac3d49324095616191833cab07119c07c84c4ab0309f411f557fa5ba191aabec1b12a8555ee36f9579864641bc184957785121d22abac70f24090bce15b83310e22548c17955738b8255c62498748a0d30c1483486e6aadf199433d556d88264c7cab5c30d170555a637582bd0bea1b9aab3c413263d559617d872caa77165ca9d55638b3a193c80f55618b2e150ca8b555f8946127c652552f8e2654baaaec4a3093e32f2767cecf2125556e24f8b2eaab32d048538b20a4eb179433992752549525e8439496aaaf165c09a85670a1955569368715145e553aaa9c6f10cd64172aa8c135032d553e18e82f5255555360ba902ca983183ca608614aa974a5487655498cd61abaaa3c6370c6612441e555458b2e48a2aa1c0d7036e41baa8dc22b2a3555062d2854d012d54fe26985ad263954f60ba8578aa7715a4a8b553982420642a9bc2b706620c1aa9ac2b706620c12a99c56b0e5554c62d285d2aa5f00cc15e8e7caa5b0d3421c552b8b3e5102a69c8331075514ea2994d298cf1bc437b8c66aa2f04d428654978a9a155c64b441f883e545c8d39496aa530c345ab51e78b3e479aa93c17506221cec8759230aa4b07b40f58a66a723165c9c85523945e0c121c9c59501520e4c234552186160c1c143823eaa3f127c2e9551d83da297289dc2b72275546e1888308aa331b8c1825517a89e107aa8ac1e714fd543e817871ca9fb44dc52954e98e261b9aa2dc5670a0d513e376938aa89b21a442a8620a813167c41d88a72462483ea26909a883f483c20f8bcd29d2528220fd4092916107aa04d3ef292d4fd61868b4ca79f19cca52886725494d7e1868b54883f4fbc20f8c21289e50241d393cea09b4fd411f4f5f978e2f4ca888bca984310dc21c8481091a47dc1d3441fa41e4fbc6108f5f28123a649f79409083e516c826809126be123421d803106b65454a8784b908a64884a7e5515863e0a2418295138db240d2a87c6a9047e49b436182ab21de53f436f8636a6bf4fbca04841f241e516c8268091081e1aec24084b908a610ec398803106b61b6436994fd063e0c14517935ea9fb037411f949586420c129afc63b26bd502615394089ebf308420f920f27de103c5e38bd117a62f242ef94fd15fa167ca878661296e2e842ab947c9843107c90793ef209a103c21b843901b612042468031003e0d6c1a691f7047e49b4a898c2123ee3a661868b529843103c06d8481091a49b4a8980c923ee02bc0fe8c210dee0ac4240848d23ee49b406d840f1d32525436f8713060a0c2c18881751ebe20e47ab8579061a134c5a34f5f8fc60b5410086349eaf0c345a44e99a3ee4d7a610cc31187630846178b1103da167c7af8f57088a3a629afc30d16aa4d7c5a65513978e2f445e986f10b3e505c5e594950e2647145e2544f8dd6513aa88c59f282d4d7e378935f2949416682c9092aa1f191c433867aa8434a6c99451c58a9a47129ebd3d72949505ea52886729dd483e907841fa7de0c8ca0b874d083e5082973d2e7265154361b4932b25cf4b9c42c54e38996353aa10c48d086d505e191874d28ba123434794e30875427e2cc909e883f4fbca2d80910b32107ca0b94210541542e1868b3eaa031b7ca4ac2110c75483e9f7920f0dd25252941c36b06d231e2907d20f27de53a494153f58bea4fd2941c40f2a0a541ca809282aa131bc4a16859f0aa620fc41c88ab1092527639b949d0ba54a0e941950796d20c345f35505980a540e1868b80aa035034a7fc30d16fd53f6153841ea5075034601520fa41e4fbca4b928308a64582941c6e9209a1aec882848d0d5210ec383803106b20d6c94182110c6d52563988599292d509602d839ea41f4fbc9079495074e10eca128438a9f722aca77c6730df21cdaa4ad20f27de516ca3f8439006200bc1ad9495261949568eb881b088d483e9f7840f29d2483c92a94ef29ea)) (q (ReplayFast.packedGroup 6 0x270c4f186e50dbe170429e84130a86508a796d5ef29820af415f9302921f0c8ca60860f0c2a23bc04685f52ab2005c0fb48f791de5562478d4932af123be34684b30d75212e389904c8fef530430781750bb641cc816422d863a57cc9364179a8fe02540bc822d29f11f1ea4484f5851a0842116d545061a2d4c4888915168608b45c383232be22c7427a85430a8a2d8438791b1067e55e4902828302f6124c89c80dd20d61a8c03e83c5081513d61588b7f1686104c26695991072212441d88270646244c48a890f122243dc27d836d06c2048c19f84f516c2158438791b12af24814141817b092644e421b906b2b2d13d641984130b3a1c0c28f95630baa21840ce84a5037617b48c3422d96fe104c48a89112ada167ca169417107a2df440e93111c860d7c1c7837d088e564c24a90530d861aec0bd868920d507060a782f282f35514a3f809502f20c345a48b3911e62da447b85530fee2c5415886f70e42223c44b884d03820c8c47784cb16ae1c3c8d892050b36124c2de85d3094641b45b541c18aa61c844469029111e07fc41288190fb223c447a8b3916de23bc36584cf09a213d4a0282c706be0db40e0867310950706324873904e607043aa87c7045913d62658b570d9613245b788f711e6049427a85611e5a2d9c2f783c50e26522429e8537029a438a796c67329de192439c859b0b5608ac1888309060a05fc15e93031e5a3cbc48bc0bb089d23be412888309f217941af884ba6222d9a3fbd545061a2d242a98b69056e57c49368b6f045628bc37887f709921b2c9408b670ce6479432447f78de2154c390830d063a223c446882509f60b0c3f482f50bca4aac38a8b66882f072cac04179a8fe02541ea860111de154c18681792be2105c3fb883b107a475c43286c50dde1bdc58c8413064655fa3fbc4cd2b660c342a984cd16321bdcacc91d70e42212c447882509f210fc2e9859b0b3a48143878b5c882f0c342668b0f11ca2cfc47382b10dee475c390883b111e56644128883082e13e427d85ed024604942f5c74f0fee0dd20bcc30d0aa613348bc960d02f2104ca068917163e0ac437b91d70e42223c412888309f213ec2f585ed123620ec1b681230eae53642b987a50b4205da0bcc30d0aa6319c5c091d70e42212c44794af02f1536618684cd2bd640b45c05179861a154c266946324da05d411595eb17022d14209902d107620f48eb886522f152be2a9859f24a6503291fc2f5247d517e1e29488a6bf08aca6c4f5785620b5a477d5451eae23bcaf894a108260c3458886f728be4856191883903fe407cacc9215168d4b1ea5791b0a42b46c436594aea09b0f1431b48ef9eae5514a50841326be1bc42cf9417061a2d3447588ef2622390c1c7837d2b26562cae790532a4e0c127abd545061a2cd233ac1072c110256a3f8f572a8a574c04a8bc1175e2f445f58c03099a584a04acf5728fe5514aff95d32c3641345db8ba517222c045f38365093e02545f69021111e225c412884d0a8e174c5ea84118b3655d204acbb7174a127c1b28939259213e42a386cb0d9e134490a84110dee1c844478897103207fc426844f0ba6025412585ab0c9219d439a8785113148565d28365088e485440d504d899a4134b0e92c717562e2420986f723b65662963c4cd06ca584487b841310564b1c5cb561da44e2ec45d58413263e54245d65227899a0d9424f961121ee104c41295bd244d41362668bbd173e2e2c37b961d17860c8c39088950ec641345df95bf214e4bb697686aea09b0c8c5de90ab177612a41578305209a09f419f55998ae656642bc561d8b3e4b2487b835f262250745dd561b9eae51fcaa295ff2ba62ecc5d08bc7179a2bf424f84132c361b2cb0c888f103207fc225824b0c99586e5e684132ac62f14498960717a61c3cb0c888f107240b40ba9578ac3340845c656078b3e193c9854f57abfe51fc7ab555982f641b27abcf572c0e0c34aac8b6d16fe2d0c5989617899a104cb0ac5512c230d9424f9610aab30c342a9955916722c5459386f706ca127c390888f112e2064412884d089e50142e985d9007e068405d55598aa60c3426695592c2a1bdc8eb87211076223c41290f706ca2cb4ad9c4132b6640b2b0ac4cd161a2c64b09c365093e104cb08c4f9088e583e40e8828aab32c3c59f82b10dee0c8c390888f1106179459e870d215648142cd9558ac0f3d5caa2830d169e2d2459a8b5316222c8c20986f70aae127c3909563112e2d1c426870f24ab481c2e94f57aa8a3d5c186925516da2dfc5a18b312c0e2e1a92ac30d0aa6495458a8b2716722dbc37b8365093e1c84447889710322094426844f280a174c2ec803f0b5602ea92ac553061a5834b078b1f16662e0437b8365093e104c92a560f8aa60c34378940d0b3e475c209884b2a3e2cb2b06c4cd0aa60c345878b45167e0ac437b940d0b3e475c39088a7111e1cdc31f8882ac1718fc39b560982ee1e943ab4f579eae0c345aa8b3516a62c8c378859f0aae127c82d560788260d9424f942d2c0b47e42235603882650b2b00d5e923a22f0c2098c04abff0bd4afec31d067957ae2a995eaabf7133481655f9894657de33286aea09b413411f95f5803a00c41cd55eb8de257aaaf9d4752b020cfaaf8d26d145e1c44aa755efabaa414430852818dd617bc94055ed8826) (q (ReplayFast.packedGroup 6 0x199439e88a51152214c3b18a3b2886475c3938707165557be17d833d0622167c1758b8f0e76434c96a55eb83f23d42aead4d1061a5452a68d4d11615310e873908d18853116873908d1889568e9e192610b7e0084ad195a52baa0c340fc8a5d03d63d9aaeed10314e9575658081f914ea079c7b355cf97aa2f1c5db95cd8a8a5232ad3d0e7211a30f2ad2d13f061a569aad1cb6f061a2fb2acec5dd1105565e5ed8bcd2b2754e44f8557faad2219c39e557d861a2e12937d26f0c9148be36385748487177c3588243049a48bcab4557b86be1822abcc59f0b4a3532ab6c6fb0dfa30fa89fc59f227d2e3e37d86fd171d4f969f295698bbe1922ab1c66317fd5566aac958aa5634ac4a90555b8b26060c912858d2a865702aacc13301520652a4ec36921ed2c1697f86b696072c145808af9099a52745815353894e4d4aaa9c5e50e02198ca97c2070c41549e83d8493278954360ab8190870b0e14aab54d3a9a6147aa85c48b0b8152062579480a6734ce43235509861a2ca2a7dc30d1645494e929929ea9b30c3459354d5861a2c82a60c413088d52be209836b21ee508c414817510ca5354185549d8aa254329e1c8f103064f0aa49c36b21ee51dc305546b851208faa28c4a1088d4cf6146933ca87f183c9bac05b03ed243e2b5937480430084930890ea8232e1c4f88b609fe7129c7f954058dea4772010c021121e4f0e83f957ca66717bc9995359907620f444888650e3e1b1432452ed81b60a2492652dd82f6124c2e0524da36217043a6523981b2130a1aec4e7077a0d7249dc849114a4932010c93b0041193e32785729277475c49d5227891610da49dc93b004145e614a86b09ebf139c3734f2f852a3fca596c6652a95270e5d98bc7179a104ca1f45478aa248e42a3493b965a5514a3f8f2f17862edc2cf8bbd176624ec4e181751776257caf44f2f9e5e45e49138bcd0826270c7af52278aa2489a8bccbb11756167c209941713862ea2797cbed178e2e941b2849f0aa241fc5ea95a72116151a596d545121e51fc596818322f2475c79751798dbe5112596c90f23ca2cb259ac4a32ab52cb659a9545121e0c348bc8b69169e2e042cf92c923ae2cb2964c365093e154492ad08b21ed45e659a9545121e51fc8eb830d22f22d545a4859f0826505c4e18b4ca2f30c3492a8413099a45e4b0a8b33165e50b4b0a830d107e20e4455884920fe2c942a2924ca4ab0c349bd8b27162a2dbc37e82b124aa41fc5ab52558aa20d9426588350b4a4ba4b0888ab2c15494e41d882721ed493637d85a529392cd6aa2890f166a479617d9382966b51fc59a950aa3af15acab251518b4a510259ec665094e417259ad47f127602340ba817f166a45449888e4313861c1c02d855f06fa4d5cae68032966b4dec1868b35161e2d1459c95e9099a1bf4158946b1679270e38393111386390a43fc84d10fd45e620984cd263e5854599504d8946127c6454ffd80aa065279cc35f21ed3cbeaea952120a20074018839b0c253cb6981860e9387016c923956903ed0b7e16f830492bf20fca7d495d908a21d249dd5d52982184402d915a9263199437e8736921f19f401048f78de255bc9ac88a691e30c8cabd467d8b2648a2116c48b086905e61b28546812b08ac3244021a8fe551404a817900422edc5e38beb126e24ec2a9822d064657c44788b9111ee40845f48895112e128c3b1884d25da174a116c22d17d90ad6aa49293213908b62a9893b126e2f9c1168b91056a2f94988835f071e0df4ae7958b060a0c44810888f111a209481484f921ce132433e8bd4856b1bc433985e514ea1c84103824b912a218c3104021921e55140bc82b517a21334601947f1782104c58483232b32008441e8c07103a2194251930708962ff4125870d25ba40ca487c179056a300ca3f8bc1082655145e8895312ae0254605924d0b3e50b47969417107a05d40bd817f17fa20742f793111c8630841af838f06fa4c0ca11844703924ef479c95dd2a5d0ad6a3f81792a8a025415a95f112ba24c426685531256104cacc883b10722244413884921ee0d7c48795a30946495436d924e9257154c266892b171623c437b81750e42223c41c929f08225672498c32312622ecc49688f1082605d447b8bcf0946257c2a68bc50e1e46c419f9205050616ec89c84372001257e9e184112b5925765e6894d12922ef4266855311e205d447b8c01094656d45ed870f240a166c2e994110ae9249e24a859b0ba51fde2f7945e86db19843a342b5a8fe02540bc954513863cbc2a982b506da104caf68c090946558c5f0945117fe0f1438985ef0c6e522414686a528c2121c2b08ffc86db154c5e18bbf0b3e4fe215ac553099a08b449384132a12256c4ac895d12be2e7479686f702ea5804a11883b06be0db41b088270fee13ec15a879185661e4409349278aa624ac4938b8b17863cb42cf81752592580487b883f06be22ac98894ef17753cbeaa28931176624b45e984130b3e3d7c9888f2d071e0df40ba958b2b9e48c4182883f062222ac84d49c3979a25344a48bbd180a56f426685531386300425185d32aa621245fc88250bde493a4e1c5531e5a54240ba9601107620e4413884924a643da47bc32311ed0086191809528fe551448788ef06be0e3c1be80212b9e5694aac830528ba05d40bd806900da) (ReplayFast.packedGroup 6 0x219e48a891106220c7c84680dd114a419c40c8b4303260dac049844c859704445bf8b8705962db4266859f10ce05d4af4883b107a20fc43288ab24ea2df449b9555163924de15886fd10c1219ea318307163a0c4415886fd257e4232165c111122a060c2c9830706164144a908311145e0b2c3c8c1830616076401883070642164c91184e50b621634ae4906708690b2ea9c941084a34d4c00a82cb056e1b6415786e50222219c186811118062e6c2ef86fd04a22fac266859f10c220ec2b98413206a2f02128c1111806177c0c185930b1a103c81a825117810b2e9a98111002a24dca5e811110ce177c165926d145e0c34a31817524da08ac5f595e9107a219432494bb0e2a553a165c11110ce0c342ef811100422e6c5f586fd099a167c83b81752bd21e44208883b107a20fc188886110ca22ac18282cb059a49d439b822b145e2ff4330924908262f0481a86d51bae381c29a9320a0ef167c2ef830706160c44115908d2492078cabf88a50826301c3308825178252dc9dc949d175d24de433830d03060c2c51783070622548482885932b8624dc0c8812113e2064c5ef93ad228524de0c1830b03b20c1c190859320ce572421090370b19219e1868c0a902b12d423444118b3e57a4875908c83c7199449888670c9100560f18015004223c40ba8183102a57c42a9893716ca2c5c37b91dd20ee10445ac49378aa624dc38792050b3641dc37b91db861a2e4a83bc55306c62c6a49bc9371896501461f49378dee2c6c8ee892b861a2f5a40ac021002a090e5a5830d1791078e00a81c182220084084cb75061a2fd200ac0152bce1c3c08488150aa6090c19188f1240a07048d8808d02ea05ec2cd85bb1256078c94f88f3a8b220ea0f1c66116d223cc58a85df20da1bdc5b591370e42223c44a91c503fe1d8c0f195690d5e1ac407987c49257154c5808af720ee4a7a121c3230212205400a95e70e1e48140e091b10b3616ec18688f102f605d404685530486133494f925310760dac4488827125613ec090833f0a020a0c051872101ba1bdc48f42438cc224dc5f3906d04862fa240ac0150212044440a8b0916fe177caf38b6d0e1e23c490281750b364a7c41d884f2552299a40ac109002a0c8c8ed84cd02221c3c4789205236205d42cd8575107620f442788650cc20c3440a8c02a3b70444af3902f861a2faa49ac68726621af48c486ba91d7215c9cc488ba9e6223a1b1d1db253d09461b5825129321932084c0152bce1c3c9a988f106464814046817502f61d242cd85bb03820d8c5888b4f11da23ac4748afd16921bdc2ef906d16a2429c38f94212062223c02381e3242a0424209888a86c719841868363179a090e121887710a607fc40ad2d5048e55a21b1c92d20da2f3a179d02f0e4508261348208802b57c4478818305e64aac2a9801506c620541868b5c902b177ca9484cd08320c3458944198dee53da1b1c55311e2060c0ba86f523ba541c26586f50bbe53dc1868b14802b154caf888f1030605d419195af002a2f6c5ea85df099a48b4084c83903fe220c2ba82af0b360c143a6822b0cc2192200ac55323ba2f9c5c885df0996154c191893512724084447882503fe220c51984f9055e0acc084836b06c60dc4182801504562054324864d08f21062955c2f32be223c40c1817502221e4495594a1861a2d82955c4cb10b321642ef94fe90b30c34ac6885916391e465ef8beb12aa25446018b9b277a132c2ce90f90bbe1c0c9298ec910760d8c1b8813d104e21843c88a3285e757c4478818302ea4d4c95582f2a7870bd462252aba55652842ef830d16922c4426990f910b3216441d42f3978e2f14269859d0dea153487c8ec9107604ec44882f32c314d4e08895e4a5f70c345e845038a064082972c1e723894aae1868b46a38b1c74817d02f25a9435620991c4a0e70dac1b48c7a9eb708ac3264f2789a63b26a6985749d5343544284e6b8622310a622c2b72a464aaa621c6fb09a616b4948873a971f4f14a9385c096bf02a42804b3f8b26060c2129558965707aca8e485985621c0c430480d82ea0642088d07f02211cf62a8935285d7203442c411185d64f0c010811103de55b439e91e716360bec19e83110e762294412883916560c345b88b59203e104ca458b3a96572f5c5f890f9203e05d42098bb90b320644090813514662f2258dd4e717c51cf69e1955b0dba51120f7cb77061a2fda088c2eb2786008493085bf2b46522c595859f02220bec19e83111886229441288390e7a0c3459f8b5d16321bec26982b1110617745bc870725f61ca45a7854303dd1cf65ed8bbd1636165c5e6854503df0dac87b411185d62cac2cf82fb067a0d04190873d061a2d7c0f581ef058a3c9c764813302223bcc0ce914b017639ac75480fb015d2d7e17d859f2bd51cf617d833d0622167c1758b8f0e76229441c81ff0e7a2d7c57f92e515f52d7e0f3824714de104c8e9473d8b3e0bec19e831105d62e3c39d88a510a61cf420f81f90e4e3d6c383841317762bec8818a6e965754142ef8b2b061a2d8c5a28b1f09a6104c158870320e6407a595c5df17c22c2c5e18413203e20ec41e884f10ca193412392991e620d7ca9d8bd296372f6c87c81752112565a39ec2fb067a0c442cf85df05d657bc186873d16be2c6c62286fb09a60ac495f473d85f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac4ad786d1206a56bc2ef9069099a398a368c5df178e2f5426586d1206a20acae743858a9a0e145b14b6d96da421c0e04b6d8382165c2ef810f056e0abc372811116ba39f458e8b6116da1c0c26988611076394cac64e7d8222043c15782b70bbe07043728b5d061a39f276ac32311e2481496e87489cfb165c5cd8bdf0e062fac581c4d310c220ec5814e5382ea42225aec18311e2556a59bc7130dce17e472948678f224a6242cc183060d0e962d68dd6833743a428f410f90b2043c433854d0aa6066c1868b5d210e2d3a0cdc85910ce154c08783a50bbe066c3789137061a0e148438a5894c71c4c73e43858b3e1ccc2ab854d0ade2d1c2df8b252aae04d41c2835f22a60dec59b843902ea104c8e282c51da9219e08783a510b23cdc433830d0b3e1bc43908dd70d9644dc53148679e6e043c1d2885910ce1bb47ff84dd20a2540a7ffc30d17020d8c5ae4f37821e0e9442c85df03361bc489b8f37061a421c52c84cd0832294c18e871727853cde2ef86f1226e0c3452d84d3083257fc5294ec99bae1c820cdc867210e219c2cb86ed021e0e9442c81350322065c0ba830d033649245b1419b86460cfc182903504fa4a9c00e823e821f2164087854d0aa6066c5ed8b57a10e2f320cdc3a50336167c42c86f10e66043c2a6855316ae044462290871c8b47745384c458a9a150c2b792b12b7655842df8597026a0e141bd838d032e2ed421c925d08263cdc7ff419b90b2043c1d2856f0222219c843854d0a8656ecab08be1026a0e14ac8410f874a2164087819b188a167c8438bcd2126381e2668dd7911e223441c9029241e15d2622c859074a043c0cd8867188a30120cdc56f17b656ac1b18c052126066c4478bcd1072165c581c135101a43e20cdc4d32126223c44b88251072495c42684fb21f20dc42ea8107024e39148a3410f874a15bc42c80210336043c57f8b571bae52bc2cf93f915f62c1c04b94eb1605043e2ef859d09a61bd41b18b0b0e3a223c446875d1072220c81487a721f2043c8c7909a9baf219c5858c458dda137482843638dea0d8a45ed03515f5066e1d288590336421c45e86f125ca10563788414917b165c09a819102ea421c2b788bd063a49b417a95f1188a28bcad48be10dde0ba4269813b1d9122f6ad78dd7082b469c53790d514e50d8e703904e83370e9442c88670de2167c9728363033629aa1b1d46306c629c20cdc59f27f21bc48ee8a71118222f4a7894af082a066c39051dd8bbe52d20cdc88f111a225c42988392052213499595e9213617542e9819b062612b607884aca0d32f1486a8bb29c0f05d48ee4b5795fe421c57e48a18ed20c44183836382ea0d8a3b4c6f111410e961d290870ed123ae47586048ed30e943c8950710b20e9443387690de21e445ab4b7f84da03cc3e744f38e42223c412836b09e613fa3b4c79117ce177c58086f1296a29d21d2c85902220e9494c876916fe376ea8386f116ad2dfe0888859074a4a643b48b7f1b0a35442ef86f5226e2b6a5bfc11110b20e9494c87692be24854a838b578bbe44dc1868a5c8ed356dc3b495a917da2f9c2ef8b01234e2edca3e90932936225c21f889c8ed32f9c58083232be20c145c8822b2042223c42981ff2ad219843a4870d2bba2f921d2c859002a219c83485bf074a1da49368a2f2a9e1c54a838b7f061a44fca0e8b668ed3541c5bf85df061a2d2458a8b570d93132c20c43a596fe56a45f383a524da28bcaa78715283a2f921d2cbe716fe1bc45c892f724fa1da4ad3867b29de0c443308be5060a28bc1d290351c0e0b446ed43a597ce177c5e38bd509962edcae7836b10464ba431a882f074a1b2297bcbc717aa0c1c18895a713e22294090882503221664ae7506990b2219c0c18307061641a497b830d168d4bde00a955b0622132418692f716ba4cc6a3790e6a5ef060ca3186f10bbe1064a7e5069830608ac0889069256315349de8bc4a0d30c442c986f12b2e1c84447888d03fe40a48e9909b081e166c2c54b7f8a9a154c6874b478a9a154c5a3495fa5ee223242cc1c1210e41a42b7811110b257c49369463145e05d4aa787152556167c4af8b7f107e571a5bfc8ab061a2dfca778b7c92bf167c6018bdf17fa257c87c4859a0d2070408892b126a605d442c8bdf188643e4188883d060a21941159330a6a7167c183830b062208acae888a5114e07fc998830d16fe2c745b085df09a624da998cc030bbe4cc2958d06903820444958817526a605d442cd4a10ade134c42c535398062f7c60585df21f20c8c41e830510ca08ac998c64d0826469c5e052b1a09e4aaea588c0aa0d304449558791205d4146191870f20d246c23c8d5c303064144a90830b145e1e42955c1c102224a64817d02f16d94a660c183070dda137c9a3955b0e864ac2924c54d2809485637a86f71879471694c841310a220dc2bb514386be555a433c1c1002a219ca8285532286534417951438aa60c34a8a82f2a0ef2dbc26690679616106458f4dd7861a079cad791c494d329fc1868a6890cf0054165cb5504a30c345e941c1838204449a9801504a22e1c5848b7f0bbe0b2c37286d90dbe1b8c15b8b1d10ce2db426689371076538420990351685219e0888b7f122a2e1c0c185932ab648942c6859b2a8616c4207941716fa219c8378309051228bc31d90352909) (ReplayFast.packedGroup 6 0x4fa62c984ed03024fa49fcc22d0b194fa62c990510b1210d40c09044a7bf043ca718d24a78705f42c453bb95b22a8cb0b8ab2a4b71bac8d1925aa773303c2a98c1ca4b74ee400a925b00aa4b929dcc055015a0e6c05085f30c22096c9375399953e57b4549526fa4de1b0a9a9c71526574ac437352f7807201ca975c717284d4ba62a98b22a5cb17c432e91070c214ac615c92b0a097015482552e3966215445a950f1820a43c296ec0c701921aa2961c4e520a14ac615d8032a54f121425f52998d521b0294ac00b11894a461468212a4df12fc24386bca42b127c2ec520f8b4a353a8edc39b0be618428e2ca130b3a27ea8c7c9e70a8a27ea8c5c71709d20aec37350e98b3e2a22283c59709c600cc0988506a0df41bc2a995e0a1431c5c85050d5815a4b8a844c14f05d141deaec8c38a0df331c2a88d44a0d31be462f400180ca0002833c18d0e611f963f288a6822b045408b86e691431bc4450501ba0362fb2828c5930b0d406e5d88bc317a656a49644fff8142064a79bc4ed0b113b5630d87e89d932efc24f8bac9cfb129caaf8c729cc7134c2bc4e53a7be19ea2bbc17505fe15dc2cd945c9c8b406c6bd4d4d8cfa51fc6a64ddb863e462a6a6c2370be2197432c848d28d210ca622c17b06112e0605082a504c12dc6332905c96df44dc55f4b6d891e102a5b4c7130c652d762ef9324969f1bc437b8c6a967f0c344714b1984562c6258fc1830b192c66207864c96270d2c1e74b0f8bbe191a581c41319c129fe26684cb1a9924ae2658ac4923343dc56949078cca4a54849450386d6140a482c66327f524064299446917b0c345e1419b8df6066c39b48a18df61bf4623488b94f6219e1868a648f232c94364c30d17451a3e37d85ad09a64a4439b4645866a05ec183450386d231f2088c36b022113ce199868f0e91070626592ea82230da4639410f899a134c68c4021866655dc18240158042043c00a8b71061a2fc200ac1c1210e008427982af0222043c00a81ef0a06105458d82430b3e13343c845038042044408784150042043c088801509e607bc0e092230b36164c96186f10e421b942c981830b1a2234814873b06220c24837819301a6140a0e0c02109e61b7c15786e50222043c5ae88671daa165c0e08b1b03de1b2437891e70e42134c447888d107207fc44190290c8a407a433c10f004213cc3728b5d02221b7c76a81ef23ce0e1458d82af04861b2426587918de21c84a06888f111a07fc44190290c8b191431f926e89e713cc843802109e6219c088810f0f221534364479196361b2437a83630b3a134c76481ee8da3476c58b46c992562d62279c4f30f220054088810f004207bc20a8b1b0b3e1bc4450824289e7043c01084f3022200541c281ef23ce2c6c36486f117922f5c2658ec88d931bc4186872116962d642658dd689e700840878111070a00540c18593060e0c440f786f109e60c349f48b5889e72f24ac98bd6882b154c12143858aa6153468841118042043c08881088383150c909410f821e07042cb922083830e140e084150aa652aa20ac10f056e07041c2801518ce1054364830d16d22e044848905169e2c64266859f08321c842f085e3111e22344128839205243dc27d95e921360dc409184f28d93043c1c281c1002a105437285932ab64b0c37292250b36060c2c9858d056e319c1868b81120e1c84446902921360c4418481930a072cfc9d64415821e0adc0e08385002a319c157894b128e30145e6841517ce56f426693bb111e223441288391106495c81484fb2bd217842f183712136041c279c1a52c1110560878385179a070400a82b71292253437281830b26163459f8bbd11164eea1c2c385210e1b245b685df002a10542a9830d16aa1bc489b8a58882b0054364841516da177c08782b70db20abc18685031232177c3789137083229642668b4909e640d459c46c9870a421c5b680150d92154c3688afc8d93005420a8b6d021e0adc36c82af0d922c045858afd29e2104c45e46c98bbe1b2437892e514ea29c4266888312011b265ce86f723ba29fa20ac385210e060c2c9810f0dca16341c292230b62166c96195e716da1b7c36484150a86155c2a9936f167e06440c98435290a04cc1a6853d24ba055420294fa95ff41ac1a04415856e0c3420a89198bbe2c7c37894fc882b060c2c986e50b1a103c15786f70e4210545aa891909e62cfc5a246c98306164c08786e50b1a103c1c292230b36579c5b682b70d922c2c57e8af7082a5152364c3852bce2db436485530da32f4c3788e448d93043c1c295e716da0adc3648b9d0de24b9453546c9821e2db40c18593070a579c372858d081e1bdc8ee947d14fd1056447888d03fe40a48e9951b21350e165b6810f056e1b7c15786e516ba3b5420a86c9061a1b441c285df15fe1bc489b8b031626469c2698b0f10c2104c41d901e960710642698a5a95ff2d8c26990668da3376c5b746c9882a043c36f86e516ba3b545b685df056e0c345a385030de244dc5298a5b0d922962281d07716a9105608786df0dca2d7476a8b6d0bbe0adc15781112b5e56a420a8b0115fe2bdc62284d30a05105608786e516ba1b7c76a95a90da20adc5b695af0bbe0abc0888e53188a4b9420a85972b5e2c0c5f04e53ab5e56dc9728a748da3043c3728b5d16da0adc36c82af0222)) (q (ReplayFast.packedGroup 6 0x25fc38a8a30922324442b649a384f6174c2ea847301e2067c862491180da019c47f88a51156209442684f92a2e174a47fc6ef00da01ac034873b0e6e0c44330863527b61c622b2c0c30aca4db247dd1c50b4a167c4f445658e0a475c0b7c00b0a51034e061806d00d601a4005816f26da1c14385870701a614a42b288ff0b4a23ec51c88df040e54e477348ff8da627ec2cf938b13d123ee036806b0b4a146c2898a3911be081c7bd4529931e16944d7416f8a52002c4d4806900ce159c09a816e8a53030c00589a911b614a44fb88fb0ace01b40358067002e008c204838b144607ec0f58f410a2a3d1247dc8db001626a406180d501a201b403380170046159c17a840912fe0e2c1038a2303f628c40f5870d0b8e12fc7b345298ace01b40348067002e008c204838b144607ec0f58ee2897f292c2d289f681a725b42d2898481871c2429480c312a61c2438786df0dba0354068802515aa15648c0928f0b8a0c34aad8910818714a438787130dbe1b7406a80d1004a281400580c3133e15648c0928f0b8a0c34aad88fe818714a4389870f140a1b7406185970aba1412061c00b0e1e23ec38b89630e2603540619561097e2cfc0058989135e22c406a80d300d6019c02e824124021a9c4d1866b094640acaa58e531f0e3a1418a8313043e03ac2d487ceaac30d7c00583910ea6266a47dc70f01aa03442ac9181251e171492f835f07161d4c36f86dd01aa009418688fb2ab7060c58f830b046e10d2502c0d501a2250c2ae928f0b8a497c1af93d9127f0e2c3a9893e9317154c263452981aa1c3c0688529251e1714471c6d326b514a638485290ac22b52294c5290ac24f62294c717001614a42b089628a531bbc2a18721111e002c384870f0e260ac450288e30a52556c2b089a313160bf4266959d1335556e0058561132914a62949222940b002c2b0899e91c71bbc2a18721111a40a444781ff001614a418685610e1e1c4c06a80d30d561a9c36d86df135e238ca20922324ea47642cf8a04aab3077451d55558e1e01b403484e50b661502aa1c6b125274a4c38f553b80da01ac7b7851b1ee154e62888ee4aa530adc8fd552790a607fc51d956903ba08ac12f5523854e1af2a90d0932466223a9e2c323278950e62ee88a5114e22a442988550ec650e2a8ed1d9046e5462a8dc66b0de64c1c2f286492a92552c23b8621038608260798208aa2f0d7c24a8406aa2b0e2c98855078a1e18e42a289e2aa0b18b494847c98df21f22167c0ad059d2c7e2c98b1e8137039404d41818b26060292fc58f24bd1d6603087589cc301847305175807e45d2999c7072665540e0ce947ca9ff0f9401e8072a9fb01c4002820ca9f70f142b0840aa9ef0a9414f80dca9e30c8c19f82a511e153ae429860a8d3b1c3434e8748a9cf24d485552178cc21aba346c68d242d538e195832901b9443688686baa9c3154c2ab8c88a9a7095418454d18b3e4232a5ed26d063a095419f540181425002a5dc0d701b21a92a5bc08b0122119aa5ac08d01221632975d2b125d5052e1e48689291103d6ac58033025a05fc274814a815f03d405754af8be60e0c30751dba3b61852a4dc62b0dcd51a63398bcaa8b3120425f54558e2a18da995c71509c64caaa1fc5f503e61842a13c1170329483e2cf920ea77734dc3398d3ca5cb00cc0bf959a9ebf1c5c7af52dd9eca3a2410e8f8aa5330c040c74dd78b3e375a92dc5532795473633f8658a2df1c4ca135077811a023c18550678122526a80dc1b7060d3ea624285c69e6f0c44182418183023cda73fcb692b8930868a2858a960709f4141865894c70c4481548038be21844a4e92e485fb1bac8d182fc8a73010c8b742fd8dd60bf439841cd8dc60734a1f43a7805a473217ec5931006077483386eb074e4b5c6a681f5054e07cc9be8261067e0c44880831d05fa0c040c78161024204b40ab81650a72320483795d314c641dc56a86fd056200cc16385f309ce1f5c37390290e2651648464a638de2496c15882c7295e1f5a29cd067054e098417e831d100607cc0fa8d4d25ae16642c981dd0dd614e4a2a924724de1af406192dd00664c44531835f06a21bbc390901b111e1f6441282c7056251a229cd067054e098417e83110b2635342cc8803184207cc0fa92d70dd652c456a80330be6491c361860f0d7a1b9c24a834b1e921bbc29c93bb253239fc4558b03109a54c27c0c21f1f5d2c0e6a78b031acd39fe7c08e7f043e3ea2a58c6f121262234a57d02929221ce2a55c30d2ba50e9e00a85f10b32164c40183a7220e527602d860ea9370d340195499887217cc1a68612a8ab51546a24803a0ce51bc3d7d1fd0029002613d87350baa174c0cf80f103761eb43d487af0f2e200c03081430012203a401ceff10063922a3ec10502850e9e2f886590cba1a0c1d38432a8df0a9c132546998a643dc61d5459a832167c39c86731af951566d78cc71a1a585c6c553bb95824eec576544786b210ca9dcc5972a2d4a6639d90e70b3e353a92dc5572771419e92d90671a9a029c05080ad2622022c30786150dc617cc2fa825904b60c2c0bf9298a0d31cec8469068a0cf1bac00a85f10c26014c0fb906720a550769b7928ea8230a2c1095405ab8216329fdc28f0d51000e79f8e891f623c2c0018f8aa533411401984bf01a64a620a5c14b023d) (q (ReplayFast.packedGroup 6 0x4e244fb875b124625b2004c0d501a2171c036806900ce23ec4f4936d099a4e244fb8ff709f61bc48478823104a11d481488490e76002433d45178aca3dc226bc6df0dba060c8ef922486c7164c0c191fe859b159c56a42b3820a135c28f40d3881e195a061c91f0a2e035406180d106c6171c16682b301a61c6c3778719128615b41ea87670e9e1c84446902911fe071e3908897109a2234417888f1072209402e89fb13ce284c46f8a330996262c80f90f90ba6049420c851f0a3a03c40ce834708ea14840e382050f3d250e03480670eb61d3c491c2f502e11d3e4c2896b0e9e25b23adc0671d0e01ac7c488991f9a1da47ef83371f02237a38cc0d501a2171c36e89230e86035406885c70e361bbc035806900ce41e40058721012e1da44ca888f111a225c13d831109a6492441c882f109a186c77b901f0a3e14742e9871912c6185c168875b1cb5248e4fd89230ace24fe005898e924701b40358f891fee257c4f7871512da22643b4491f8186034c36e85430c7223462cb921285a7159c169489980d601a47c482d11e111e6632984348a2f035406180d106c6171c28b4767863a186a3a7c71b0e32185c37787210c4b132c447888d112e2094814882f109a20d482b909b0cf614742e985d50686067c23e80f103761e641d9461b80d601a49ed436381861b4c36f80d501a20d8c2e0904f0afa1cc22d3c06d00ce39e430e8e8c8a4301ac0338a051cb50d8e38682cd01a6030c37786d30dbe561c0ba85170a421cc42cb8639139e0d8c4e4452180da019c2a98721111e223444b8825107220bc426929f0ba627a450084950996415c84a835f080e2652166c2b301a6030c16685210b4e1c342ce859b0c36145c500461b8dde1c442a68721112a218c447851b0b3a06ac2cd861b00161b743128995139e1d0e2cb813528b51896191874d0cc21c4438686ef241a163c9bb86248c3720942a68a330e86002c36e806d00d64e9c30d8207167e3dea30dd22511a1169e388870d0dde27bc4b682b10c361c844478895111a209443187e10b4e1d3c4e4410d821a041427d474f801625b44f781ab0b364dc416a83110e9a1984312862108f61b2c1a484fb07624124a3e45a78016263c2d395568c37002c4c7806d00ce150c31c84090b4f002c4c7835f07161d4c4f64521818614822d1c06900ce279c72c8a32859b030c166852191f6166c28b42d3826a28b2166c2b301a6030c377870d0e220b344b682b126e21d9c16c42cd8e221c3439982b301a61bbc2a685a70b3a168c169897914020ac46dc8899111a1f8416c852109960b344eb452184ee20bc00585210fd20d241d988050fde0c62169c59d01a615342cd82b30dde0b4c390888d0fc220bc290874f05620b6430d84188e9f1c443a1c9730a2f1b7491242d38b3a1c44386806d00d601a426585171dca0b4c166937685a701b4034806b1dca1c444b9820711a10b36369938a8567030c49982b31462034c2cd854d0dde1c8444a888d10c61f841668ec10e22247c38689430dde0b6416986cd06221d343308620859b1bbc38689430e22247c2cd851b1d0a1534390889510c60c8c3a686610c490ace51880d3018624cc2a686ef00da01ac76082b31ef64f646dc8567111a24b441784cb0a390ace06180d314623b04388891f0e1a250c499854d0dde01ac0338721111a1f84417874f0a3e0acc72d873f0e86397c72b8619059a1fa23a7c6cf0a320b62159c6ef01a6030c499854d14621c344a18711123e4e744918721111a20bc1d788af00ba147c09e874f056624b23a7c0c31266034c2a68a310e1a250c76080d501a201ac2b38f890b82497c1af893e85671534447888d112e209442690570baa00f407480730ed61d3c15985e90fd13b06388891f0e1a250c742c207117d28c606980c31266153406a80d10b8e256c2d28a3100d601b47be80691dfe1da47e182d105ea247a518c0c31266256c2d280d501a2171c069854d00d63e34377895f12861c5448f891109961464518892c9c9b198404b4a3180d23c242b393d892bf187404b49118ed20b444af8db88acb01a41688ef281a7030c069895312664db438285a512b5034e06180d501a2034c48888e30b811016090816a81a7030c0698565080a1c444bf870d146227dca8389e300da01ac0348e4d1ef63b942b6813f07aa2cfc7b74e59824205a259fc06d00ce01ac72c81651d823c7451cc125144703a4502c1bb21be01ca488c565018627dc488840500d601a428d8eeb0e1a28c43888e4d12fd24460698565080a1c444bf870d1462030c4fb89e30996541c377806b122220c428f851d140a3e24168861d1fbe1d0480a4a058186034c2b289f72a0e10142b683d50e2225fc4f184cb0dde1c3451889111062147c09f851d10920ac42e985d501e228144118a231daa1bbc0358ec302ca1fa419e86190e823e3a511c06b00ce04940dd87ad11b61dbc10380731cb5281607884cb00d6019c27c81bb0f5a236c3b78207135353fc72d49118562132c45c806d00d601a4033805d104a28cc092812311b6081c7be8e5b1dd23c7c1d7813f110603a40dd85e9230d101606180d30aca27dc4f184cb2a0e035406885c7149612fc48884cb00da01ac03480671f123c247fb8a05114a22ac412884d106a13e42e989a906be12542024a058dde1cec39b82d10c3a) (ReplayFast.packedGroup 6 0xc6e3cd82d10fe20c6a78fc5f70cb13c76380952e9e23261487086bc9e1b179433192969e131bb48d14eff86b2160421d4115822a00ca77bc32306753bce92b922c9dd708cc1854ee98d2218c2773c69122993b9683d933329653b7625086b6872316541c885049dab4bac0194b05960a182a768c42927693b0e38785bd0e951dc60d8901a834f069c3b88e54834f069c10f821d1e95069e7a382211ed9068e0d181a71e193b060e491c69d7b137438bc717029e14f275ac59f0cf5244637a859d20b502be2cb8910809301240574ea9899a177c1b5860308263aa274fd057099641c2748c4d325a5192633286489d1b124c4f74e878bee4732742c5970a1539e633586f920b9397e33f91bc9cb71cbc0c84e59810e02147884e5783920b9c943475188fa1d42728c5152a053936070807496ff067c078878a967f1a7c35184930e952c5e33093bb0e923512531cf531f3a086c7b94a4b8b3e40a441b922f0e6d28e6a71874a9463007c03f4a1395c229f40f68a66940b07940f38bf494034a4c35b49fb93f62e4c0f28b1693f707ac0f38af693e3289448a81ed12ad01c601d807093df0a3c35249ed833a288a007c00f053101c6110807093d309dc40749e787de391a4ebc34708ea0eca4e9c11b02a51ff604380851d211dfe3fe877e939f013430781fa850b07441428210939312241a983d2935311fc23985d29347018403182d882870b640a1806122c9266e21491ca931f19bc2d48736930b0a3410b497f8b121634245834d1bb6566a4bcc14f02e125ce2ce85d483fb016c0fe496b8a9a4cc24afc6e10b1216341ad822c82870b5416c81a90285256e95f873a92a7122c21949438cca240496a493389420d9c496c6af25fe180a491c1ad123f11c48dd491189c6141247fd4070d06195a47dc471035a2dfa46fc863115123169ee90d3147522e63168408916b0bd419c461f8cca1bc42f290ed2056394caef888f112a06b40ff88630ec6187c032951a916703cc23887ce915f1994531833f0522552a44cd4490c8d20c602d90668f3f16cc961478d8a8a21acb0790568ecf1524a9047618c3a3f123adc853104a182c3a7c2c509f91c6637e876121191896a898306847708ec118801483ab075410a45a78356144ca3e45a388f64d22294c475068e0ec228bc0390f1912fe9cd91c11109100620080fd254d0d2632993c085df17c432c42cd8d021af20e3c6810cb107162c78e9e827f067c511413d81d601d2004c0d501a2171c004813d027e07144ad85431b72223481490e70b4a025c13d93d9115e225c426882f111e209437a806b00ce01742b3892d099628cc82b898b0ba6147c28e82b3033a03c423790db0eb21dbc48889a8838b071c0618009027a04fc0e282ef0692150c6dc800b0b4a025c33082cc85df071c0618009027a04fc0e2854301aa03442e38165097e169472682ee897f07141a4c2f513090bbe005806b00d2019c2d2809705de3ba478f8e5b05d23b0a177c06d00d218742d38f331dfe3b44174c0e9110a00e47d141c78186002409e813f0a8636e4446902900161bd406a80d10b8e01b403482b1038e169487380970cc20b3417482d10c3a3bfa174c06d00d601a47be8ee90c3214643f442cd8b4a1bd42a1806d00d6189416688c5133e18ec2f785db226e266a166c06d00d6159c46689d70c7617bc2ed913713a5071e0618009027a04fc0e28543001626bc0b2856700161bd49b280d501a2171c47d81c6838b150c6dc888d2052223c412800b01aa03442e382cd038a26bc2b385a2859b150c06a80d10b8e01ac166954f13090b366dc888d205201b403580690b4a439c04b8fc31ee20c44330895f05d218d44bc41c580d6169428b90e682df17dc8ec413f8186002409e8933116a27ec2a1805d027e424c04b8769112e21344d1413f8016263c4fd80d501a2171c47d86f10a86159c4e4922500da01ac03484c90dc21b9431b813f05ea0bba09fc9ef12da1c8420c888f0bba209492789ec827b04f438c89f6827b002406a80d10b8e030c0358069027a059409f936d02de1d6c4bf416f82ca04842a182cd14961d3c4f8876705a254ea09fc00902de12fa09ec00901aa03442e393a5001604f49b6856b0a5104f62a1806d00d601a4033805d149612fc45c895315aa159c4f181c50ece22e4005806d00d6019c02e82f512fe236c09f813d05a2396c51c8ec2827b04f415884cb13e204941a4476789961bec036806b00d2019c28f819b1c923ba477f883108fa187407488252372415a1a4c13f144639e472d813f0df60b44102820321ce4dac45280f108de220c1a490c8838b394475e8f1f1e663b7401c812303890b3616689e28eb70adc177474f8baa212441293a714651c66004936d02df15ac0b7456588fa0edc08281a9100a411c0a141c58a321bec2d285d51092211c4129029038a415c873834322ca46ba004cfa5026a00244fd81210186463c4f38a331056225c4fd8db920ea292a290c18328f5002609080d501a2171c0358069002e008c09a80090b4a4dcc9b695071f123c240058f3d01d2148444c8277116642fc7d78f6303ee090412d88871d6914862d2876913e2278a004c1350242035406885c70186272400485210aca41d425f400181d200022b2c5530de21c844479225104a527a290c0d501a2171c034806726da)))) (q (q (ReplayFast.packedGroup 6 0x3b403a5331a99e01fa77fc48b1dfd4c3e1108f64a5d7177431152df8b264f0a961c4d322314b062cc8462a57f1bac89a4147833a14540a35117810e445a953c51500714a5e02d83a0a52703849604fa380aa1bac376834d1f4505ce37486ed02e615142a68bd082e71bac37486ed0a8a15340b945138a2600e2917c14d0ee24b7a909c1671c3d477e7148f6d80aa3db28e6c7851cc2472e00883b0a38b3d4c7b9821d1cd947060b381a6a3733b8c7a382d11ea93c8676f93631e41468e2e28c2101b946663b885c8a31f1dc42e3518d9052215c30149d993b243da1efc3df07ae39ca8c3c0fb2303013c03f41fd873e00c40fe517589ba53a24e6c5530a9a2732503ce5b140d45ae25185d8a2cb132c2a484fa9137022c046889aa2474b5c83b80150dc641ea88cc413267215ca610c0cf019602440468c20a22f09cc3ac5105811602340c950df8dbe1b8c31850c9a30a196a85fc6e30c21423e047808d231941ee048808f0cb941e64048b7e9dd31c342fb8ee8a0e31324365957b1d09412ea879328a09311a4232835f081e0e8a81fc13524d1406e7fb82332b953fde01981892b353ebe2f8802f046e0afc8ec9177061612340c484329cb7023c04891769c570e5c9f04e278b6644a2706c36b2651379e6de8de71c69382e246915e9bf343f44394c3198622f426f4c3df07ca37a26f9c4230cad37a67d78e2e9bcf0f7c7174d1983925412618c36b17810f061e0853c962f03b40758e14835f04140a241739a5e07ac560412b8916124c32b4039962e06bc01c81730dd21bb4ae981dd09ee150c090812b02d601a436986d71e9630c47c793bd029a14dc24294f7067e097c13280f9251130c681f854302561ba40d786ed0816574a0b9c6eb0dd2154c5fa8a7d03ce2c2201cc1210a8604ac0b986eb05ea41c42a18121025605ac0b98b17207e00e21bbc33f0602098201cc4f71e96048439786eb0dda065c72d92690142029c93e8c31007236dc6d9916b074106be58b84f70a860484095816b02e61cbc37586ed024a37cc7a581971cb649f40d7837724d202840538c310a6a34641a583a09a331bac6fa8e271bce36dc12d81fb034238440e4914b043e3802618c0690a861bac36986d70a6e34646fa8de71b6e388c884825b03f603a4706833f1c2207241f08269207a38046188e2a9a331bac37683a1073200c41ea81fb1a320cdc7fb43778dd641c20d7c54302d6396c93e81af0e5e065c7a5817300d21b4c36b8e0b067e406c2a98f7b1bd214dc82483772232099c1418df92096102a824c6d50916124c32b80149bd314d46f4501b8db2095c1824e0b83ba49f42a186d30dae0cdc70585371bd23fde180825e9bd3154c6f48f8f1ef5382e19b81dd0daa0c8c180887d04be197400a4df99bce38047158db71c4603a41f0821d0ea137ce090854302560bd40b94de5889e4c3c3054d199b66379409f8df29863087c3a84b178a860484095816b00d205cc36986e90dda1b5c81f8b171a320bd47a58c2d1872053429b859b18620c4487f8323187530c63768a850dd630c40f586e918721b4c36c833f1bf21d2461d90ed061a223c588830510a608dc96a8c349a331bb45e2814f17192c5e2a18121025605ac81f80690daa1b4c36c86e90dda1b5c1648f4b162e2f145e8814d0a6e166c68c8e0b17a6394c3308307060a21f41428657264251a45e64e0b867e1bb43758bc914e21b4c2dd874929ee3fdc6fc4d198dda1ba45e8831121fe0c8c5e94b178a860484095816b0dd240fc376901b1a321b5c36985430a6e166c37486ed15821bac69781eb029a0ac47a5806902762c5c18887190646351258bc6d70da6150c29b86e90dda2b0416486d50db20cfc6fc8749060e0c1443e82850cae4c8458b8d37040e382a6fcc6eb09260a0ca7b912703f237e42e88de4a0370ac42a18121025605ac81f813b0aae1bdc38f888d0fc20b6416b8311058a0b240b9816b0e5e1b4c36b90490a6e406a824c33f040205ac7a58069036a412483c84850dd61ba4376840b222d41e637594f720e307e46ff50498daa1b4c31b503fa07e37bc2e68e3aa07f150c090812b02d605cc397853505ea406e93e950c876b03a4039412b825613dc6f78e2907fa174471a412b9bde04ac1da901582b6387a1dac5d1076a150c36986d70a7a14ec80a933b1b9238d46ee80e301fa4a9c082843d22e940561fb8e34876b1bac3768ab71a2207ac5e2412b9bde37fc2a186d30dae40541ea8e1f02b6377408295030f2a1e743fc90bb1012174471a83fd07ee38a4717853d068604ac1da50158dd601340fd81cb03f24cec8a782609fef079c57e4fdf8306518a7e6d4f7067d130622a80f9090213027e1c23724d9054636986d70b6a054429d4807900e180a7d7ce2900b63db2719c1bf041b09ac1064deda24201da6f4c5431bda37a42e685d11c653e8e22b83a09f1f0fbc7144f8d8bba530a7c4c1a928f93e0607694fe9efb16ec8cc4f7b8dd21bb4ae986eb25c607b49ea8d2e9edf1aec8828f450da61b5c81f80dd092214da7b6c6eb0dda228a7b3c0d9090a40fa7b1c6d30dae0f0429b848508153d2e36c90769e8b1b4c36b806900da14f27a0c4b30d7612442054f3d89761b0a1bbc72f224504ae37486ed09ee01141a183770256346455b8f338bba1bcc89b479b8e5e1b5c06794b50b81) (ReplayFast.packedGroup 6 0x25245d5879f179a469c5de849f002a513c5f3889d23e20c4418e8323172e301437e894d8b3e4daa4a4c01512922534a919201090e12ec6ed91f08f3f20d444e879f17e24c5ca2b479f913a25244a6879f111e42745fc94e72c091e7e38d889d0f3e28b45de479f904a20641ea849f06ca111c87b840f17ce1e7c17e4a2d913a469c5e6931728fe2fc244ec557106b41fc60147b38e0e512c9aa8e430ecf0a34957473da31a415a093c4cb0dea154c390898b111e223444b8825105e21348b290570a3e0acc2e98045033a049c0788e3e8157166c60286f101551c962069159081512b62a6854b0e5a300a055c0ab0a1e16fc6028947129612b4600872517561cf4601854d12d636e404b888d112e19bc3358671105e213441a8567179a132c3b3898b0f66174a41ac54d1b72225c42685d30a9a36e4446882f012e19c4335866f12d6251c4a584a3177a49945e684cb0ece262c3d9c51d16fe20248aa473d8e4a1cb68eb8baa8e4b12b460080ab180a429c601855f894e0bec2af88ab22a24bbc5fc455f8a962272256c0ab180a12b4a228c030a9a1c92256c0ab180a1b6c2af8bcd0a8a12b4601870717f2475c5d583ad2c123a7a256c5450d56251c4a5896b0ece36e404b898b06be223c44b827b033e183c412884d106a2fc4a3d85d3135212b22afcc050abe2eac2a5872524ce300a392cdb9012e225c330884d210a174a2afc50f0b7e163c36e8567145a497c3f3837b045a16340d885c70966123c20581610e5a300c2a68fce815730145ed80ab20fe300c72986612a46005224ed5232402198424a936881572f6c0558bf1093a300c6008c05129225342af8bf90cd6025c2a185570aa62eac5e68509071604bc09b921f0c1d157e24e8c030e26157c0f8c5ef26aa07c4318455f98020f14a36449d9802301424e8bf9288222ac42692090a86157c84b8baa893b1c2424e852720e912762f79355286e07c6146960e81572f6c60081f117f202ac5ab41db841e076a055cc010c0230144a4894d0e7a2eac24e84a3177a1c94a5d8e8d0926583c87193c105060054130825f015607ec018901a8e4b3004602873d175612742518bbd092a1ecc3928c03212600544478dcfa8f2495a3d9c3c50a86154c6019533286e53ec0ad8dce893b1c4c24e85430aa641d4601449da0b21c9460141f1980a510433594390bba39e49c988a5114e22a424e885310aa1d8c51d86030c421ac4023939d037e20043d9824d03e150e633594392881583e24986a4901b1334841857502422032b06c3c50e26137429b48938aaa224ab05c5dd1e3958261af83690c1e2fc2b02d093180952361b5918d291958061038f749eff081c7bf41fd80b607f2afad5f51b4e19cc6d655f58cca19ac6d155f39b5636c43318dae8d73121c35c55f18e2614f2af7c5e50ce61882af5c1a1033e1da2af2c5b525bd57860f281e717e557762f882fd070e183a9c9c5dd2882237c9c949018cca240499455d98cba195c14486a68b2b19ac49645058b2a1412922c21705160c123bfc2fb1ea50e762ee956c86e71374922850500b20e741a581570a79026643c88551e39010e02183730efe0262970c5db0d8a4b8432c55d1a83a1b844cd55cf8a9a36e2ae4d0dd0cb912fe75f8f1b1d363b8c7ae8f61088212fa839d07319160d9c66944998aae12642d49058ab8f538c761868cab8b1a6c3a355bdab7a2a6c55555c3805a00c4afa9235073d57065d392b3973e0dac5d04a9ba56656f41b28a9aab7b3abc95955bb8cca55a2adbc70d0e9556ae240843280a3064c0288190ab4f015c0298194a387470c29455a380be087c13590d086ab0d541e751318ac244c2aafc681236139f673e955f19d556760c193651fd2064aacbc4292321564e2ff941cab2308dc131558d89461aba996c8530fb24cb4302557b97c629d4580910317c91ca634087488e1715ac3858728aaef19fc0b7517d8d0a45f2ab6c36b0c0544ee2f7913aaac30c7445a555b8d8e13eaaa7c3c526a954ee5c184a3168554e62408455086d35ae2ce8d6aaa5f16946a45521aaf23622a85c1b12a15529636e86e505d95136a5285e52899546e153833a925b1774496551788265814748550f8cc61aba1d2c4d3074953fe2a188d0a9d305fc1858259031d533e11e9303232552ce7c5949f85a23c2aa4dc35f081e0b3aa3dc54929194c0678f825f0cc24c02a34d225163e1dc4ae0545b836e171aa24c2370cb95076214865ca82b030ca0e540788e206b440752b783924adc0fc937526214f8634f86a7091a197295ac4232379115e22b92b4a7b7031c10843d386960f2a076c03d07ca03b213ec27d07a528c607e8a30a7b311bc0ce83dd0a2a4f6400691cca7b30f740ce85151cc1455623783d722a90b9e2f8861280ef03fc03b4119857604641738306a787189ca4d53bb8e8e1b6c32b53a58e2a083c31950e588e609ec86d47bd843e04f203bc28321c9001e3de90cb10121dac1d9800700ed398673083b0a73b0f5c8bf46b98d721312038c0eb00e14e2e0d8934ca7131e7440483b6a6ef146c1db43d384aa0ab20d9c49107a5054e0d98152a67306a499c435180d60b9437383510236138c277537388da0d1420d5371868e0eca518c3f7146240e29b1c6ad28294d2603380fb01b94ce6043827321b54cce24387450b8d4a161a8928481db)) (q (ReplayFast.packedGroup 6 0x3c40ce806103920a1443d8211216643040638267051a185c9bb85d11ff23e6c7f0901708de021c35690e5053643641208245016a115c75b4117833a02741ff83f307fa072476b900b1fea041428a8117050a21ec1088f991f5a099c146808701de1e1423e9010822f0ff41ea83f31fea0ffc8058515013a3b5c728879d101214a4800813b009a019c05ec1c920ce0aec1a692bf03f605b4306838705c604643cc86e705de13b4a96409d87fa02740b08fca813b02749b99393271e0ffc1f980bd021717447fc40bd820606740788113057601340e4846f022e4ae472c87e6813b019c0e4883127264e3c164937307fe0fcc1fe83d5009a4da404680cd223e185c04e8ff5200211d43ac409d813a0204046816127264e3c164937307fe0fcc078810b1f890276066911f0c2e022c0469393271e0b249b983ff07e60ff41ea80bd0eb23fd404e82411f051d6605a8805208e051c8668f16816b0edc9b88515200d027605a8eb11fe23c5422090c30139042e0ce846f18021d640858f16a6ef4ddc7d34117822e4a040fd539382aa058477a538f90f642cc0b08338a6ef3eb46008fb0a6e705847945369a60607ea311c62322694d8e7668ed91dae3b4c763826d180144d602691348c4739dc1f993108c0f072402680672b2a572c18281fb005e17cc15b8f2d23750fb642b880b10c6181c1f6821d0c454d86412955a9e1b1bcc7865333a89212348ec533180a607ea992d0251ad215146a042719aae16946ce422f838609c411753178bfe08d432c52ed846e0982952c06b0066084c10884ed25011e662469291268213b49e14655891a1e6208cc091050a4ae438a92b10caa10e408c818909da047a932c08f2751491663b8ccf06d233c290ec0c501b2131290dc59f0b3a327290bc43f0c8d249e82f89272481478e1918304a37342748f195b0897f46e425f5211a3da196a904c1a103563b7a0e9c1d3248946ee9ed807e822b019c02581149617079c0f58b0aa31b04b40c747619faa1d847b9517588e64d8a8b6c0ff09894566afa95f2a0334064a1f9302a2ab08dc17751318bba4c921c8c3910dc2490a889c6f90b3e1cea87cc4a30d6d42962a99082a1471a448de509785ce02aa848c35f0c2542162f28f1ca0d30e1c173501b891a10ca80cc60f243e07d430a4f2da87e3cb27f7c0e122d93efe335958c9efb40a49524f3d8dc60aec7964ef38b361da275ec0c326dd3a363408e269ccf134c2d6851c98931bdc3788c48900f177c4034e4d91421c0c6364e478b3a127ca8b4137a41e362a097c12f026e00ca71fc6f92bdd36e63899130980b06dc9994c0388f64dda600c0f127b12fe637d94ca97e31bb48ba4b57805a2d5a49ac935215528b606b8a2c97cf11d49c74bdb887e4dca1aac6d506a91ae607f86b88e170be43854bcd84ae56825dec0fb26611e6e153825e8197032c3cd45a3806e39322aec55d1d790d2624683488a2314442d145098ab214225d5c58f24352e5e3878f7c8ffb020c3fe4b7fa13641a25abc01b27d124d69b08934945b0ca4976494b8b7253224a4cc910b4a32a24a3d0411c8e119244ec6570cba12449cb48358b0a542a417c05721211f9e10a82130592099c3ac473d8dba3fba396ce671f7d0d5636d86e306a919be14582168bd717742a4873c8abf0dac2a98ef28ab7132c90e42eb85d64062256c5dd2b9a51dcab643738ab60dcc852449d8b4a4daa159c703075a17741038622815702ac5ed84ad01562f6c1598c050b4a157c601849d0ed217ac5cb83151802025c3378671128e252c82c84ab101e0054120830e8bd7127460082b3180a157c60180ab17b6169404b86fb0e3a225c426866f0ce21da44a3894b059241642ea84ab2bd646ea2afc0ab17b60acc60285a5093a30042af872c85670acc8f28c0285671f9c15986d70bd642045de45eb893a300425185ea8b071b9436e92050b06413a3f3c0ab17b61bd42a68be70fce2ef438e8911111e125441c901f081e435400a47e7893a3004251894885670acc0558bdb0dea153424e8c010e3a225444b8763109a174c2cd85eb177a485c44e45eb893a30040558bdb0a9a1bd438e8897109a174c2cd88950ec65634330921085671f9c0558bdb0dea153424e8c0109462ef438e8591112e213415985d50b36147ea298586856702ac5ed854d093a300437a871d111e20942538bab0ace2f3482b84cb21460114446882f0956173c28f82b3033a42f22f4c5dd0bd217aa3f3c83501562f6c37a854d093a30043f38bbd09461c7444b884d0ba6166c908494981562f6c2a6891117cd1f9e41a80ab17b61bd42a6871d111e20e44a48bab0fce2f3426590a3024228b45f390f902ea444a516c8350b221cc436991d49293127460080ab17b6153437a84a7214e24442cd8be7113b1d1c3699080906b19840558bdb0dea127460083230f130cfc148954281572d5c0558553106902ae83f8c03113a02acaf38be7002a02b478493d3179902ae83f8c03180a1bc424e8c0121262234814898f112e2134055894712960054911824117ce167c75a85d30baa19c425595eb0eba1e2244ecbbd106a127460084a30e46225444b8763109a174c2cd889d180a167c9118be6913b1274600870f0e8e1984ac6479f85563cf224ec01523e21e7c5ed84ad002a0c741918b97180a1c0c2d2849c8f3f) (q (ReplayFast.packedGroup 6 0x14f40c586e5209d18a62a689108bd346942f446279e323d442e78f4e8c4748a40fc460d80da01a472745e98c4e278c059860d0186481431486230a8a17a44fb46278c1a02cc06192050c4e18a606a80d10ac205949c046278c4617a431c46238e6201ac0338017004646fc6dd8e05043a37ea306d5850165181e2cf880c8beb1cd416a45e99e8a1cc22f3c32323e117262be945c8b03541c82b45658b1e486228ac56f086513b637984ec89df198c05544ed8cc6550a274c0ad04c902ce061806d00d200242b0936f229101ce059807289371bdcaa1424b8bba092a237c5e70bd111b611e830a88af01647fe4435a44248ea1ffc6f50dee25b21dbc3b71d064e847fa43fd8de61bdc54643ed8dc61b7c3728637267a437a1efc40f203d0ede45683df1cf50d462ee83ec85cb199c24d86ae85c7165c28642bba42e1aba14dc5f503921842139d5c729c646c212ec55315f907462208872818357045e483651771027604e95fd0181051e3768c811c71030604e8bbd0681027604e801d219e0bd4060411f8aa64b8a085c59f1ae903065de833e813b059c0ad81610c5e18b4033807f0182031406483cb013a00b427491bb219e14ec958811f267e06242e2409d80fe03ec060933b013a019c01981d104ba18a43168659002902d6721839e813b019c02681c9257e027403f91bb0182031c064911f016a18a4085834b2562051c1e540bd9fd63fe41eb900a816b027402681c923764dec033804d03924afc04e91bb00fe0304063911f016a189c0fd810b05361c5405e8115856e468205ec067009a072495f809d237601fc06080c7223e02d431381fb02160a6c38a827307024ac4019811526a6051c08e80bd0ada05b214dc383265509ce172814f02360d4205ac1c9009a02748dd807f018e02d488f4269a39a003473041038b02122ca23409d813a040a133c7950ff20dd2122cd951aae35cc7488cf4835f36546b98d2d2bf633d20d1c6f518910526271850a828f3d7c76a41459b3e366c6cb931f1ae905063318aee82371b9c08cc4ed09d600ca08bc553157d027604e81c9021701340fd85ef139d040e0e494112572013430381f6817b440418340b5839239dc0fd409d87fa02d404e8f0507fa056c7e5409d809a07240fd8119051a4abc0e492910c4e185c315810b022e0f541f9809d016a040c237804d257e019c1be8387017a023c79e930323164a941a88eb91e063bbc9b880f310021de408d8e8f04b2012208dc03f251502f61c5837d0392046494886170216045c1ea83f3013a02d4081846f017a022c08d8eb91e063bbc7768e8f26e203cc01f82452746200208dc04d004e0a3495781c92522185c95f8e5702b6053c17293c309de15bc7c981411e463eac7d080f104e6046a0a0c0f304d23f2408dc08b01020234237806526e2200486c881121b62f9c2208ead034a3a4a05ec37d02320a3495781c92522189c085811707e602d4081804d257e019c79e9303017a046c9a940bda6060df494886270c2e0a34237806507aa3c0c7778eed23164a9405e808926e203cc1348edb21b2436c0cc81a3034a124c2e487451df104660858117016a0ffc1fe804d257e072403386c10232188c95c8213019a07ec385860d07160bbc981918b02923c2c7818eef1e1e3bb432186ad1b5a35942a48d3a8233042c08b83d507e602d408181c9218204641ff872b07e60ff4360804d03f618341c594891f3a3f547e786ad2649046686086170392084413390b308de01940ad8edf1e063be4044907926e1045e0e4804d022e0504142821101b607ec1a6811882830d340e4804d0c464ae410980db03f604661c382ef0869045e1a6804d00ce07248338091257e0a3495792b10f320e1c89a410b813a21ec17a93cd1cae0cf2081cf0102b63f1205ac09d07fe0fcc1fe83d5039202d4081828510f6084485990c1051a3cd430b8061021611bc08c8f3f0a2a0edc86c81411d8a3b1c08b8ecc82833e24795411988de1e743cb8809028e14541db410b9dae402c7ed90110a2a1592081c09d07fe0fcc1fe83d5009a4afc0e480670592040c76b900b1fea14540d781fb0f3a0df41c388090a52400404890671e7a04643cc8e7705de4ecc109410385920ffc1f983d503920134033810b0f764ae410994112522033406d81fb06fa0e1c1779303086a040c0a08ffb1f4e3e547eb847301e606a488b4141853605140a0851503523f8214dc46f00c21e743cb8809028e14542948f971f56045c7ec414780c23ec47cd8fe1022f03cc99c410b816a0ffc1ea8617021611bc08b879d10120edc28a8f3e822f188c31382c9013a0ffc02692bf0392019c86681fb022e06bc28a80bd1e2d045e05e8eba821702d41f98f34817b0df40469303023a4d4a05ac09d07fe0fcc1fe83d5009a4afc033811705360b2405e92b90c2e188c3138147110a1e74404810b0c2e023c23780b518060edc1a686530a2a4d4c77f9012828f3b64769846f028e14549c440bd87fe04ec04e80bd256e05b48808606817b0f541fe83f307fe045c14d82bb223e185c16480f1033a04ec04e804d00ce05b48809363020a22143ce8809017a02d47ca8fd71fe211b488b40b588de02d215dc3d507fa0fcc1ff811705360b24078819d027602740268067051609fc9b180bd0ba204148038ff91f363f8423a91168537) (ReplayFast.packedGroup 6 0x2a924d0c5931341393e05685990325249e0ee8e4e8c73417c49386390dc2121c26a45f58b3217d274dc71f21da1bdc60f4e938d261a5406e4e8f8d264d0c24491bc8d03134c8cd40c38d02557c39491410dbe1b6c06183069cf720ec8164e7596620c345d74e61861a2c9272ccb3f0e91395e428885d2ad139462cd95b69c9f0d7c94e4ddb98061d226ebc17b127d034678480d0996b16ec06e4c4983ca079c5d34c0f981e3124220843f1d4531267db84451d49303e7538fc708863ee25cbc03d14452e3e38785bb2b891df615b83310c8a21645c747539d5600dc070877c8a3f1d4c8258cb481a34794068449b861a2cba166d509174d034619180d1190a323416690ab190e2a547998ba0859b0344646832319160b348d895850cc20bd4607938509350b360688c810ada147c6458c6f097a128c80540d181a209ce191959526ba0aac153811f002a1ca416691410dbe20d4827411f972e09ca068c0d11902574caba85bb06463b0c8d893d52b2a0cfc141893f2692005408f81f9189207b478d8e551d363d540cf80371445034628f80d08c9f0c8cab992048a3f0c8c81a833d0db20cfc1828bcd0a02059471c45038b06147a068c4bd07320c8caca833d067e375c2b681652aea46c476195e70b3616ec330893f002a3124348818f02ea193c068850324a6329a068c0d10a425352068c0d1173d193e3278cb09baf3f847f5900b1e7e03c40cf81bb0f5a1eac3b787791f0214e4744933b1d6d193e6578c75193e128c266864f20b6104c3798cad0a0a32aa6abc2b1263531265e680f723c60ab436f80b282934dfc51d81eb2b810026004814898070024932411b8012046a08cc009023120be004882e825f00240974c018012406244ec00911392f9e0048f2c97530024ae44b378012533a57fc0092b852bbe0048b3695ab00248364a39801245f2139c00904e527de00490d693c700249424831801220c203bc00900ed273e0048fcc935f00249a9499f80123fda4cdc009243d265600491a293130024a14497f80123d9a4b6c009147102be00480ae92c70024ae5493f801253da488c00929c52416004897e8d1b002434648ff80124b9207ac00901e9236e004906691ab00246ed45078012141a467c0092561233600494809187002457f48bf8012562a45dc0092b3522c60049234915b0024981487380124472409c00925110a8600482a0901b002481e47f9801244e23f3c009224d1e76004906a81bb002406e4033801200ca271c00909c51e66004902680db1a0411b806c8eb3217c78e473d83fe217a036c06d0e8d160699492d506be07742c0472ba24a2a7a385c0d523b11b060ba923a8bd70dac2f5464390261aba31cc4290b22560c82f461b8d9655b2306d4f3245915060f59378850f002496b82a70d020a1c35f8731097212c422994e30a82195a143c00925961a0436986d5054e1ca43a381c711fe1afc0db8287222917d605682cf032a103ca9e45e9815a098a2c0d395059e13a407f93c680db464403681c6859b002434086bb059a4b2c9dd86572312150636d87288a4353cca2b45058e1a3d62268c0091336062492084290602572432d903d0972027c9d544cf846e5464a2444058a422c7a1acc3590602266a1ffc49322890d66214941d0cb617dc8b84333a4821b842c88429283a0c042c54171991a140c65840d580124372068cba9175a2e9cae084a31259030e41a865681670ccc34c874880db17f44a9406b82fe4632034c2330b3202b4034834f06b2119a034c00925ca00cc180942680cf00249d792250466046202ec691265d00961bf8504801724dc4534009801641fc9b6859b278a0022011c5e51209005e33095428017002c46d801700d2019c0b8800b002e01a4033816b026a019c03692950816125417a8024802f017400b800b00da019c20385670ac202cc1af8e7507fe03444478825119a1604467401780ba12542a185610166030c73a83ff2b0a005c19b874b0b36416a00bc00b002e125446d80230a860d0417a9295118602cc37b80c3240e416a011c495080a39d4011802580da019c94a88c3119a102437b855306be1c8482d888f0b3620949479057119d008e09a8fa4802f002c45f806b00ba002c0368067004a005c01184cf0816101c2b388cd01aa07ec27483a081ab150c06a882b112e1c8484e86ef26ae2352267c30d11751016a0a800881ab150c1af90570ac2233a068c06d00ce537c390406b8016236a02ed295001717a456a8f090bd201a4033800b0a1e541c2b695cf2796223c2658825080a13ea005c5e9127e3c242f4806d00d601a4005925b00ba258c17a861b1cea1cf492883111de626ba02ed3cb24b6002c03680692042017406180d10c1a150426484e5132a55d46eb89ae81a340844478839104a1bdc005859b20b60344aaa8995099a43dc40685730b3210fc4c440d181aa034475e83630b890176810888d0fc22254431888f104a1bdc9e5800b116201b4034805d274e429427d899509921b2c36784d1099e55544d785f50b36416c4c58769012e11cc0788313062a43943c290d907623bc22fac6f7001601b403580690a821c4c4cf82071e3a17d47b8462b892a416a1b6d38d2b1a166c1b645e98bd2164c315462f82ea413a315c5e90166030c06a80d10c561704902462b80da01a4033856102d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95420b50df890645b24a4d21b12913bee98492d49cd33bec86f4e6581fe46aa3f9cfcb1cda0f947de472d8e5a39943f98e68a2272acc2098ad8a1cb211441150dfa86a33127dac49f1a1135aeabc8d6b2a4139967da83d71cc9437614186a2a1b74fc466040998132563286bc5530aae322a0e2c4df038a0d342c650d181a22ec280cc4e9260a4e5486a81cb011e016c1a688fe971b088480c4b8b971a14845c550cf8d9613f23adc5930306257a30dc61b0eb5431e251958d22d64e3435b89a904de068486345498a921832862c4a5218917d684190f7024217d2866c08f0116098a753cea711193c762f286731e39430e2a98bb2a15700dc05d4cc98a9a332284ec5530a9a2f1283cc66525e541ce4568612838b137c9fc81c4a0db0d7c09082e2a0d723fc833c23312c5417e18680aa9e5f129c797504d89463332098c1390262266a825d39511b64352617cc331876444c617503d8cca241c9f6956f11f723ec3574cb5894e543a3e5c8090f9516f62de8cb4a04f03446474185804e0612197c32f2715052638d81489d4b1c4c7524067a5e2019a290c5530a41393637a8e4c9ccf1bec73350218df250e257fc02915fd37a61ea8de8916317cc4584f0f8bf64e924bfc0c912fd2d5e0178b569967034465945f38be63c3a80cc05f21a12416a5a89048aef0c0c2bb43738e120dca80bc5932b39401e07595a2a00319cca264ffd84de45d259bc08f166d3fee15f94e8953710f454d4aff803a2bfa7fcd1c114c5267eaca899e8ea309e43a84b199fe24b8a4bfc0cf12fd258eaca896280471bfc01142cf8bd22c641674ff79f7a3f141eb8fca9fe3155c9744fdb80b20e827ecc3350ee256da569c175030657ec5694fd7a36216ec4884fcd864639622fac35f0be93f1e3f288b69f6f138c3a14fada10647ac8a395e89f57420c6a34fa78cca2fe20bec0c502f93e9679184f50fed3e86140959e8ab31564b064a878dee2a1a7cdc55314e13e6619195b69f2f154c2a68c2c9f2b103c3254a7f94fe13e27c4c553179d30fe37a86f7187d3e0e3328d928f8f0f14a1f85ef0f8e3c8a7c0c4870d49315637b86f318a93dc62a9854d1a29346e2a98d1a877f102c20683bf07413d9e0c38f670b161b943b84f67830e16320c2c02f0036258c45d8231030a03727afc41f0b150fb636c83ec9eb30a14a4a4f2d878a158479686e5029a1dc48a44b958dee2e52620c6f318813d562cf952e9ea313349694f4f8aa634e27a2c55317953cf62a98c329e6b05346dc4f338aa630ea796c713078a44ca795c56724bd3c8e389954e98831bd437b8c409e3324449fd4397872e49ba731c59b1cc53c5e87b8be894ef297c1868a769e2b059419e4f0f8702183a782c05300ae065a781c5ef26aa0d2caa3439781f209821c1c383072d3c0615b92749df32efc055841317d13bce1868a549de31c8444788250fb2519c1634eef81ae03141564ec5818e036c261432d8aa60cb21cbc5ef072e3b12776c38b2aad3b7e3419340878315841e04d1b8a9a346a76dc311066e52c20e6c6e3039a184276bc4b909620372283c37b0a0d05f62c9817d26253b5627295e49da72cac53a4ecd818a03242e24ec780aa065a762c6ed09c626ba75ec4b30976037275dc67f0d753ae61488eac9d6748cc4524eb186be415a757c5870e5e1b9a196c54d156d0c9619683249d5b097c99882609d4b1b8429886309d371bc42cf905a9cc7103c5d54dcf836e03726abc5a5024d083e10794549957167c9118d7298ef124c4e74aef864e4cda192c32501b918e61e2855c89cf139c5774149829200540688e631d3605246558f09112e21344478839104a355c63b85991b9e0c345d092570c0e0d7c31c8ba49b9f166444b884d111e20e44128b2324ae181c1af8639164d355ea5592e898ef31dc1868b9f0a422e8263bcb230a422c824b2c31125c125868268c6e8d2b2eb465e85df0b0344dc55041499e12052228fc4a318ed05260688e631d36223c65581491916154c64581ff10a6495c1af9073059e02b4207851f196e1a5465e92d523a60774a72451fa98a4f5c0ee9591197905260688e631d36223c4298cab0a3e574c2c081490d2a22bca704581815a49a409090990b020774ac894e08293154c54a8149190d147e7318cab01a23a6c44788950ec62584429851f0d2a373c4b2858124d202ac54f81211aad373e5d08a95287a32224b2c85324ae3abc941943d2b811a568c186948a3f214c3788ea505222594759851f0d5e0d7c24a93951b9e0524ade4ea58de21ac4500866b092a373a4b2c2370fa24c140ee94c512c9373e6438dcf12cb321c2908c7692c3306c4b089651d4a248e358902b1ca61abc13680f312451a5611b816f17021a52655ce63174e034474d8c15195e2234814830d165232ac65686651262166c75a8bf9193e488c6494cab933a08dc5c08ead195631160b786958d261a5446a8c4501b93ab644690292882166c9d78ea38b3e327a731c0d119662ec460f8e9b111e214c7568cbb10721bdc7588c8f0b2e3a8c1868b3321324a7496a812106be330428586e509be398c6544eb19d460c345999099253a04841b5926918fd3ab62ee92a91549398e0b782370bee48ec3498695230a2fc40ba840f1cc63272753c7e12bad2e261868b889d4b19843358665182e05bc60c4ea383d6) (ReplayFast.packedGroup 6 0x50c30986e30db6154c0f491e3064619146ed920482871ebc37b814309fe4adc0ef81e9171e25842ab8c6e83d34adc8fe867d0f5e050c72186f70e3e22543b1888f03fe0f74aa186af05222ae412f8a850456333c8198d1e83bf154c27f414389fe19f48fe9499256e0c3c15886f70dd6257c30986e10db617bc0ea917d204a143c2a989e11a76348c69a84130e3e12a426c84db040e22347a187e103d2077c0a1495fa3fa4adc33e84ff0f5e1bdc8be90d71c86154c69d8d231a6a104c1039001171e461227fc61512be47f43d786f7256e348427f8b8f12c233446378a850646429c7288cce971f0e3c1be83232b2a41aa541cb8f150513fe721830f06be19f48fe949909fe257a690c35f12be19f48fe87af061e526437b92b71c8650fc34f821509fe0f74aa18f6904363e4227fc6f70e3a2254431888f104a13fc87b8d2119ce554c6744d218dee0ac438e888d0fc2268c44b884d112a1d8c1628f5d0112431a4b0d29d252a25825ffcd272bf234824afd1fd0f5e0c3c33e92b70dee1c7444782b112be0d7c30985db0dc61b6c2f7888323d21bdc38e889510c63bac2668bff1a853bae6c48d811e3a35ea4afc6f70e3a223c0ff8839104a3bac4af83231e2e34ec69184132b32407c36592c71a2d3c5e191959514fe16eeaba8ec30b7624fc9ae4eeba34633aa4afc6f70e3a223c412895f112a218c5ff90f71b023c747218d7a97ff1bdc38e889510c634ec78e8e431a69270e0c78257067d257e6c490f71a850db65a890f716d50c3eaa291fd01564adc1b6830f177e2a147218bba86db390c2a98bcf150a2f2a187d1fd061e19f437b92b701561c744478895112e20e43b1884d1c86241c542836d271a2f94387859d17b1241e5e78ef917d21334acc44579e2e2f3a187c6f723fa4adc3d7871f111e22544468819104a20e43b1902904821c6c18784572ba6257c2a989c288af02ac22b892512522efc5e189070cca55bc9f682970526501c3574457a80202ac22b8e4312be270c7758a852bf22ffa775cef917d250b4604495f8b262d5c610818312be184c1c7837d115a241645f8eea88af1854947835f09f241e426485930306115c482528f97424a3c5e75079a54a41e487b8413174251445e75079974a2fa483c8beca56f390c8fe87af0f36179c897d5232402121c897419782c6065a958c553218d4a965d990f7176d4a5694a82910942280294eca0105224a56132825f26760a140d340c38646030a948cbcf21062fa2947d07917a52f7641c8be917ba3be426995989fdf155cadc4df99bf23fba945c1b101b92626389898885bf4ae416f5275a4ea2ab269ccd391a624a2c56146358cfe3a1c72f82850a7e18d2945d10316a948e60629238a5130edc20380d0a50f35646ba8d971d2233da942c8cd08d14a0e2a98b4aa16f0e6405e80d08f6b0314ac7422fa16e1ed41174e97890e12143a64e71888a10fc74b4e4b9c9639c2932c83528a5496e67b8d750826365a929c42301b9272652b958d14c906ce4e481b2a4a32aec87b8ad0a46b0a541294e5795ae492456641c79cae4b52036c237038e01b20d9c1b30cb5428e1c0861498af1a6434b80dc950716f44b64a5b95062a2a2a4ca5f14ae29642a48a5a9573128c6684ab7956e2af45538e9115711a76331841311310ca6194869c95bb104c39e405d8e1a1a44851805d0e92122c19585c095972d4c2a28b60950f1bd45434a8d98ae30d42908c248bd72af456e8aaf15ca17ac565473da60e1cf4aa94a85a90e531caa9492b899a24aa3acc5df2a4e1d62541ca851506506c546522da45a30e2919d48f1a5d48b62a28c46a443488462386ff18bd488638087031ac1487e6b385451a7948660b092dca42f2ce43068b48a41f0cb45678545158147362a28ce09eff0eb47bf51c1852a550a8c6c41319a521fe25386b58ba621fc35a4b6d96da1c920b8d18d02e145068a08d08838f1b6c0e3495392a61d1a8ddc5b925bd46ae21691a58d2e195a8d1d0f719a51cfe39f89530cad46468c8907aa2cb00cc2188ba89f5745947d551a1892657628c8c6e12969411637986f71e7916a64d485a9012d3f9e33f85f728bd34ce65f8c7d0826329a1f1c5ff01aa0f8c047911689d7060c2c984eb086216321eec3dd286234ca7f1c0c701921a9a1f1c69f01aa19440669044832f01240cb43dd9a864ff469f40bd817a0f8c7f383dd1fc50f8e1f183d91fe946368c68d2f06ca0da467b518d86ce0da466a4e5d894e3972617cc2f1a71462e2d28d66a313166ca394fd3a2b23f4a8c2c5531a8545f62a98cd2a2eb16746bb50458bfa445c82286a69f07198c7c1516fa80a16228a4d5ab0a7e100a8a2cd2d210635ca8a0c36b1a8130be61794d11a3d44e63588d2ca26b3d546bf859d1ac504de90781370b3a35b2893cc610e3d3a0e21391769ce7167c55c43ed878e0fb2438c87122c60fa2273d16f09ce00ca1f4d12707d20f9c1f18e8287d339cc1f48fe6805f00bc1cf5133893e129c55851279fd6402c1f28e889cbb330c2518c7c80073f84a5980029c97392c1688e5ca24b199455a50db8b4a2a92734ce6921b5447e7e58fbd088a3aaa229c6bb08a6195a88ed3e10cb1445e32c865b0122035288ad0ef250e0cfa3e9c059073d114e22994588f7321ec859833a8edf03ac13582990fa61dbc3dc94fc882f)) (q (ReplayFast.packedGroup 6 0x223481482a70f360cfc188830121fe5344873859b17c626845eb43b999e622bc67a4049abfe01221abcbd30a422f0a113d131044d0d3e5dd836b1795089e2ab951f093e0d9c5ae859f0b4a111c1dc83ea80933c2402441119586148455a40498286012453490ed14ee223c1a7830d14de14845384049828601240f7811104a2148445e4111968a14845aa404982860124378822706ae0c340f391dd206202ac2ed8415176604445df82952bbe43d4330820116d2355c5da4415861a1bc48ee80ab21da22543b1855f02222f3c1b1c29521f10446088863486af43b44478897109a20e441286f106ae157c57d88e711ca07ac89b8553265a17842f18121024a048c9b2875716721e947d64357a1da2234814888f1072214c3788afd162223b447481eb226e4cb430586cb0bc2178c090804526ca2d242cf94d10aea0c5433a4227a1da225c42688950ec60d5c1138415061a00545e4893d1282431c5f98e5f081e0444a068b1a86af43b444b884d112a1d8c94188fd167623e48638b73002a19fc7438635202e1af21a7c85314ae294452c825d86d6186a121c36b06ce409a113c30d17710126784804883bf155ca8f419796163d4a024cc610286012494d841502fb065c0be85531f3607561868a58832f182c51d8f451e9e43b4447830d265a13dc5a6417d83ce07ac12e41278e362462024cc610e3a22543b1804914d207540a18c610e3a223c44a87630092296c534819721c200540be824312be049c2b08fcf066e3d9479f8f8b1fc2011caf582d122963c2c0ad8e88824f56942a4830d14e6049c5384197832e07560ea830d14f629e47df8a6e83ab2994530866b1391065e891811112be2e3c19f411183064fbc9ad859b0db2507a024c143009207542c9819702210756630871d111e214c69c824303de0dac612411186820cfc33781a702ce11c2024c14318c201240888eef2b12170c0ef82430b8a1b447e88f531faa1cd40ea41df8b26050c0cbd0e1032e338a0eac71d111a40a4447885313f65344abd8d2116350446024801502fa04440ea85612b4a43fc188833d02ce077a0bec593184205f20efc11103aa15841ea8143002a01241488c610e3a22543e0833702be56540be82430b7e077c114803d2b4a131c4f68ee083bf1c744469029112a1f0402389fb2b4a131c84695eb1446089c1688e4883ab050c02490e119c50126631834f03aa01242b081df02ce0d020efc1a7042e085406d8ec500620d5a024cfb11eca3fac79f930f049a011caf58e890176012475b41d58286005438d834f029212f41b181df0ada0edc292927b0a5a38dc0ea8ff883bf12f47d88f652016093425381de86c712f41b1856d076e13948f6927b20a10d8e25e8471017a0a144c292108223050c63190e118c21c74446902906c6090c368833d1ea63dcc18889fb040e5344617811116351b460a190e119c60cdc0b2815f02ce1b4468f89fb1e363b8c75f90f11ca9347e38e888f10a6347cabd8d21861a485a368cb1b0da2347e7908e4b2bd600f451183e51d35338e7e78f651f164b7419b89fb02b6527c7f043638b2611c40cbc19706c64712238cfcf25ba4864024934a82fb0aac0be935b0f3a28e436a847098c70cfc76d8340984b2c2c51d8d00971f0c44190831f21623af4a534b35842e0a2c19d49e19bfe382410e8dbc92bf2094ade895f24a125c6147833e876f0edc0b38ff692c3387c39847ef811a02442c5434f92c20d7c0a1834f18c2090c196929b082a4bd45a3434f8286164c3f783a1069e25c24b0c14306be318438f888f10a627844b0824293c313940a185930fde0e844b8c34d163d257e429895e92d302ac0f58ae492c310549bf860b1e8a07ac0f68a608487318438e888f10a62094121895fa6fe495c9fa8bca84872c6c87b82429233574c1868b18915b0adc94047ef82663b1a069c66101a51ebe66b905719c51ade2f8865d1dbe0bba098c6e102623a1227fc2f52a35136e2a6855719390ae62cb9550828757fc0a141db8572076a26cc5c71f52124c35f4471885e195a18bd0871fdd050e784814284c73a04afc4143a3fa4adc3d7814306464d7414f82631c863962131c6db0c21050e0a191fd256e19f413183171e66390c8768f3d112a51cc33587630b961aba18bc14323fa4adc3d7867d04c61c8c4478895111a225c0ff87632052213426c84db165a55bc9f68665052209b40d682a90d5e097c18b80f308e208ac3f7864b017e25a4209897089b730ac4c38983218d13664bd897d218e3092131cc3718c6309c63595ed189d07a61c7837d11fd050e784814323fa19f437b81e904c60c8c9ae82912a8619843a486db21221c7c44a8763111e20e441286b72a86136433086630e9a46c43a4859b065a1c3448c8ab684c707a40a187af23fa19f437b82630c2913662518aae84c71aac38f888d205222543b1888f03fe20641af82630126022c05384db226613641be8e43117e128c55792751569136e357844f224a2aba131c6ab0e3e22543b1826304ca023c11982910d6e44cc26c806b1159136654a8aa527322a620f4c6f702861ebc8fe867d0e3e223c41c81e90bce0c3e55f8aeb15622b5c26695b283d3050c3d791fd0cfa07a455f8aeb15e62ac4af68ad683d3390c897879a82873c240a141df96822dac59a8e9b1709050e3d7940109fe) (q (ReplayFast.packedGroup 6 0x19e443787970eaa169c4ee860d137d089e1138d0689ff180427c92db054e0cfc27e926f09fe1a0c46a44ffa5b647dc25988d489fb08dc5c044f98c0213860fc800889a30d7c92b44c798ae37ca25fc23d12c5034e75a80d3261506be2149449099e1b840d7449d846e47ec999927f11a9113e11b896487fb40c447586f71e650fae51d8f7d10a10ee62d692c286e30dac27e436fa71a33ca1acc5bd2ae90d3e1b38c8686670c8c28242438c02090a0e2c58f0389076e2fd81da861f17f48d542c58a1e3932012c4e100490826a7f8c8080d3023c03441af89a20d6419941478dd2051a09fc6fb093900260048aef00120c8c004814306de04fc19f82a5053e0824162830f0cc20a44aca81af2b6e1a6c2de85c10c8a05ec157830922a6270c1158121069e1bd437b95af187e3e5c616931b150d0d3eaa1871f204a223c41281ff228a55a41f541af8012050c1b7813f067e0a9414f8209058a0c3c3308291130a1a8c59f91b5091a124c36986ef0e1e561ca2e954302ea49f4115825706e2395c784873103164d6425f890703d606ba187c5930b06060c912894b18060c22162c009028604fc1dc874d0b361d2438686ef0dbe46c4104836f060a413c1158f090e3e223c41c82c5061e17ac55b8f0d15a62ab2162c00906de1d24386833f21c208243a6813f053e0ee491395950dbe19143f3830504ae46c4827927d0da61cc40c584bf0dde3c2438f888f107220940ba859b05220d3c0f58143035e0e14500904d27fe3eac2ba84f9058a39c4672434f828600243a486ef06de04fc8d8833f1e121c7c44a8763111e0ee4104829101562f741a790f917710ee63a486dd0e9a164c2dc85b7296a273a104c8e5027f0054004832307720024348836f0cc20cfc148813f07fa550c445413f828600241b783b90d320cfc15680f705720a443488661027e0c3410486c50dee315482289fb11d50826aa18b7316f6177489b413f877226141b781430cc200241048b95238204fa1dcc00906de0ee422783230011113e19f91b10e9a3bbcac485c08773005400483230012050c1b7833f2b124ab43a4870d0db61d34713833d0772058409a816516da49e485b43b98b264d2c0c88bcd106a197a1b7c00906de0a9c96b9401067e0cac346952286df00540618008869f0bcc5c583230dee2a14a10834f0e1a1d24330878885e7131c5df420986462bdc5838afb0dee128c9c28a00827f2c1c5cc8bfb2bc250aa024c8d5030e0c22004cf09027e00241048049022304440f5836f19ae341c2a982f286df07ac11385df11d640c468d86f71e660aee18e82b7247d089e2908d3e80930024104804902862b8c67c8a27145234c42a98723111e2254446889710321d8c3f0884d044e431c6ce4227828633e4a37940101260a9c515847123e2317418888d52bae081c6c986890d7e1254259844f06ca32ca09fc8e5009100262af82090092050c472813f06de43b4447883910a6090409a91530572226c9b281750126029c0048757119207ac83892c48013421c87688950ec6223c0ff86f10012177ca1091370576395a004d087026a165c8768897109a22543b1880b111e20644298371044e56342518661089e0d7caab800902923c3c73443719aca49246c0436fa1da225c426888f107204d4843936523ce394c1228665044b33cc6aa854d271904fe2af804911ca082412083b9024743b444b884d111e20e441288530de204fc3ab81eb226e4b54305932d0bc2178c66889bf137a0dc409084f702464d943aa88c90f463eb209fd0ed112a1d8c44786f104ba04fc2ef95f916dd04fe876888f10a6097444b884d1032225440582270ec61f043788abd1a7627744ed8ab903d644dcac690c70c164cb42ed866107ba15341b781211a2a4d945b48bff0402167c2eb8225027e43fa1dcc14311ca0ee40a188e521da225c42688950ec6223c40c88e909fe22bc2d448e99a5a57e469545a9a1da225c42686f11442287c47b855321fe394c2ea905b0b5209ec0cf90c489ff365427f88e891ef166c655827091d3365450d92b091cb1f44ac894010116029c33a88d526661b8c06a817f24752326674943d155122f6a24933308651d5e876888d205222543b186f115622abc46488c7116e2cb447b866511f50976429825c8da31bdc61d42098412050c5fb8643978614845e99153210e05d45f09249289e2fb227fd1f3137d1056557852115790fae68185211a7508261f58049048243b4447889510a607fc3b1855f082a02ac99492d5008e082427884ff177e23dc332859f2886190c58744ffa1da223c429932906be07fc2ef88950ec62d7415d955717590826876888f10a64b544469029112a1d8c0ff86f109fe29bc4928bbf03c2263c47b95bb0cca22dc59681ad04121aba20ac0490abe0fac78484148ceb08dc26783092a3a12346eb4635846e4764a4a8e932239186e75a94a91d35157e02482a7067e0c44a48902a8a931984a8e44ffabf2131a20ad0ed112a1d8c37887d1046e0a4420a87d1052243b444a876321f2131e2908bce8577199415d4415977e4c04aa1866b17750fae024841507d511c61539560888f0bd470f441582862ee487688950ec60c749368237015657e427f8bf287d7050c5dc90ed112a1d8c024814307d62fccafc84a32b1a02acaa4866102de2fba1f5cb9321da) (ReplayFast.packedGroup 6 0x32ca1c0c381072a233a286c66b1b31119646d84648a172404a4d88988a0f15142a88a9686a34fcc1a888288a0b3b4c59581e716010fae33983eb24e6071a27fca3b0cd623143e4885110a609dc814887728821abc35885ab116502be09c80ae871b108c960413982720e3474244fb86d22eca175c36705d644c227cc4a116091346253813e86f312f41cc856d06f112de7598bf88047008c65a44278aa21be41d685a51d3d0ff6820894708cd0e4e869937e804725740114389893e151a1bfd3bd17a10dee686836b1a890de60b88c8106da3f921a7c601248a0dac1a7436d9cba3ed4661435d856e0cc48fd4357a31636ba19cd241085205f2196c55319910c9e0a7914d064e42a484494a52a0a1c5a179d33b00fe013c2344251829e0f146dc940b09ca52947a48ea4847708ccaed4227aaae0b4c3a1837b0dc222f210dc01900560e7ca5b40af8a0e02ba0dcc3930372080a035c59900d506e61bf8427258102a62cc80a927d5069e2cc80a90711065e0bf830a82fb468432b41238b32482c1fe406b87fe01ac0d34111884e0de42fe835c820312dc84f406b82fe04b40c8400380061bb481a8110800704442cc8003020201aa089c59902034b3c90687310db203561918645240a31dc3a4406b80060c8c0018111067e01ac05180150b3241949068b030e520ab2035c11100060ffc19f85990a02064c882812d002a1cc406a920d0db22c0c3a587490ff2119432991e2806f12fc41740038222000c0568599032600dc18081b9260900de088800300d649a405685990326044c04681210c0205ec01b8543024e0ffc0be810106720a4414f8123250a23341bc9067209505f619694032139049e33a92ec82471c6c86b906f165a5382080c0ad0b32064c934815702020a9414f9037241a14f429d81b1091e2652080d30509d2072c8e34037815a49a412081011f9e3ca47d98eab02c6067c05d80371cd904060b081651e7e3f8475b8e89033e42aa035c0ad0b32064c15391f106024c12001c01502221664268907b0222089c091859907fe065c001812702fa13ec06380a3096e01f4035928508ca04040d383790ca6258c0dcc33712c105f6630929b02f9065e1ff859901ae0364190817b09f20c1ca8691ff117606e437286a10b7e1a9c1e395f0800704441ff82270c0207e4091859905e6000c27d80a30a0201ac09081a70cc20db4148821b06720c44815819714d1086e0ab81651e163cfc7b290131d6e06ac020824f0175069e35081a70cb1000e088822705e6048c39188950ec6223c41283ff0c0207e4630821b0476261400182511e523f441ab8a630b9e29a474d8a5c8007044409183ff043608ec11382f30b32000c8af8731090e38da10dc0c701463f8c88e806b0d42069e11e80328007048c391888d02220ffc1138599047619844c284ff000656242e140038c0207e400181a7032205d428241a7834e059c7b28f8b04363ec2282c60103f229a47298e7321d214142b08f6514963b4a282cf552b5224ac7c6400382ae05840b2800289ff048c30081f9022216640a4807f09fe278439844ff911e29a472993191ce513ee749823a89f33bbc190833889a31b5439843ff82662d7a1fec429163d0db6391888f112a209441c87630d624a44abe830d16a2181c5b543578cc20a442e180770d62108c960835f06d909461868723111e2094113823b0cc23a4c1ab833906222354705902b090e094426892c086af198414885c300ee550c21192c106be115a11dc6590cae08ec92942f38b8a438c6f942278b3210a426a8ed103063d9c1ff41238222419483d8123063e0c8476b82270192028c1558101118605842804227864241ec46a8a391be5048e2cc87310db20cfc18382ab02f6419483d8a391be62b52088c601001213840888323067e5654152829f04aa478ca2e83090dbe06c42de81830c9d044600481dd044e150c1798111024640c484381a282471b1438f888f265a41b4a75411185e61804270824102220ff400481dd06ae177c09143fd85e600240ee8601097e138484c812126ca22f42ed85f718c240c21abd3d107f90bce1138543001207749df871f111e214c305835f277200240ee8111277e1c7c44788530c1640c42ef80ab111a40a444a876310721b2c2ed82270c02138432182f3218618041b580d32b1a2f1c3308593262e3c140fd42278c02002425f81dd09c20444391888f10a64b541ab932d024223ac30585db06be089c2cb85650a161b9426e88bd09f2341c46483a519bd13e61af860106ce555c0a44227822200240ee860109c21c8c447835711d6176c996812110a64b5425f824109f2048e091822689f34d9445e44bf8062503a20acb8111a90d5e00481dd02221c8c447885325aa180427080ab11d6182c2ed835f06ae165c09a82b92aae14342b28259097a05241db853f0cb90d5e088800903ba23ac36686cb0bb61c8c447885325aa02ac9df888d0fc240a441c882506ae2e2c17980d3134608145d98bb709f604849b242d798ae5472102c897109a22543b1888f103247cc8634203897e23fa088c6010222179c27041119e121aac27c82a709fe002419f81dd0622080c08883568407180437890ed205643fc447888d08fe214c3ec87e125aa10540558a8d0562575c52094c52062182c4d182d7040a080c02281050bc2)))) (q (q (ReplayFast.packedGroup 6 0x31a40018c5889d315bc2df44e399fe3424a208d0c87db1e2430843eb83f237fc1c1ca1307062814a928b0887072b845028b7486774eac7664317a146050a015c02b07da139a0e3c71b062e574a0cac195198a0344375833b175a330c81a8c7b0286071c60d86f706461c7c447830d10722cbc6a6867d067e32f420b8ca523c60c242098576838f065466280d10676330c37590350286269438886eb2a6e54d415b802102fe072c4f180d5232647d20cac33b1986071c5d683eb28fe31ec19d8cc321da223c3ec8383197a00540f981f5093632942c98194893743b444781ff1072167c20990ff261648c418886cb02ea3d6c1844195975a07744d2818302323f7c9128b1f1ffe306c2458a4111aa0484184910903290fae6a6849a87071bac19d8cc3206a050a0e3c1c702910dce2f893e3046e3a0c45f849c867747946628373067632bc83f806921ce2294412948b18f657341f54373975a126c18889a507060c241b98cbd22c206340934373a3ca33149bd8c1b175a0c441c18309030632940ba86e9067632bc81a8c7b05621bf42ef8413089e01a427184cd1916165c1b944e3926e39ea227c4d30b5a466a1c1c6e9067632bc8f28cc526f6306c5d6903518f60c4455081eb05621bf41158237197a0e0c1f5d26719150e0e2ef8f3110a221743f491d3099a103c2028ca486770bec4dd8c1b07d60a445d682b105f64794662907f06764bbc0348311196e16941c1844e87d72eb424d82fb18364bbc65b91e509d21ee455083eb040e138c7b5869f0b8617c499944e3a0fe306c17d88af09c63dd2274cc1b05f647947218cb707d6353434f8f9f21c2580455044e3840e32da227c6fd05aa1f9484643eb8cc245547344383840e2a821c0cd4d1cb1071e5d681c7195e0344662830d165e1bc438f888d205216042279528838f034466286f10d2a32ba034cba3038e561403482f5182104560ee800880d3071c08a8c9306460e041868b251a9a0e0c77b806905f6326a034c11519260c345928d4d192e0e0464c8069192a2a1454b4383992e32640e38069192a0a4414f8e5909da1c1464d43819cc2179c0e3c1c7022a324c17e8e6105f64df20e3ce61022a324c33e8c91193a3264375903518e2559c6a68c96822b01a430080d1193a32542ee8115192e2a5c0f5860510a2211478e8c11056e0faa08aca97022a326c001830d1f862c9208ac1eb022a3264300899322c2398408ec237054e1e6c9768ead0f0212fc02981cf057a414c5d49333093a4d4208ac60101a232740348c950c621f24103937b182101a60348791023a1ba481a8115192e17dc472935b097e22f208ac11d00d2324c3748ba301a2327408a8c99152e40d463881eb09d219840e38efb128630442078413087e1bf41588c91100e132458f411d80d204543188c98822b01a40688c9d192613a4330867f192e533464d86f1000640ac38f8311111e07fcab4822b24d501a62b885ef0dd6264c3648b250c2250fc30781f5022a31c42f9838109c626bc08e8069061504562b88993087a1c543758383022915c63c88571193230442f784e90cc2183ca1f868719361c1c27a8f028d0f521c44a87632b1a51fc638457189d21a1c34593110ae250fc1088f030e0e0bf22b8c4e90cfe0052274c4e90d9205bc59244e9952e13a45d195231cc113a664c8c971746226c1488295052e0a4c592889d18220ac42748c9301a2177c0f5943d193a214442b86650dfa40a43f587371df613242b8859b244a3242274c8af193613a48b48c9c89d31ccc3328e53116213a40a148b18b3607d40338948915f17bc383944b0c224c4483a8633255e036c8e4489d93222634164914d193a19949bd8c9b21da40ac7298895035a1d8c48f86ae838f07ac98a81c69137325c64c889b229a3274596937b1935226e64b8c991746226c8b48c9d0cca2cb43588c9b10ee1c1c429943d192617bc319489b982232645d18201050a226c64e80d10e1a3b943a48c9b06223a9ca43489b8562325c332889b0d620c4443b887910a61efc182943d04461b8c64981dd0c21226e37e8fc705a918c60688c9d19361aac0a482c921da22543b1889b0cc219ac3328c95192e17dc38a8631208246f244dc991131a248a445c1f503e600ca437d1cd19a920be5a594d71791202e09b80030d051fe66be8c51040e2b62341c68323ce356a3c4c1f9002a072c9ba91928eaf4d148cf86ba8e530c8c093439387265102305d23b0dc651222eac5df205a528c41d451d86ce4bcc97f860a875f0dac480426789961be42d2854517f212dc0cd88a5114e22ac4128833109a28cc28e85d5008a22141d7826683cf079c548471784aa07e2069c88f111a20e481480d28d8b0a1473f46898f261ffc28d847b23963bf2341d1e722e9090e0688cb3048631fa017c01b005d19e61e78fc08ceb121c353465f8b2645ba321c69f0b7e04dc7e945fd910218ea2f5c4932255178e58987f2828b496c0a241db8466076a098c38b0262183a2e0c5c10e8d157654b859d1531138ea1f803303ea22c21dec6e11c56138a04ac09524d904be2ae83bd025d178625384a318e9175e2ce91188b5310a440145a79972358469b817919fd163e33087f68aeb17c488e4565a15e0f3a2afc5a50a8d0d561aa8b130c1d151e2e98a03288114fe244889c8a43167c73e43959d46) (ReplayFast.packedGroup 6 0x20e42fa44fda70613f2466d47f028523261be931091874bf401b46b78dd617c41f6935b05a1050688d86b7028122ee188833e91670b643f08850872f0a9c1cb9200916307ac4298a3a915f081c7b9889da1c22cd244dc66b2a95204e6de87ef9c5e0f6c71446a98cca1182258cbeb09622f7a277c4ef180d1a160f58ad88cb7315c38544b189622f020d7c1af1639188e92181428b8f10f4004438b8716464a2c8c48f251915de84595cc89633a44055442583d6524a210c2852166097a20fcd5d1a92104c66e433b86ca01a2150d49d0c2108fe06680cf0d5108e6857910720c50296190833e813f02942c88623013d079ea7788df1c7d07664fd8a6b14a607b454540b5abaa2b8c5bb81e517ed027e05280b5013e00520ebc73103131b64182409f8b2210a48c895d12b26565c32e865b0312061c370868514723b5c2c3809f067506be0f38c5a816b06bc21480b50b0a107a05ac0a5035e10a411f823903ae023c20f80b50b723b5c35d8745060d02d605281af08521644212841f1dfe08fc0ec81d7145e108415086c3221a02d4425877122dd02d60ec81d7003a16443b888730b8e03dc5f880b508d10a8605281af0852107c11f823903ae023c3b88ed6847f08fcac093c8835f164439886d7163d02962c881af05423d9c91492db054e12c4132825f014a08c46018ed70d7d12c615085910e6248a496d8f67035e12c411882590aed12c615386d925b6098418280a5101a1afc25888d4854306bc2c8858508420a8439886d9054e1dc4183830b1026029425c889a854306bc21284210b0a0244016801b057e267c3b8830b10260a8405282650b2248a43c041af8b221fbc0d7841f0b224ec244dc26104ca11a411988308a1719942cc850a901316c491148079d2605ba3f5cc2b094631aa22bc4570fd620246a680aa88af1fac40480ab1e122f3c4038be9099a2c1c44d8f890e46223c3e688251072115c1af82e703ba51fc5df83232b32103c221917704560cfc1488252913720240558c090fd617c44038be91e122f3c7c480d3212520ae834814290132024a3f87ea90133c247c4863d0e46223c41c8bcf100e2fa42668bbf1df257b4acc8c08900f19f43f5480584620c7c18442cf859e0052069c4cd01a51fae5f987e5abfe000a3e4c31126991ee63328ece8beb13342fa46b78d6e446a3d9c0a704c11e6e7b8921e8f234c4472187b300b6458a3c7c1e9262110d62c984348a6714cc4e947899fae44a22b8c6f30ae11dd67c290110c3a3fd235bc66b0cca2b9234ac4930e8a4fea039c04522fe201440490470eea01cca3e43b580be0f9c07490b50769010e45f830a802314e43bd878f01ce13dc8ae80110085197e0828efc876b00f41da437fa13a0dfa323c24f1bf1010e222804289eb43f48d6429b853613d2309cdd50e61142e2ef80ad2092125428545a7a4160ce22bbced7275513f634f8fd4886b060c21a412382460052211c423227a48da16bc22b1f290b46aee86b72325069e19182d0806f069c1918577006e28d4168d2012a46121c46a84fd27f5069e2bb91f1006f00dc2bb81a7053e0cfa0d3c0371b4e15dc16b86c90d3e069c06280d902f6393c67f84c309460b420d3c577006e0b5c3648da3034e1b9416b8dab0b4e369c32f840f0d29069e2d380370aee28d41828307046605fc0d3861319fd069e46681a72095184e01b88591afa0b5c209865e85af169c01b95ff18be2ff41588577146a191c4e780c905ae368c72c86df0da61b6c37784d70e1e478c81a8d7d1ac208ac1198cff09a6104c9fb85df1b2207a4309870784fa0cfa323c17b0c8a0c2436f82371cb1169e01b8da70aee32e42d380d902f60c1c18486df243a08dc25386a30e920b462bb803702f60c2411b95ff04320c1c3728c5f1b5645647c38fdd05a23c1c0da9225201e167c6be45a7806e15dc2d386471b461b268fd82370dc64472323c5a70c8e197e6d580371b4e15dc51a931f1afa164c42c81830dca3ffc32f92250b6203722d3c647006e15dc51a89cf01920b5c72c86d309ae1c3c81a8d7d1ac2134cacc883b104e3c242d34647806e369c2bb95ff18be28d420784cf080a368c6be841319fe435424a85ad1b563a5c4e745ad8dfa167c5b840379b4e15dcaff8c5f06220c7c19083231b561bf401b8d910b5a368cafa88b7114a22a40ff87630c8e08ac9f386490bb61b24a218cb88d93103c6d18a350d9233fc2098d7d16ae2f9a323c577107257fc62f86fd146a2e0406e94431972191c36587070d2a1b94185817503064b146be4707881e122c98f93af1af91a562bb8a35163e35f4ab387068c8f07fcaff8c5f17fa0ac42bb8a351106191c264840f0d2a1c1e67f86c9919a43522d6c2370ae900de1918dab063e0c442bb95ff18be28d430085ad046e447437086e30daa1b6c2ff830b02ea1b24330865b11ca060c0bf8831006e35f474284111a6d1b262ed83231b5657fc62f86fd06222ff439c88a510a64aa457445ad9b4e0c8c6d595ff18be1bf41888bfd1b4622dc45288530b591a562078413163e35f20c4c18922c91a1e75e92008c63182441590ce8baf2764a6845ada87a2ba22c0d1f1002915de5fe830d16f915c638086f918d911862d2936717f1092e2428dce8027134c2eb40078de6092ca56400588fa18740038461002600146f683b289db)) (q (ReplayFast.packedGroup 6 0x3c9c1eb895503761eb486c87970766221430c89368ffb160c19d8a0d0b3616742cf89f92aea293219dc2fb06765614ab2856913a215ac4cb907f13d61ba450a8389206a26d219dd5650ad215ac83f85430dd2021404487fd1396508c81a833a8ffb167426982fb20fe55942b585690ffa561441d88330a8602149778449212a26c473594328ffb021404491d1203e272a2c1d2610b050cee83f833b1365160e3fe8a430b26160c5268085011200540c18fdf100a3ffc4c086fd11d2291c3988f5f0db237843b8848b132923a60c18a4d010a022404180870d56199447493e7138a0c44056840506120d2474a47fd92aa02042758183061a244c11b88e524761ff402988be8cab060c2c98081010a022404180870e624fbc36c8ddf1bc236fc24587db0caa03dc07c86be91d70c3448948e98112020c043923d23c1160e191858303062c7c26b922523760c243a48c030ca653c22dfc5bf226a3f4246fd2d7019901b6746806c864f0bd419340cd811e024406680cf2191236e11a81fa90af006442b48d9a216099211ac0310469215e0148e5b10ad08d62ff8234839f07ec0e78235846a139a467c9050065219e7f6900d07ca3a2a42bc1fb2199139e32c901b0cb90e3e02d8e84825f410c097423b84760052107c38f06fa233c37583c50bde083c27347899d7a4aea34cc8670e1e25b43c486990b790b1645082c51ad91f760e493308fb723541834055873e015413241e583d6079459d463180c627a2163c1eb06d60b1c3ed87dd10ae18c228fc4a70a3d18861868b5a85b3179404c4269840e0ac438085dd03d64aa4428885b0fc221143e182d505b218849758223035209ec336829704d1134607d834086a3152c26842d386d20d4209ac80d067d04b609a82d3070a1c6c1bf830d168e32044e688d9025a300246cc1350e360dfc169838528fe050c1868b4719022734438cffb18010b4e00181351ee2177c38d837f15de346c3789137241d04d62a6855700d23bb42ab806910e2000c2a18d55187e2f5c38f830d111e2d6441c859711a204d4169903f0992351c0c8954d19b521c6936831d002a0ae412b88b481e71a3406e874905021afa072cea101e6039472048678192033c34b87888faf1adc00a46078a8a12da27cc36709f1126e42292ea87230e440a141178186005208ac11723ca045208bc11514f6236408b8a8f056e1c4418680d514c9045e57881150c0e045c53d82c9061a2994001800906462b7c19f9229054a09f40c58308822b181c579849b0fae2bc456f8117024229ec876888f022a4cb23ebc1170fae04d455f47d795e6045c090907f05f642e4566449b94f6219c5798117024229ec6a68aeb09362a3c15886fd10e2077452087d7106e35345758607156219f47848ad72c062afa438cd4d15d6181c5588e430cfa3c245738ad7157e17942cf84cd0826466a24dc60715623f7c9bd8ad709362bc2303d03528fe1ba456f87e515e1045e78481172bfe2a3a08bcabf10e22bc408b88db159a0b240018adf14f6237c2a4860715e61c3c1868a6506464d743e3829f0701181e53d887115e22afc3038ab1061a29949b28d4d15ae57b4575460790e22bc408b86f70e42223c41c88250c0e2afa46fcabf10e22bc408b88db159a1bdc390888f1072209446f8af311d2181e2cc86070322060c56b48e98dee1c8444b884d156244cc0ef8e9b0b36488c56b48df8dee1c8444b884d0592000c56f947f0e1e2ac490381de91b70b240018adf0dee1c84447882520ae0d7c2658a7b05620c345328d4d26222bac2548ae690e3475c55f907f159a065437491e515e60e2481a8ab0908f1bdc7ab47918dee47022fdc08f117d0e261b28388841f17ec107477d988248823b7c457180d14ce0da85328d271a4c95a43b780762e3205ec3b701791cfe36d873e85bf0f5443842dd85ba0b7a1f1c5f707c51cae10f876e8e07150cab2455d8bde1baca1f82a11312139c15b802a8a0f1574552879100d229b42a486e921b61c0c87388ab109a0c3452a82fb24ce40d49be8a9515260654283938c8e07152418894328abb1e442a4855d0efa2a022aec0d114da1524a668a9d108e2a7c2f2879100d21c0c15886e9206a2a4c784867d152a2a64395855d0996466a423c84701a11e4683f85488bc335340a44549954617840a4854915261e4455288db1e1219f454a8a990e5613342a988f32b31236e2f08149108f29b46a68ef28f232a8c39985e1029215245368a9321da22543b1830d14aa353417e8a9f2bf206522f0c7e515451526551947f072b1f940a442cd82920b3460f947f032a259c2a48135025a04cc4cd8c0d17122c346a69247261a306458f83948a9306546068b89161a353460c9365072b559c60942cd82920bf45c48b0d1e1251fc3c888da82930b340a48cb105f615220a4c149133a32cc2f08cad21da223c41c8f09190a211c36c8395111a40a4659909b1c0e0c4442c8c9e908f3c24642935b206a0e5464f8f5118e9178615382370bc20af475645e1aaee069c8fd4549a6fa05260a495ff182905260a48395872a32ca0a4c2c9029232c43748195206a17842a488df24ce32122a4ccb30dfa2e9c0ca936b0ba60c341888847165240a449887370a9232b246fc54520fe01a21cac5a500d2166c9118394830b121c0c248dba5ae069c8f845f5904a) (q (ReplayFast.packedGroup 6 0x50f43c78d74804b21dc01286b2834f1c4415b80d482db283c0c64131804604a48f2802302620c8ca7c86ab28fe005419f80090be256240b1c2a1047104c601194f91636141400194c5061a2d9c7738014825347945f5812915de51fc0018be282532fac0948aef172104a65db9487112a1d8c87c802585224d72011c0251b1655940128d8b004615ac654402597da53b43f28d7728fe1f946bb8143004a33bc69380231952285c6a68d850aa61c8c44a8763025235440988d8909465634a8786610fee35fa098c2a708e20cfc3e381a68253223c41280231952285c519812110e100963f28d77004632a450b81308047008c6c580250fca35da012c0231b1604a439183d514220bf4a3f8d89040a33ba011d4cd02520f546bf80231aee058c62982f90ac6354417583ad19de05b42b480250cf105b61d686ff15b604a41698d2682c72b6c0118d771afe2fb4458885f0566058a011cd7f15b60f540118d8926f641fc7888c531aa20d547bf40238046058e83f8d508047129c3558d7f07aa143c1d6802306aa36147fa85f1232612f4228845d08b6108caec41298e06362c2aa854f1a4e421c6a840fd852a43cca43407b80723732032c35306b618ea00cc1a1007e452a008c01101fa3f2c79480190ba23f3a00cc01100f63ca407d933b02ba3bd40ce81631f3a3aac120824f25f2441c7a94011a6763aac03f918100963ef476580111fa200647e280650f5a05b47e7815d24123ca407181ba803300340088fd100fe012c76591811f7a44b47a98035003e4cec7558019079a0f2c04e850f1ee6018c0df81ad1f9e057477a92091e520414a8191670f2a1de485d939b06c204a20d6cfd102db1734794401180fe012c00f80111f8a45cc29a852702d90046896918100fe012c7658fbd1ea600447e581ad1f9e2d7c20041ad8a8613dc1ec82e30a0e2e840f586150291006603f804b2676063c06d807f00963b2c8c08fbd00324cec75581ad1f8a00447e5808909023f447e4844300ca1dec9cd8f2880cb43643cb85111f9e057432f8ef4802300348c08fbd0686019403f804b1d9644b47a9803526763aac222853907ae1dec28380110ff63f3c1ba815d1dea07840828754835b00342358fbd1d561224248848f09063f247ea8fd11f96447c1a280e70a721ddc3f687f508363cec1808fb3035a444431882c9050a3dca0acc71326a9009e39386db0dbe1c249bd956525de4e0c9be83b302b249f40ae83411e520cf47658f131cda4384152829f02a6418401391c50c6a39ba1d9d1d70e4e1b7c36e87092aca4bbc9c182411dea3ca40ce8163076651a42df4163a676058c75592a101750ece1a0829f054a4bbc9bd90e123ae1c9c36d86df0e124e0c9be83b310ae18d21d9d3830d3e13f43b08e6921be178a154c7110e1a19bc154433584fa0c12154c7110e1a438419f42598dbe2162129c663297d064651d82071165027e90287710c9d0226242928a810f0c840bd80a50322064c3128fe90611021611b8c4481072c3c73187368087060c00a84eb0be20a841f68042810307ac08a400d801a020438f800d0de6112437886f50dee1b1c04180850112021caff897512de261c7cc83230b3646c42bd86610d224d644be4083801a57fc04186f70dea1bc44b795e7130d020e040871f0019020612982a907660cd404080850112020c043809f0b26060c3988dbf27de195436c8de11bbe122c2758859275a235412c9400866b223c41c800d010a022478495ff00060cd44fe43b3801a1f9451042a9911e07fc40c82a907660034153871b01024d7419f82fd063e0c8434343b3801a1c6c1acc1170fad0aa64a7890d0112020c043947f1a9a270451f844d0c9a0d7c2f293110891094e447800d2bfe000c12982a907660d640408a1d031b0c8c3948237061206340eb43b3911e094c154800d0006223481488190102022404183b312ee287451486f7046e10541888127015a47844dc44158e724f743308f1f08910ece129888f05520d6640c8089010651fc6a691e1137d0aa6006800303fe0224043864b0c9a56c415486cb089219848b48a290dd620e404280890af24d6c50a4253801a000c44781ff0112021c1ac864b2b620aa4224866104a645a45144253a8fe00340a181dd03fe0aa433080872b621124044864b04a645a448d425383fe0aa440c87cd0112020c04382530d5a0c34225892886b30d6482f890886b30034001835911fa223c41c808501120ecc47a91d111da10548d388e6882b223c40c91f28767223c40c85a923e6239a1acc30d001a000c4478941124223042f888390f9a003404280890f220d6433081dd0cae050c3118429125e474449c43598106021c91a433b88aa497219ad1d113a906de91d8237057e0c2419a865a817306dc4ca40b7a66602c611b8414801b020404280890b060cec5068f0913ca474441d8827001a0c8c4aa935d061a244c05882a5053e0484519835913f100362c1833b12aa022404285830676283478489e523a220fc4558a4d0ffa00344fc82bb13021bf439b866129a20c44475951d23e2290c9388a468163160c19d8089010a283478489e523a220f440e808324d247c44e291e1148d00362c1833b0ffa02240428a0d1e1227948e88839109220ec4198827099a02c400680b9016e151434786fb28ca415cad689731cce) (ReplayFast.packedGroup 6 0x4446cd8379061a0f545ba811309ae04a2089c4a315ba56d43608d968223179c38294f481af044c06b870515821c3c56782b101860444382870d006e177437781c081af1c1438680370e1e035a089c7050e1a00dc2ee80c30e221c3c3698c39188e523481a8c2882232acc369903481871c44386870f0e0a32041bf83d502224c940268037245a030c9198191241d030e382870f06fe013406194a1061a15145a94111809a031c3878705241e1c44916870d006e0dfc91980d78a82135c9ef40c7883e045a062c32d10dd027e01b836d097a1dd202ec697061e254c8d2404d809a017404f80c38dbe1b6c8f184490c21027e061804d00ba107c1918123240a193c04f87b5067e06c43718309076a17ec13e831681870c8caca85bb00bb0134a3f805c814717bc0ac91630c1d01ae082837080bb01740268143002a17c4191844b0246058a02ec04d002a030c38786df209e4994401404d80d601342cc8086809b01ac1958aef00063b0c61f833f0522036406280d7024613848f884312472002413e84bf05720e1494b8721111e225441c8763009a017438695b70e92166c33080a280bb06b472c404d897e01740e781b3009a4a22051c6b1048901ae0898015024611342cc8731206e41943698f4b2b0a115406380a307fe14040b281570646193c90281d700d64d74101853d0ca61a443f3811122ae4b0222ac69918ae131c2e0444d89c2044e191811325b60cfc49f844b0da640d40048417270d112eab8874a8227048c96d833f022624fc34b830f0e921cfc3a6443184b6002202ad42500a90fb6141897085ff24443a441878b72061cac3412385fe0fb409184e087db0c8caca839591c648142dc85b7139d0bfe17f85f105420fb41c8917708620e521c8c5f105420e421f6cd4d05ff1bac1f692292102050c2248323060a0bfc184444984aa4d721f6c6eb06461cc4478857d28ba1d34a3a946a85a30fb4168439ba4ce107c8eb82fb0e4e1b6c30782a10892522c1cd4449803e42bca5785f323b50c0e03485a5198d0bfe17f83030b91110e097912688532e6c1038a7c883f4df417d85e7083e0bf2211c5570aa2349220fd5232402121c96b879f054e235419f426995922f643108269083e35346a9441f97b207ac211842919b909a613491e51ac61ba46ae8015083e354c81a8cdd1e1249846898d491eaa3aa220fc26924ce344c13491e51ac63574ab28543245210a466e85931a92107c26695672c0e480c6af4429a91609a2211c2692aca150c37487310b2e4d6c68994931a9109a67848bd9006e344c2a982691aa627cc1868b5b2bfe1df4a3f8cdd0286077477881211a9a35749b28ffb1a923004b0b806884d31f9401b419185621c04103826903d650ec50c819110a2146424d43bd83fe40a478043958646258a1c8d10723f90d760ed83bc864f44fc82d41db83e6076a128d5bf0ba5089e7d395f9176904be128871f0dea04bc391812d044e1bcc7738bd884a3089c391812f025a3b9c18682270e4604bc096871f0de61bd41ae8b5a844f1c8c876812f1a361c7c87686f5025e1c8c0968be1061a2d8c128903f044d094609790ed09b61c8a097c12f04a21c8c2ab83270c720e52193c12f22760942097c32704a2137437687230a861c7c37986ef21da28f43f285571b2632ec1c8812f0a110c9e3918543064d0ed60fa93e30285083e107931084a30bd439185430e3e1bcc876871b064e41bc1288f4e801b00341da4415801a13fa1dbc00d076d1006006903c8767003486343ad801a11ba1d4c00d200d0dd60068ffc86e300341d4435b801a1e121aac00d0f1502fe00680be868b00343c1432f801a203a17cc00d0ea90bae00687ce80f701ec70e42e3ab7e3b22163c36b03d60b1c36686cf0c1251dc1b841e7840e079a16ad0eb0ae50b4e2b0893f0bd652e2159c2b321ca4fca0c2d2b306ce13ea0b6d1e5004504a6011812902da06148f28d86830b008c094816d030a0344477890f141e35d449a803705a61b0c35e84bb0cc21a345f58ad928762144422960b05aa3142169c29105a600dc5f58ad903d650ec42d87c304461fe416ac32f264d0b4e507879c830b0b4c0c2811685a74794653416d8e3605b41698999174a24d465086f305c60a9c2a494ad111a1f842388c130562081c45d82d485c753645d242d382da0b4c38d8359030b23bc3cf92d72a464804488818518010b4e577800317c60c342f38b6482db065457780031ae651fc0a181dd189e1bdc1918be914123c2469185530e420c3444a8b6b0f8207cc56b833f03d20a449888e448263312c6b792fd15a104a6011813102da04a20f0c2050e4505b635583232b2a06348f2816d01a2328c375854903c248143a4859b0cc240d4784833f1cfa320c14885530d690786388870d18262a1465041ad8dbe478c516870d06461a8c3a68771249905b6191959502da48143a480d50926544c19f89cf0362534c004416d864656540d380030d56063411d86df0db61c3c38691e3209e1914096822b02fe273c064816d1ae246e46b7416d8e0e41ca094c131004604a48f28a0f194e05b46c183230476069c62882b1035a1b7436f86ef0e1e1c348f1803704561794ad8886910c24f7c057c567015d06b6191816d0476360c50786ab240a1d2406a86610926544c67684a3004a214c9ae90dd15b2))))) (q (q (q (ReplayFast.packedGroup 6 0x185c457411d81a2044c66085e500a21ba49ad8bb102524dec7849035183e323c63f870105621334209919b20fe486a089c11301a22ec402895650a8604740a485dd0dd2048c9ad8f090252323c12184cd21ee208c9bd94c3183d048ea458050823b3534034411380d203440898617023a0c4436483ed2a390476089819527ba229442980691a9a2394aac8148822701a406880510736458446f811c80d3141c089814900d204345d08af900a255942a186e918924d6c81a8ba529262e7a089c06915f203445d880510dd20e6c0ca866b0a0e45e443a935b205254ac5d2410da4ce0142034c0510a0e499c089830d164601441cd819501a22ccc33588e10c0255942a1907f00d2132c2d291510abe12dc0cd88a5114e128c41282671466043449b81250759044e0a481f903d61dfc02840d1a3ca014608980d10bc21f94028411380a2048c37880d10fca052472d85f106b20654089830d02b22c9c2cf81712126416c3b480d3092a128c1888b2303722c820b8c0510a9a3fc4843806882b301443f2867d0291044e02887e502921bac9ad812301a201443f2814906b2071c8498897109a223481485f1032a396caff8113174a53442cf8e9b01a60c44128849503722e82091c0d100a201345d8830d0fca178459940d182e201440ac8003025e223c429860101a24344660812325a905c60288159000604bc44781ff10a605c42ef932925aa0d7c0ee82cf032201440ac8003025e223c0b8885326523c240c2419182b201440b885df0de244dc2a4417180a20564001812f1fbe0adc65183a5057601a20acc051029200540ac804d083e51fc660819518f243b42518895112e1d8c42686af02e21cd42e9949729c105c64b590ff00d2166c2cf922319450566028804d02b2014400a8149083e0654a3f8c7f094626b40a181f502e201a409695ff034618a482d81290b36019a0b8d08720de07820acc051002a052420f819528fe050c0fa90ed0cca225472987630b3657dc0338520822701341664051822606540ac80d10292331c0b88cbf002a142c0b88015197e05640688cc70226065463e9567194e01449a3922306f105c60ac80d1198e05240898195175e26ac4d395ff183a578c0b1c241046e23945c081dd010a00dc0c8841482b32ebc0ac8cbf1a9a578a0acc113032a18f4a3f8c7d06da058c0b88ca71a660564ab393071072331c01b83230e1a1d24330802482e318f400a8113032a01442c98503275e4ed416b8cc682c718f400a8113032a21b4432883f115205640288fdf0b26140c9118c1d198e0c0c498415998fa18f40898195194e34ccab38cc71e1256642668c8c816302c42fb9332822757fc5d781131e123232089c15901a2331c0898ca70b3e141c73a82a7183a0ac437e8149099a150401b9577197e177c45d895a82b3107c1ac4113975e044caf1411b838a4e42089d3ef00a301442d885b30b6a040e0c18593100a3ffc4ca405180a2107c15380d1014a1362028c06902060af437186df0db21b944d581950306164c58f8209100a3ffc24580dd1c9e01440c3836d0226331c3548cbe8207046c3b88baf0306164c827923b020645ba08dc771083e0a9c06884d882071324663859b032a0564272810328fe046a0acccc7197e0654332859b00d21bec39b88a503fe229c264815902c600dc2f295b1126e08ac9368c1c82c71b740b1848f03e1058e372918e82b3331c65f81950cca166c03486fb0e6e2294081814902460c3459888530dca1b8496a8cbf266648ec0c19198824707ac2a44103832a0524663859b09ba040c01b8e7907260c3424a835f02e24e54598410389ca14c437289ab0246124c08181592bc61b94370849c82b327bc9e0830482471b84a4441038992166c66381950236040c3708baf061a5124598411b994e34cc98e8cbe80430cc415b80210701045e15e846c822713ac45f811a8223022c05080a7036e05fc0bd865a81af465c80e8d16818f059c00840c3809a030c38280c717a2035c3b781170222107c5fa41118e0a29f4388870d006e1c3c5ef8b9b0bba0acca468baf178212d414382a723ee02ac330875881af1c14388870d006e031c2148a7d17a21c3c5ef8b9b01861b6c06b8b09052a04445e08113107621e4358866104a6135432b83df17d5044e53e8295006e213c3df88552206088caa98bf503ba47f40554111852a12b41b18bf510ee21e441287bf10aa415c111955306be077484b40d78e0a031c5e880c30e1e1c145ef870d006e1b6c36f80d717ea12b45e08111015647ec3a091d882231c1453e870d006e1c3c5ef84cb0e222e6c973949b0e79035e3828a7d0e222e6c386803728fe1aac5e08d4d015613bc16c40c7818e030c08880d70e0a135ca7c86ab0e0a1c3ca5086df209e05d4186953b2b69035e08880c701ae1c14386803701861c4438786ef0dbe353426b93df0226359c6828d83094618bcada41138cc6179408982b110c2220c434885f260e554c8894113988e31440098c28822351fc06b40c781ae1c140638d410e0a107c74c40c781ae1c1438680370e221c3c37786df018e04546348d690562132c0888dad0bca218444188690fc641f4188830509ae51fc1158d8725a23422088c70514920634ab540c7818e035e36990350e0a030c06b8ae10e1e35643888c5b0e1a00dc36f873319ee) (ReplayFast.packedGroup 6 0x1a4400a40d18dd6013400181ee80ef387c15382ab1e960a8c36a800d029603740a68199023e1bac0fc850f0e5e1b5c19b8f35001601dc2ab8dff1bba38e46f78e2103b202d478a8167062612643098dbd020a03a41ad4077854e022a031c00b0dd61bb429383e90fa605aa028c43d2735010636a86d300ee17f2006ce1f1bde0cdc710819f0dd2003401b80510daa022c120829f01a2036476180810b864474aec8e3d25722f340868e091b9237fc031861d0082038c717835301a619b433b8db081a709ec06c850f0ebe0d5421e8843086615bc2da88891c750346006808b1c3e0cdc0288f4b0da61b6449f844b23f60202045c6eb0dd20faa040c6e90d3e456471e400d801a111c001400d80a2022c00686ed009a0a4437586d50dae364c6948d8f088622543b180d321f235bc19c8cf0801b020436a804d00a2022c581911d1e961bac06883491c7a037c95c8e0904f2187471791ed06a6039c07f89f71f1e0fd481c81991c7236f46f7800d0cda19dc6ce40e7809a0d2471e861d1c5e09e437580e701ee081c37581130cd62b7a089c6eb15c503de62e866b18b1039e71a83d506a61cbc1648bcd1b92039c0868dff01ee36f49a483f907e605442349148821b1bac38b40f7837e087410591a881bf122424583ab1c5e1874704821905c2387a068c6eb0dda013402880810de61b540458b030c7a143c14886d30dae05f4aec8e310cae11ac3308675092238d41d58e2f0a6e0d1c2a180d10e3a20044478895102220943b1841d17b643dc89c40818daa0134028808b1606447431e850f0da61b5c0408e3d0cea1a9c9318491091a38d423583ab1c5e14dc718834701a22004408841b08822f346e440d19c5e14a40ae8de68103177437986d50dda0134028808b160644747a5850f05221cbc06894ad111e214c06f80810cd628049bf8bd319ae12541af830d08d2095c5aa40818dda1ba43b7830d16a209540408dfe81bf40c40ee85c681a31b5433086570de61cbc37586ed01a210f4306836b007238a4309834d1fb5034602680d1111e110a068c6d50cc2195c379804d16064474148872f10a60344120825704aa37246ff80412572382403182790c3a38bc24480810cd628049bf84951d3a0d7c0cc84692692278455a40818dd202043b740d190a61b54026872f0dd203443b7830d170a2d0487685a701a62daa068c04d0dd619ac05a8a3a81171bb402680510dd61a7c71e83dd0116105c6ff80d101be000c097888f10a607fc1ce80f7015607ac0a040f78bba08ac39786730cc619349948c091a16103c1af81ed08ce095c5c240df821a19cc3318d9c81a3013434f8e3d0dd6034407b8d8c81a3105c6ff822b0dda013434f8e3d07ba0a443978003025e223c42981ff12d24ca470691d306be03442078bcd08cd022e02886ed009a1a7c71e83dd1e960a443758e0f0116037c0558d8d1b4a368418686f121da28045bc888f092a097467d85e9124e4e5206fc04d0dd6037c07bcf831b1d037e376804d07ba000c097888f10a638340688641000604bc44788530c0a0774994835f03fe0b3a068cd01165a33f2045c04d0dd6022c33986631b3a3024001812f111e214ca1d811481171bcc707804d0dd602ac08680030bba04bc447885304ba037c07b80d1022646cc04541139a0619ac68340f7800602ac18682c91c1e09fc7049137045d034606e80d101ee372206fced50115034613a80dd01be227c51d408b8dd60134086808b099a0342086c50d1b29034605586f300061774097888d0fd20b04818408b9b0a19ac6c040518dd61b541538051011e022c83d92cd01a237fc7078dc9009a092411f890b123a240c3398e3c80a3014407d872f02260474086934910e60a040eb410d81b625fc08683aa823b01440ae811300a203ec36986d71ede28c429b897f0f3901ee0aa815b00f5044e02880fb0226036446a833c822701440a686d30db21b5c0b387710a75043644084910d7501a671a8dbd021a002a028c051054e1bac37486ed00d20aac7a5811f03f2044c0058dbd13c237fc01d8383016a000c55d85551bde57ac8a541138ac23d2c36986d90dae3d04917879c821b379c8ab83e51c51034615386eb0dd24b344f88dfe80d31b6402882f521410146034805104fe084c00e80310ac21bac376800b073e38a46de875707b638ba034c27f0da61b5c3dd80fb003a00a403f8217029e42a41e0832480a309fc10b82dd12f1002e028937b00a2533403481490016305c068810d001632ec02886e926b6328464395650a8650cc188948b069e175a034c00b182e0344028839b001632ec37e80512aca150c0ca800b19761ba49ad943319420c444a6948b0a3d002e034800b08e2002c30b80d10226014473482f709fa0142005c051291605640898171032a04740c88f09033631e46398b9f18de17942cf84cd001651020cdc0512aca150c06881130c2e39a40ca811d0336328c2cf955d0a8d066e0ca85e50132141a0c8d26100a105660898171032a047402886e918320564606956726b6304a0b8c11d00a249840c88c130b3e01449308191182604740b88673073605242ee86f92646104ca458c0c832304740b8867300a201a4283839b02920a9c3ac417180a2044c283839b0292498460c8ca31e1232242668541015505660ca811d00d251fc28581488247)) (q (ReplayFast.packedGroup 6 0x884075803b013a143c01c91c30c2638c402c8062813b00140208dfe80e300140388dbd1bfe38e4017809c80e3002c02e800500021cbc37586ed1b7a017c70c8dff044203ac01d80d10fde38a4ade8a9b01a6086c03886170906000470c876b0eda432c3bc8e33013638246e4828b0c5a03e42608e3d01ba38c41378199239d034e24180011c32467493d83cd23da14bc71d80311c624824a08847707523822068c0011c32088437586ed0732117421e86471b91027600580010dd61bb41f383e11c46384c1cc845d044210f43238dc480ef002c2ab8f7a805f120c397800b00f60f4c017850f00b200e4309406f800203ac0708dc280bb000419f404780ee36dc0238db2800b003402e83d500021cbc37580051f1e36f470c803d00de184c7608e090f7a1dcc3ea80011c321bac7608e0904d6087c0759195053101be02e800507ea38e401c850f1c3e1bac03784bf105901be00083f51c723e3c6de8e1901d6185c28b810500de3772002c05d07aa387c3978dbd08120594309800502be3772043c0010dd60724170828501033ab40fc4005800a0b241748dee800b38bc040800521823822002c0011c3203ac97b876b0d1238ec3c98105043e00148d78e3d22e23882040c6d50da653743b3863680df1bac3c081f905ea0904000806f067e143c21080391c0a1cac70b406f8002054c19f405d8016204c00580010dd61b4c2418dbd1c32017c03d80eb1c7207e425f8241079a0f2c28785270a5e38ec6ee81ab00ba18b4704821f00de11dc71884c104c20d246ec83010e9501be13582ea80bb06ac0008e1901d6017c39786d50da638f4319826f08fe017405f8613208e51f2031c6eb0dda0d3422883a0805f1bac37683ef1145003602d80010dd61bb40fc84bf237e0e8422e88d88003003400080631b7a111c5de400180c6003400086d50da600bcaa38dbd003e40ea017c06f00c6003400092a31c5e36f499d914f0d7200ba037c063001a002c000806f1b7a03ec8c3807f1c52007c1e78e2f07b2484c71c406f80c6003436a86d30c6653746de80fb00fe007c04e40638dda000400686e90016021c03189e700f60202031c001001a021c820872f00de018c1fe406f80020034037800b0dd61ba437683990ada0fa2043c00d0016000437486ed1c5e0f84040c56d1c7101ee1f38e2880ef00f401d8df480c73db4231404f9c1e091c6ff402f80161cbc37586ed1c6a36f41eb8e29073200bc57f804f08c900367a5800c80bb015c95f40418dd61ba4376837f241e05cc0f583851ab1003606880630019005e6de88871b91003603b80d1010e000436a86d3088e01ec06c80411c76005c006845500b901ee04582a70daa2c0c36c893f0c6a0664369873312223ba43a58e21042e06c40da807a80ef034404383d50daa1b4c0458e2f088e0904153829f010224fc03b86170c6e537488a82850d4a00c40de8e0f12221d2c2dc8e21087638c49db87cb13ad0206068808b053e111c04380010e5e1ba436b8081042e537434d848d0926161c09b8e3a81030344045829f054e021c36a86d30c6e3f3404040d1888e021c00080d106be1bb402681a30dd6000c1c286d90dae034c24a905b28d20032069c4072426100a068c6ed009a068c3758003070a034c6888d3101a2169431540d38dda1bac0018385009a068c390888f104a1b6436b876521ee51a46a340d18dda013437580030db234446988bc92a8225ac186866106222d2ca6e86bb23f60f72043c0d1010e022c36c8e1f066e47ea068c6eb07aa00043768e1f066e0bd47108def0006067c1c28e3907f20fc46de8b971c51021e1ea8001010e04b470f8e3907f20fc40af8def1b7a38a46ee803d13d9021e04382a70029021e04386d307861644040408780c6022c14f86d901ba01dc7ec807701160a7c06e86d50da61b64352863311aa0cf417a8f5880f737746f18e0921f609dc18d40778da6437417f808080c70a9404540418daa04aa00bc6d50da61b6436b842f1d5d003637586e9101500062238077001a1b547a580411dde5624000927726920a0c5b440018dd601040fc801700ee003428786e90dda1b5c0318dff0706076400186f121da20bc446807b20520f541e294b90b36423433d855313164164189831508e638b40008dba80f7002c2aa8e3880c756242b0916d010e002a020c00d0082018c28786d71b72158403d40638082018c2b08f6280c701047a5800d0dae3cd449f404180820a9414f80170e663d2c03b800d0dd2034449f814d098a38d41b680d3078e037c0318e3681bf1cbc17940d380161b5436980d30c6d0346005800d0daa1b4c06f4041853e005c3998f4b00ee003436a86d30082002c068893f01bf0f24747863729123e04069cbbd1bcd034670f800b054a036426285571c72059c043cde70a4e38da020c2a5008200247a580df050a17a2020c01700ee003436a86d904fa21ec5b486611e6e40aa00bcf4b00ee003414886eb0daa034414f82a501ce034c0018d9d18ba1bdc020887b002e2da2020cf4b01a2003414f82a501ce034c043893f0daa00242f4828516d2010424690d4810f1cbc04340e78da62a0a069c0d31c3d037e00686d50da61b5c79a82d281a71ba403b86eb1b3e302c57a81eb01a20a9436c8337066a37fa068c6eb0dd207e406883831be20cdc955800d2362) (q (ReplayFast.packedGroup 6 0x2c01c8d830076361c2518942807740bc50782a7067e029418f8686807304a48178beb006a35d40078a0b141e08dc11a81631b0e0a9c7564035a05e353420f8d871b0600d40078ced0946283cafb887520523e9c6a780390aba00da01cc035205e353420f8d87001e33b42518d832bee21d4814887910aa21dc0ff8ad92aa63c046284035a05e107c6c3802302523c2419180c308460cfc3a49205052219842cd887e803f17c48bb84e7069a10b400f823905cd00be2f882d0803312bc1c6401791aa080a007c00120690036205840d0e4a0eec1d040078bee1a4c35086c50cb100161428f1e8003001470f8161001e003400086bf000e1cbc37486ed1c7a386471a86130d5a00e42879324801f005c0078007000a1cbc1fb8e2f1bba4a9c3094017a02a0012006c00d000a387c0b0816702b61cbc3098e391bba144c71d400d801a003e002933b000a387c0b0939e801b001403e80011e9604d2003ce1f000a059c71c4005800e003400c800500021cbc36186bd12fe12ec01740078db20c1c00c8007106a003c00c80070b0a00340028017096a56aca9c887d003e01b419d4017800e003c7d180190b0a122c0d8808d001a001400086d310fa4aec0798101244d003e00c80070b0a122c006800500021cbc375800f04ca236425f8781086620c440a400f8032001c43e80190da606c4046800d000a000427987890029001e003808d001a006400280010d861af425d82890111001e36c800f0daa1b4c00386370032197401d86950609001e00280010d7a0014006800709760064242872f0db20a340178035011e005a01ac72f0032001c2428005001a12ec0178188801f36f400680071f1e000470c803d000a003400086bd07aa03ac027800f00e900be3a2828f0171003e3b98007001e0014000800d0d7a0a341f783f5117212ec00c848f266a010400c400f9c121f5400286ab01d609ac14e400d800a000436186d3001a150c37686e919021b5c00c800b1b7a0f84007802f0a79003e00786ed0dd2320429a8dd102ae386a006cdbd001a006471c86e90dda149c2b6400d801a002c37586ed07321fba006c00b0fde10f400086eb0dda00d4709800708ba37140068df90482093c0fe8df6801b00047098221001a37da01ac0070dd21bb4375872f043638e400c856d0a56001400084b908a2117403786bd1c323774718880d08ea388413681a9076e00346ff40198da61b5c01a8047003214dc0a34019808e00d40058dbd003201ec71c401980b2011c71d80351b7a001c00086eb0dda0e6422e834b0fa6509402a805b00ba01dc6e38dd3003237aa02ecdfb001e372a02dc2211bfd013e10f82211c1234646ff4047806a36f470f8e3b0dd21bb42b6815f0a1e05946f781a101d21cbc3098ddd2a061e4c3c340359c3e36f400380351c760fec1fa83d502be05943978e2f1c523774309847b0a3601ca01dc0010d7a001201ace3b1bde173471c400f8dd21bb4640850f0071001e00280010d8500160008e19006a003c0238007000a00ec6de8e3500022c5c6f480010dd607e475681bd0c2e01e43b590cb041a382201ac00700b236f410f8e08801f001400086eb009e07e40e59109048246fc02d800f1c2a36d46e180351c21003e007804f039646fc02d86eb03f209048848007000a36f410f8e031b82380401ac44507ca4a4a007c04f221200140e591bf00b600d437581f90482001c000805d01ca36f439784690dd61bb402f8e031c4a09acade83d5001e01d202fce2901da1db43bc91ad1b9101760008e151b6a370c70884f501d9013e0008e19007736f40038e09008e001c4f08dff0076185c0028e330f6e432c3bc876b0f7a0f540388e3500c603b48ef4047800e00140008dbd1c3238d47048b1704d6087c08a86ad1c7a01a41ea80471eee38c40278dff23521dcc3ea824d0531013e37581f9221209046e485a321fa0742023c0011c32087c58b8e0f009e070c00087c51c31001e00280010dd61ba41008047257236f470c8e35009e01746ff825f04420e0c5328a6114be1ab4003405d80021bac0e48080809f1bac12081f9009d011e6de804700ba0164002805e80e300146f3405f8dd607e430b94dd0cc238d4717808b1bfe0134110803b016a550416d404780b20014375862d1b7a38d471e805f0d5a04541108e1f1bfe37a402387dd2202021c7148dc91c4201c46ee405d9b7a01747174071888a06a41ba405d80b2185c00280011c6a379c0058407008e09946ff8fa30076026c7189121104101660008e18808f016c95f40418db21dc200bc089060d0016002800100ba01c41ea804107ea0fec0238e291b7a38646ff8e2f01361dac3ff80170a1e3de48bf861708f611f471d91711c79005e03883d5008236f400283fb008e000470c8dff01361dac3ff822101d60fd4717805d00b230140658e3d0ea23824145824b01f2005c1278dc880b30fd471783fb1c520d0c1ea8e3b08f60ec428d8ddd02be387a020c0050daa1b4c36c86e90dae01642418481090e121475786570a6e1d1c71c812d026e01046fe405980b238e204dc2210279016603883d5000a01641f780471b7a37fc0008e19044203ac03a876d0ef201747a5806301f22352031cdff0002386437586e904ca37241c184e1087a026a02ccdbd00e20f5400280010e5e38646ff84091c5e) (ReplayFast.packedGroup 6 0x22e04587e5001e023c00b85930306024c3b483110612064c88480088127166c2d29223158d023e0459093112e21344469029111e20e441287e5001e2aac469859f1d363ad48f58769092e12940cf827b017e1e947d68f091575022e3f285530a9a2aec8438ac68113569c8ad40878aa617d2021c05f002d00be021802e81030d94005407f98d23194ab38c2880f336bc6218d6680ef01e403f8015001e01da03cc0510b3201e203fc109144a0c8c1ca807e80eb01d49ae407f80fe28940c68d970646366c00b800f034e33dc62d84a326ba0a9414f8ae115ba00dc3868f990e92166c2de8661004a20e4943407f8bce042203dc323061101de6cf807719ee289403d805f002e051478491f11a5e029418f86872592002a03dc2a700be051203ccae117ea2894aff8c5b29ea239421a823711b608d45c080a70f6643bc0428127066e230a03bc59b0b4a042c9118d5880eb24fc12c844a80e30444ac8406f8a1e0134001807118ba289c67c86f700de1c744478895112e209441c8763109a563487c938d22d63e0c33386690b3606840778559068a02fc69887a1108216bc84191472bf501be2a1855300de34c2038c26300e2199404b859b0b3e01ce911801680e3150c2a98ccd00df1374468406d802e1a0c748406b8cca55040968cdb09461ee2034c23324d9018e84782b706ba4a02015cb570eb62f9a000c0010055017e000935a80bb0004373405b86ca514202ad3611de101460008730809f2334001404b809a43b4368871e808f005c02690f71d6a0b2a01cc435002d000e00090350006138201ad44f002d00460009080800700d4001804d0016004462e85572046223c01c80ad057234c472785f5007f060c00b403980160134811888f104a1f640048cf903ba29040908f0926ca00fc698401180163c242ab9093111a40a40078039002100fe4498016802300041cc80090e36002c25e801107d21fcc05e856d02ca149c296852510ce410c0fd80532696167c00b4035806a002a01dc001007500d6001804d17ee43b44478825006900e600082a70c3600e201ac0010e623c249ad8599006a2f2201cd35b002d00d600b889317710046063803f006a4cec008815b007100fe0b0804b09a201fa01cceb71e163b6479f803f01c6067405d81bb04821eac270877900a100d62ab800a80474cec008815b02c23b6479f8f0b1d6e00fc071819d020a02ec18690bc800b0a6c00240178046005cab285430072002c01a926720fe50cc6878311093e04fc0b64035806a011c00b907f158a008c01c800b071205b400b40358046005c01a8039001641fc61e838902d9011e0238017006a41fc17d92ef024609a2023c0230072002c1b284f1087a005c01a817910520bec3b183410522011c1cc804f054e4bbc0fc889d026214147a6404f804610f401c800b097a127c7dc40478046005c01a803900160e6c977889d1ee6081c76e8d7a80831cb400540238002010400b8039001640d46658047073633948f283690046013c66c82fb084e4bbc673404fa0fe005a023c001002e40d4675907f0002005c81a80390016336417d94332b0a0c441a880228083499c00b4039a3ae005a01ad37b002d006633280aa802f00d43f295ff0032013c01c8041006a013401190ed002e225458a8a890ec6577c1b1866b184651c46264017802e013c01c8055008e2f94a8a8bc6808f015400c8017008e00e401a804f10560774020804d0046016c6ab8bd516022f9407e82011e45016e00b8a7480ab005c53a8039006a006402680230cd6005c02086f123822c0200cc017006a013401c8041008e1adc5f44017861a011c01c8035009e20ac02090af009a008c37887d716d61c7c44a8763002e552402a8b670aa654545a440179cb612542518b39070e02a484f8019002d015601a86f1056a1abc193858f16cd013e01c8047008200d4026802300160bf4027805516d657fc58a805903ba47f202cc6f10e3e2234814898f112e21343f088950ec6223c3ec84a70aae2904a218a01214e176433887350b4a01ac42340558072010401a804d05fa0c34027c00b006a071c53a8b011e5e2fa2023c039002a0106a3f8041008e2aa2020c035009a008c6a690ed111a40a444a8763008251fc0a181f503e6107c3788047136e33a430f88b72bee339c1888e7d119223fa023c035009a008c6a690ed112a1d8c02084a32bf2011c6a5812d20b1011e6a68041006a013401190ed112a1d8cafc84a32a9235e4503855c8083353401a841f17d251fc6758a09022a050c0fa81f303ba090402680230de23604876888f112a223444b881903fe218c814884d008235ec7848d230aa63bc409281211ff600cc464800b1cfa077c90a83650b56245a020cf1d1e02313a01dd03509c100e658d8035009a008c378803b1ae61c7c44a888d0ec640a401c80350de235c4afc8b2d116e57dc672803d85220c4424a9018807300d4026802313fe08dc5c080851ade00e475c889a807700d40268023054e3c2468e855318c500e62ff8001006208f481a84e6806b2fac01a8d750d0a003c67680351aea00e41b3902f0076361c25084f90a3a3794148809325da360c332935d004500ee0078ced006a35d401c8367205e2fac1538f091a4a108c24f87df024237940498377031d00e6094800f19da00d46ba95ff18a2)))) (q (q (ReplayFast.packedGroup 6 0x8dca249333008a3ab408b857f00a101161528049127d00f62708005abfe0012011d0af062d001e25e8fca800b01140058f090aae00ac002803d0bee1c6c1508007097a028c2b6802305bd001e015919306be01140058f090aae1c8c4469029111e20940038661009616a4023404b8056396c1b94045805651c472d85f7008a3ebc5f340458056390c2fb82a1119251c4883805f09cd00f601585f71c863a1c1509577220d00ae01e95450096022c026803d2bfe015400a802b1c86013c8768895111a1d8c81480450cca510c75a800b002e51c44648060808b022c026803d2bfe015400a804b009e43b44478839104a00ac721841f00b21f1ca3888c9262204b41af8061002e35ac53f804480c3164c5ab8c2111150166045804d007a57fc02a80150096013c0158e4303ba17bc1da841f28fe435c00590ed111a40a444787d90de201646138cd30562290409093650126005c441940d0c7e3ad202cd0ed112e213424f81df1d36166c0338016809f00ac72181dd083e013c5a791851a861c7ca3f8ef1111e342c090882526ca01b400b404f9c8607cc2f783b5009e1f1ca389311025a0d7c391888f112a225c40c88250ec621343d7938d094643e4a60886b0b360a4400b840f25b20464828404f8e36002c83784a71fe6408c14b8293112a223444b87630fc2213417285d30bb206840dd87b10f521fc4197831900c2211c4c1404b8116013401e95ff00aa0054015871b083e1dbc02585530e46223c44a888d112e20943b19029109a013c4ac8b9d0dee016400590a7094e510c7f982e50bb219a414b81a1065e1e1a02cc7c726223ac45f0404f8cca510c00587c728e2089a025c03d002a1c6c20f876f01160134aff80550056390c0f98bd30096199444a95410ec62f14a218fa5001500ae015812d0f8e5382015c0ab083e319c38f8897109a22343f088950ec6223c412802b0016013c0ee80591de20484161806b214e129ca218ff30bb209bc4d48297034206ec3d4832f134625ea035c41f28fe024c1788d0280b3013c0ee800b1a7634fc02c8c348057319c38f8897109a223c41287c728e201ac69d8d3f19a2277c015942f271901ae988835f28e21f1c0359057002e27d401540739f4a07247914055802a00f4a3f814303ba013420f8443111e021caff808b00e602ac047855300a9023eaff8087007a005420f804d088651fc0a181dd011601cc0558c610586223c09080931106176c0268443111e209401e8553249d01ce630807308ae154c77881210586024c2548cfd1b5257b40474093899a023e9b2801680e7110c4469029112a1d8c04780932ade3e9c2cd859f00e609a2049c5530886225c42688950ec628dc1d98d00811f187c54287eb2a1d021e00a804d088622543b188632bfe00f4045841f07ba021ca3f808f2b1a34ec8428d34811f333c8428cd0810f30ec6198c350c3e30da037d58d2bf2558a036c893001601ae3e39311025a3ce2022d18d01ad00f6aff80150fca01b48768897109a223c022803d1b2a01ac00b859f00de34ac8d39087044901be3f28553010e0dba035c7e5007a0134022806d1b2a01bc188885900d61b946c69189244901be876888d20521f9484d896b0b36488c6aa403d8fca01b4876888d20522254431804d008a022c38d806f002e164c610803d09da3c746c781831ffe01ac18888d521362024138406b8306201442c840504760c2437286df0692084491280651c9e08b201ed0ed111a40a444a87630de22cb4afb88b7007a01aa037c7e5000601b4876888d2052223c0228eb528261994188823b00de002467a808f03f657b437281391a5901be3f28087234e34b2036c045009a1f946cc8d9d012e024c00b95ff18ba521c447883900da021c8d38d3080db1f9467c806f00d9025e3f2804d03dd024e7ef85930fca013462e81ef290e025c05691a71a62156c0c194831ab6024c8024097808a01343f28d9d18ba521c6cc8a2719f201bc096820480db01b46ad40939012040a035c7e500de01aa022c04d0fca0054120800f0126014478482a70b26005c04b8c5d144e366467c8d310dee154c2668721111e209441c90a521ee3d44afd8107008a0d842d081770f461e9c17c875d0bda106204bc8bb2825024e00a800f297a0022047c8910fca167c1d294091c0e023c8438cdb08263552047cd2b08263332045c08f009a29a4784808b083e0454047804d012623742a9872328fe081455a4093811e0134561408f8116023c12080931a9a107c8768115112a22343b190290136025cac6809d2bee172c20088c7234e232a04ecabd234e2aba04bc08f0116353420f81150126199404b409b8116023c6a690ed111a40a420f8115012655bc04bcf091579024e045808f1a9a022c04985532126225c42688950ec6023c20f8115012e235c1d98aae812f1bc42a99093111a40a4047808b083e04544c78093112a1d8c12095f92ade57dc45b8b2d118e16ac255826d05d5023e0478093a8fe022a047c08f0aa6424c447888d112e209441c9029109a024c00b859f21ee3eb4af4940d1d363ad48f587690f4a069423c843f04f603c446380be8127022c0448142811f022c0a1809314e200540448017011e0e2c00540898b26060c04440939e120752047c5572126225c426808b0b3e547caa28aa681171f94045804d15c5) (ReplayFast.packedGroup 6 0x2fe002806e817b167c2ce806a816313342ea409b8ade171204cc56f086d020e2b78438802f162400b40758b16005a037c58d002d018e215801680b716c400b40578b6a005a023c593002d00d62728016804b1bec2274021a30602c200cc057071d004e8c18806802341dc06a400b801e0044012870d23de0044139876f014e02f401e801900ee177c499800b00422c3c436881f10d60d7c06f9087016a004c79580168043004405380bd007a02fc2098020804b0044139876f014e128c05e803d003201dc2ef80bf006e1a74010c075002d00660088019006e1c348f78011003200dc38680a7017a09cc3b780bf09460c8c902832926ba112c2cd82a5127e00942de8187107203a200cc0a7008e004400c80c304e61dbc05e803d0cc6179401080990135008630b82730041006600882730ede02f401e86630bca421c05a80130069004607e8011002e03fc02f4011803200440534019887a018c02f803700b601dc053801901be128c2ca4019814e017c355805b00ee02f401e80190bbe421c05a86fb0772005c031808310ea01ba031c0a7020a1aac0319087016a017c07b835f24be150c08040f780be016c03b86ab00c6421c05a86fb017a03dc01e410580be016c03b80a7012e02f401e84a3075d0406251846080c719840b7801880b7017c05f8101014e00243b781050bde02f401e8019020e026c456806303b6025c02d80170542046202dc0bf082654fc05a810300164bcc8db805a820f02f401e85ef0ede029c05f86fd0aba02d425185a508c22cf41bf89450015041608080a71a9a00f402380370bca017c335809900de026c43b83bd10e9040e10787c6820300243b7805f020248ac00b40ff81fe02f401e410181fe353401e40ffaace029ca3f80ff012e13342cf80770bbe040404d86fd1262078c452822b1072220ca6d95e88203199415b831d28c648fc0ba868f016903feab391a7014d02f605e80fd80121dba05ec0bf086a005c11b8241017a353403b8b81031a2394042805f03ba167c01b9021082903ee37191e281f3027403685a517f23e9c072866102de00f203ac187064601d2041d02910ba020a07bc5df0c060e8c428840f2052492c5d540efa0f628e206ec0ef011d014e15f8196801b0efc006400980120a9c20f800f067e48041cb926f01f2500446c91c72531002606e803d046e037401e805125ae0a9c20f826104be014c004805308b21e045d440ddaa460a9c31e80dd0d864b5c25984bb1e3247c206ec79f2a461a2c96b92010966037415380a480ff00f400583671c8e005c26f81830235000e001807e80ef000c03b40f3800610a2078c003159503be00192fa813f000c04f40ed80060b12075c003035d03a600184b0806f000c01b40e780060e0a072c00309c5038e001837a81c3000c1bc40df800630c206dc00306d9035e001914081a7000c8ac40d1800654ea065c003021d031e00189c6817f000c4ab40bd8006254205dc003149d02e60018d68816b000c5ef40ad80063352055c003185102a60018b42814f000c5e040a38006338204ec0031a11026e0018b9a812f000c5e8409380062bd2047c00316a5022e0018b828113000c5c340878006245203cc0031b6101b60018d0c80d7000c6b64067800631b2030c0031a89017e0018c0a80b3000c58e4055800631a2027c003156501360018b608097000c58440498006299a023c00314f901160018d40807b000c02f8017007a36bca0c800f1a0a0114005849f259234f48438d670a9656d40ba9152808b000c0228a45009a201402382a7014a1a1a023c047005a0122023c003008a003c6828dad094601348a98d3d15da00f46d7805f283202ac02382b1002e2914025805506220c1c15f804e80ab1bf44a687190a8a443a027c003067e0c1c18486e3082e270c8398121058e01da026c003001e341401e8daf00be5064023801702ea05fc0268d3d08220c442c0804a809b000c0228a450572029c0248fb68097000c6d684a3007a36bc37e80ab09e2133494f883b107e20e449b88ab1092176c39b85d30cc24564a2f879a8093000c02f8017008a011c01e8daf148a0074018823b119e0c440ba80790822421c69e404780063194001946302ea0c7493682b700be005c022803d1b5e11c417a82bb1ace0d5c32186fb0e2a0bb445a813b179a3c9c15c879a808b000ca5f403d8006017c00b8a45002a003c6828045007a3c2469e80c3240a03542cd86e3057e4b245f3800a808b179c00a403d800601dc001803d0076122c00a848521aa032452280db0b7a124c24780d90c9e0aa436e870d01861d0c04f403d8006005400b80ab148a003c682832326ba24fc7848ec315da34f43cd84248077481478480c28057000c6328c690cca31b200cc003181600643b7401f8302005a002c4df002d000e026800f007600ac00180051056353400f83a7166d00ee0158003000a20ac6a68088800b001401d4023850a074c10a4005805600141538237260a1f443d98009886a236a002c02b046e00140458435088622543e088e500124c143d988da8013077411b82410c7a0a4414f825b044608a436483370ea63e4a001c0092bfe000a004c00500561c6c2f88d4d05fa008c1c8857505de0a841478962800b003c01e802b230608dc002927f010900160158009000a460c2fb84bf117a)) (q (ReplayFast.packedGroup 6 0x3c240478043099a57fc02c804b0a820122006c00b0002003c068400b8002002c00780a880170004001808900863c240478015001601dc35b808b0022003407840118b3e49542a3835f01ed0036000801500061adc2f88f092bfe021c58c91fd0c1e0a841be820301ea0c7ca3a80730ae9002e0008043000602242cf8f09011e133400a95ff00b2002c1b592551632012c006808b1fce01242a08036801b3c240008b19002a000c02180890b3e57fc02c86fd1cf200dc2fb945f0cc24172005c08f009a03c42ce8576801312f407381f91ec1001689180cd0029000e021800b081e3c2406195ff0002005419191d5240a02cc22580512b2a4d7400686510006413c322805d0316117c9a485330a4605aa001c00126ba0a4478480c323aa19840048005000657fc15781cd006e01dc2ee86b110ee214c4418a3b0e0203aa006c0fb0cb9002e0008f09000a030c8ea95990cc220f49ae876305221ac4004c27301d1001626680dc8007000419980148003000c0008711056e0042000c0030646001431e80030476445401d8003001e56149ae829f054a001431e823b2b2a09cc00085bd001224fc261817b1e1201ec07089c302c20594099800c801309cc2258493091e1b7438680c3015e027a002c003000200f403892cd0319000e0078009000201dc009803d0bbe000c023803f000a2014a318fff006a228400b8311003201d4037859b09921b944ad830b04564f9400582b10055006600b8311000600fc02388051ffe518c009803d000a103c048948528c24f3c46a803700c6122c027801f0dba1b84467934f0c75005e009803d0006011c01f80052b2a0c1c372806f002e013c207859b282e00da009c0390007004c00182370c1648ec18480910041000e004803d001e000c00980050032518c02a4019813a104c2cf800100ee177c37e80190d9e0abc9858307107e0c4445594d08007003c0028013004a00f4332800100ee177c2cf9567008a028c84380ad099a000c11581e32afe1f2405540038b3e1aac184830b06220abc15b895b0dfa000a022d5670d56134c37d80f9114a07fc441935f0c9100963558013046e48ec066830900431b8c05b4013801205d4002800100ee57fc0058013007a177c007803d0b3e000c37e82b10032559c33289310d1e22940518839210e4a7c0564019813a104c8cd8025099a02e48438044802757fc002859f02f605d411b8019099e54742078661246220fc45587370ae200dc5c080128033002400795ff000a167c188817f011a000403b88e5004202dc0ee803716fe1b841f188c5114a006406b94ea800b002402d804700ae003c02980bb00022014a318fff006a013c372800506161f6c070823307861e62027c047100a3ffc01a808528c601bc00b948528c208b424580310bf254048c74035806a013c00b405b80ae003c0368101000201dc02d803d0bbe104ca31806700160ac4034908700c2038c26694c11036213c413874f1e6101a605e806b01da1a0202dc05700a608dc010830880af003c029800102f600fc02b82370bee004c999865d0142145425f959080af00fc0ba800f00da04040008077007a015c84380bd00d601fc8a1951680af01b403080e30161014e034805b008e00fc01b800100ee10f400480790202014c01e80d300ae24b420780bf01c5016e02d803d0012014e0008077001e01b401b85dd017601e4080805310ee214c3018f0901c5014e11b80530d5e43e433082910f661c2a02dc05b00d3003c036405b8002104c00480578c7a01dc01b85dd00f2040406988988003000406c404f80ae016c4ca4001883e02940058d4d007a51fc000859b09d2421c02780db00d2104c0809417006e1f1c847810280d30274063806d0206199401b80e50bca1be4452810503fe0252027c0a5000213a4843947f083e353401e800b009e104c04e806d0cca0aec05586fd019e00dc2f28104809f029400084e9210e3534a3f80990b36002c20f804f24da518c118817b2c1e026c2478485200639dc069404f807a013c01b80d30bca15c4a0b810522321334030404f8f8e013c03480612ace0112034c081232e47e4a60404f81b603f2000cf0928fe107c052800b1a9a00f400086df0dde41dc02780ff06be01a404187c7287e032c06280d503d2040420983110b3e0b5439d4083807a00dc2f28083020901a60348092820b02ac056806d056213342cf8883114a039207fc6db0c1d013e36d860f01b600f41af80c50e26034c34f804e81270c7484781e8809f12f406d901080030004aff8d4d083e029401e947f0106013c055806d0b3e079a041c08300f2024c56e80668107104ca884001814a353401e841f28fe00dcaff80ff0002036c98887c711920d7c04180d5082640242cf8101894601e206ac09d015a01b405186650c0d0006a3f803d00024c443e3835f018b035404e806d018a1aa405140d58196104ca608817106e03542b9859f00c21e34035400183ea07cc2f7947f222a183c2f7917b00023c0a07fce43006d03f604e80ab0b5a01b2052cf09018648146a68f0906464d740619595089624fc00880a5217d03de988803681b3011c91440cf8b36031c04e806d09d2040c06d905c80eb00fc0238074814b0c840d880a5082e0c22064c0d90192033c29f40e981160c343b740998916026206ad01f0171) (q (ReplayFast.packedGroup 4 0x1592001c001004e0cf41a08281001242b4ac28001000a3c24007800307320d040048e652b120cf47d0800720fe516c020800b208256f460781e50c4d000e001800d80020d04004800f000a0cf414082ad25de3c2482a92bd001a266c92c9585002a3f8c32b400380024bbc00083410012562400780051cca41fc001400d8002006c19e907f026605a49bd815280173c947dc85cf1f750026000800526fa1c9c36d943306820aac00a832100a203bc22940078002475c00082fb0012003c1cd82e3000d00260048f09001e0e6400082fb1f7900260078f09030a0302002d1d70001000e1e8804080030024a3f8009001a17c40008003000a010c8fe82a1001607da006c0010029002e01680310bfe0032004c00b061a3c2400780090002005403b837f016a037c04b80a720ae2094424801104e624ec02f40118ede12b42518037066654c402f400980020054aff8011002617dc8438017001e00247968561222a007401480310742517c749807d1171005e00080152bfe0044009800f0bee212c004c0db0011004e38985f7001e3a1c72f867f00860a14032851501924c82008c0012bfe008c01b80e703f2002c7a3830d01e50036019823d222e197424685148017000400a800b092a00340088ebb006d00460008087002a000c006802f00ee) (ReplayFast.packedGroup 1 0x417d8009001e001425e80010682003c0018005229e3c240038399004e0032003c00120fe0d040018005229e010400092ef004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35738 : (runProg 6 (evenMask 217) (s35738,get4 s35738 0) p35738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h78 h84 h90 h93 h96 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u78 (R u76 Z796 76) 78) 96)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R Z7835 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z917,Z4630,Z917,Z917⟩,⟨Z1862,(R Z5412 u90 90),Z1862,Z1862⟩,⟨Z2560,Z6418,Z2560,Z2560⟩⟩,⟨⟨Z194,Z3833,Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5090 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z5663,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,Z6875,Z2853,Z2853⟩⟩,⟨⟨(R Z386 u80 80),Z4235,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5200 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2173,Z5746,Z2173,Z2173⟩,⟨(R u57 Z3033 57),(R (R Z7276 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4363,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1744,Z5309,Z1744,Z1744⟩,⟨Z2332,Z5832,Z2332,Z2332⟩,⟨Z3382,Z7619,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,Z4683,Z982,Z982⟩,⟨Z1899,Z5454,Z1899,Z1899⟩,⟨(R Z2635 u52 52),(R (R Z6594 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u78 Z287 78),Z3880,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1212,(R Z5135 u84 84),Z1212,Z1212⟩,⟨Z2042,Z5682,Z2042,Z2042⟩,⟨Z2873,Z6987,Z2873,Z2873⟩⟩,⟨⟨Z440,(R Z4255 u90 90),Z440,Z440⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5247,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2213,Z5764,Z2213,Z2213⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7421 u52 52) u80 80) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4495,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,(R Z5353 u90 90),Z1763,Z1763⟩,⟨(R u48 Z2405 48),Z5863,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3443,(R (R Z7703 u52 52) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z4714,Z1076,Z1076⟩,⟨Z1928,Z5476,Z1928,Z1928⟩,⟨Z2732,Z6726,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4127 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1293 30),(R Z5155 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2079,Z5704,Z2079,Z2079⟩,⟨(R (R Z2929 u116 116) u128 128),Z7100,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4291 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5265,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨Z3255,Z7494,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z817 1),Z4543,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1796,(R Z5371 u90 90),Z1796,Z1796⟩,⟨(R Z2449 u112 112),Z6050,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3512,(R Z7750 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5068 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1968,Z5502,Z1968,Z1968⟩,⟨Z2825,Z6822,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4205,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R Z5181 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2117 121),Z5723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7212,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4321,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1717,Z5283,Z1717,Z1717⟩,⟨(R u76 Z2277 76),Z5809,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3333,(R (R Z7559 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z868,Z4579,Z868,Z868⟩,⟨Z1827,(R Z5389 u90 90),Z1827,Z1827⟩,⟨(R u57 Z2515 57),Z6270,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R (R Z7792 u52 52) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R (R Z7840 u52 52) u116 116),(R u1 Z12 1)⟩,⟨Z932,Z4640,Z932,Z932⟩,⟨(R Z1868 u116 116),(R Z5416 u90 90),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6442 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5094 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z5668,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,(R (R Z6879 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z395 1),Z4239,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5206 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2186,Z5750,Z2186,Z2186⟩,⟨(R u121 Z3047 121),Z7287,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4470,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1751,(R Z5315 u90 90),Z1751,Z1751⟩,⟨(R Z2344 u125 125),Z5836,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z7627,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4691,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨Z2655,(R (R Z6622 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u78 Z291 78),Z3884,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1224,(R Z5140 u84 84),Z1224,Z1224⟩,⟨(R u48 Z2048 48),Z5686,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2877,(R Z6998 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4271 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u96 Z1588 96),Z5252,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2221,Z5774,Z2221,Z2221⟩,⟨(R Z3120 u128 128),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1768,(R Z5358 u90 90),Z1768,Z1768⟩,⟨(R u48 Z2409 48),Z5867,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3469,Z7719,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z4724,Z1082,Z1082⟩,⟨(R Z1946 u46 46),Z5480,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6761,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4147 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z5160 u84 84),Z1341,Z1341⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨(R u57 Z2941 57),(R Z7134 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4298 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1675 1),Z5269,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2245,Z5791,Z2245,Z2245⟩,⟨(R (R Z3259 u125 125) u128 128),Z7514,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4554,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R Z5376 u90 90),Z1808,Z1808⟩,⟨Z2453,(R (R Z6094 u52 52) u116 116),Z2453,Z2453⟩,⟨Z3524,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5072 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u118 118),Z5506,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2829,(R Z6843 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z339 7),Z4213,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,(R Z5185 u84 84),Z1388,Z1388⟩,⟨(R u121 Z2125 121),Z5728,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7224,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4325,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1726,Z5288,Z1726,Z1726⟩,⟨(R u76 Z2284 76),Z5814,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,(R (R Z7566 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z878,Z4590,Z878,Z878⟩,⟨Z1836,(R Z5394 u90 90),Z1836,Z1836⟩,⟨(R u57 Z2522 57),(R Z6330 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3598,Z7812,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R (R Z7848 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),Z4645,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1874,Z5445,Z1874,Z1874⟩,⟨(R (R Z2608 u116 116) u118 118),Z6502,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5100 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z5672,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2862,Z6920,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z5212,Z1553,Z1553⟩,⟨Z2194,Z5755,Z2194,Z2194⟩,⟨(R u121 Z3057 121),(R (R Z7341 u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4479,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1755,(R Z5319 u90 90),Z1755,Z1755⟩,⟨(R u126 Z2382 126),Z5855,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,(R (R Z7632 u52 52) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1051 93),Z4702,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1914,Z5467,Z1914,Z1914⟩,⟨(R Z2660 u116 116),(R (R Z6666 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3927,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),(R Z5145 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2059,Z5696,Z2059,Z2059⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7020 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4276 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u93 Z1592 93),Z5256,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2226,Z5778,Z2226,Z2226⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R (R Z7466 u52 52) u80 80) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4511,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5362 u90 90),Z1787,Z1787⟩,⟨Z2438,Z5872,Z2438,Z2438⟩,⟨Z3473,(R (R Z7728 u52 52) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1093 30),(R (R Z5057 u84 84) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1951,Z5486,Z1951,Z1951⟩,⟨Z2758,(R Z6790 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R Z4158 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5166 u84 84),Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z5713,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7155,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z538,(R Z4305 u90 90),Z538,Z538⟩,⟨(R u65 Z1695 65),Z5274,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2253 48),Z5795,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3318,(R Z7528 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z849 65),Z4559,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z5380 u90 90),Z1816,Z1816⟩,⟨(R u48 Z2472 48),Z6142,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3546,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z5654,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2834,(R (R Z6854 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z343 7),Z4221,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,(R Z5190 u84 84),Z1392,Z1392⟩,⟨Z2136,Z5738,Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4337,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1732,Z5299,Z1732,Z1732⟩,⟨Z2306,Z5824,Z2306,Z2306⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z885,Z4603,Z885,Z885⟩,⟨Z1846,(R Z5404 u90 90),Z1846,Z1846⟩,⟨(R u121 Z2538 121),(R Z6362 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3611,(R (R Z7821 u52 52) u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z4675,Z969,Z969⟩,⟨Z1893,Z5450,Z1893,Z1893⟩,⟨Z2625,(R (R Z6526 u52 52) u116 116),Z2625,Z2625⟩⟩,⟨⟨(R Z269 u14 14),Z3864,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1203 u32 32),(R Z5130 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2035 48),Z5677,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,Z6956,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z424 65),Z4250,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5218,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2204,Z5759,Z2204,Z2204⟩,⟨Z3069,(R (R Z7401 u28 28) u80 80),Z3069,Z3069⟩⟩,⟨⟨Z705,Z4484,Z705,Z705⟩,⟨Z1759,(R Z5324 u90 90),Z1759,Z1759⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5859,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3427,(R (R Z7680 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1060 93),Z4706,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1922,Z5471,Z1922,Z1922⟩,⟨(R Z2664 u116 116),(R (R Z6694 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3967,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),(R Z5149 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,Z5700,Z2072,Z2072⟩,⟨Z2914,(R (R Z7051 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u78 Z484 78),(R Z4283 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5260,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2237,Z5782,Z2237,Z2237⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7476 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z754 u80 80),Z4531,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,(R Z5367 u90 90),Z1791,Z1791⟩,⟨Z2443,Z6002,Z2443,Z2443⟩,⟨Z3501,(R Z7743 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5063 u84 84),Z1108,Z1108⟩,⟨Z1959,Z5496,Z1959,Z1959⟩,⟨(R (R Z2767 u118 118) u125 125),Z6811,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4180 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5170 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2100 57),Z5717,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2953 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4309 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2270,Z5805,Z2270,Z2270⟩,⟨Z3324,(R (R Z7550 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z856 65),Z4571,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5385 u90 90),Z1820,Z1820⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6202,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3564,(R (R Z7785 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3828,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z5659,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6866,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4229,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u76 Z1430 76),(R Z5196 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5742,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R (R Z7263 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4350,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1739,Z5303,Z1739,Z1739⟩,⟨(R (R Z2320 u46 46) u61 61),Z5828,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3373,Z7613,Z3373,Z3373⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4615,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,(R Z5408 u90 90),Z1853,Z1853⟩,⟨(R u121 Z2547 121),Z6382,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R (R Z7828 u52 52) u116 116),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7836,(R u1 Z5 1)⟩,⟨Z919,Z4631,Z919,Z919⟩,⟨(R Z1865 u116 116),(R Z5413 u90 90),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6430,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5091 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z5664,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,(R (R Z6876 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨(R u93 Z1490 93),(R Z5202 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2180,Z5747,Z2180,Z2180⟩,⟨(R u57 Z3034 57),(R (R Z7281 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4365,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1746,Z5310,Z1746,Z1746⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,⟨Z3384,(R (R Z7621 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4686,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1900,Z5456,Z1900,Z1900⟩,⟨(R Z2637 u52 52),Z6602,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u78 Z288 78),Z3881,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u96 Z1217 96),(R Z5136 u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2044 48),Z5683,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2874,(R Z6993 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z450,(R Z4266 u90 90),Z450,Z450⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5248,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2216,Z5765,Z2216,Z2216⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7442 u52 52) u80 80) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4502,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1764,(R Z5354 u90 90),Z1764,Z1764⟩,⟨(R u48 Z2406 48),Z5864,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,Z7706,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1078 30),Z4715,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1931,Z5477,Z1931,Z1931⟩,⟨Z2735,Z6741,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4130 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1294 30),(R Z5156 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2080 u112 112),Z5705,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7104,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4294 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1663 1),Z5266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2242,Z5787,Z2242,Z2242⟩,⟨Z3256,Z7495,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z823 1),Z4546,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R Z5372 u90 90),Z1797,Z1797⟩,⟨(R Z2450 u112 112),Z6058,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3515,(R Z7751 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5069 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1971 u118 118),Z5503,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2826,(R (R Z6837 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4206,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z5182 u84 84),Z1376,Z1376⟩,⟨(R u121 Z2119 121),Z5724,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),(R (R Z7213 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4322,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1720,Z5284,Z1720,Z1720⟩,⟨(R u76 Z2278 76),Z5810,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3335,Z7561,Z3335,Z3335⟩⟩,⟨⟨Z873,Z4582,Z873,Z873⟩,⟨Z1829,(R Z5391 u90 90),Z1829,Z1829⟩,⟨(R u57 Z2516 57),(R (R Z6286 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,(R (R Z7801 u52 52) u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,(R (R Z7844 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z938,Z4641,Z938,Z938⟩,⟨(R Z1869 u116 116),(R Z5417 u90 90),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6446,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5096 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5669,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,(R (R Z6881 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5207 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2187,Z5751,Z2187,Z2187⟩,⟨(R u121 Z3048 121),(R (R Z7288 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4474,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1752,(R Z5316 u90 90),Z1752,Z1752⟩,⟨(R Z2345 u125 125),Z5837,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,(R (R Z7628 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1908,Z5463,Z1908,Z1908⟩,⟨Z2657,Z6626,Z2657,Z2657⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨(R u96 Z1228 96),(R Z5142 u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2050 48),Z5693,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2878,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z464 u12 12),(R Z4272 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u96 Z1589 96),Z5253,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2222,Z5775,Z2222,Z2222⟩,⟨(R Z3121 u116 116),(R (R (R Z7459 u52 52) u80 80) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4508,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,(R Z5359 u90 90),Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z5868,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3470,(R (R Z7721 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1084 30),Z4730,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5482,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6762 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4149 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,(R Z5161 u84 84),Z1352,Z1352⟩,⟨(R u57 Z2086 57),Z5709,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4299 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1689 65),Z5271,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2247 48),Z5792,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7520 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4555,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,(R Z5377 u90 90),Z1813,Z1813⟩,⟨(R u48 Z2459 48),Z6114,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3525,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨Z2830,(R Z6845 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z340 7),Z4214,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z5187 u84 84),Z1389,Z1389⟩,⟨(R u121 Z2126 121),Z5729,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7225 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4330,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1729,Z5289,Z1729,Z1729⟩,⟨(R u76 Z2288 76),Z5815,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3351,(R Z7578 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z879,Z4591,Z879,Z879⟩,⟨(R Z1839 u52 52),(R Z5395 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2524 57),(R Z6334 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3603,(R (R Z7813 u52 52) u116 116),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R (R Z7849 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z4646,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5446,Z1879,Z1879⟩,⟨(R Z2611 u118 118),Z6506,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1189,(R Z5127 u84 84),Z1189,Z1189⟩,⟨(R u71 Z2023 71),Z5674,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,(R (R Z6930 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,Z5213,Z1571,Z1571⟩,⟨Z2196,Z5756,Z2196,Z2196⟩,⟨(R u121 Z3058 121),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4480,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1756,(R Z5321 u90 90),Z1756,Z1756⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5856,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3422,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1054 93),Z4703,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1919,Z5468,Z1919,Z1919⟩,⟨(R Z2661 u116 116),Z6678,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1250 57),(R Z5146 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2062,Z5697,Z2062,Z2062⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7029 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z4278 u90 90),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u93 Z1594 93),Z5257,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2228,Z5779,Z2228,Z2228⟩,⟨Z3211,(R Z7471 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z748 71),Z4519,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z5363 u90 90),Z1788,Z1788⟩,⟨Z2439,Z5974,Z2439,Z2439⟩,⟨Z3489,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1099 u54 54),(R Z5058 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1952,Z5487,Z1952,Z1952⟩,⟨Z2761,(R (R (R Z6791 u52 52) u80 80) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R Z4165 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1362 u28 28),(R Z5167 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2095 57),Z5714,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),(R (R Z7156 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z545,(R Z4306 u90 90),Z545,Z545⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2254 48),Z5802,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3319,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4566,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z5381 u90 90),Z1817,Z1817⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6154,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3547,(R Z7767 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3825,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z5079 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z5655,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2836,(R (R Z6861 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4222,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z5191 u84 84),Z1393,Z1393⟩,⟨Z2140,Z5739,Z2140,Z2140⟩,⟨(R u57 Z3020 57),(R Z7254 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4338,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1734,Z5300,Z1734,Z1734⟩,⟨(R (R Z2316 u46 46) u61 61),Z5825,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z897,Z4604,Z897,Z897⟩,⟨Z1848,(R Z5405 u90 90),Z1848,Z1848⟩,⟨(R u121 Z2541 121),Z6366,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7823,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z4677,Z971,Z971⟩,⟨Z1894,Z5451,Z1894,Z1894⟩,⟨Z2629,(R Z6542 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R Z1206 u32 32),(R Z5132 u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2036,Z5678,Z2036,Z2036⟩,⟨Z2868,(R (R Z6957 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z428 65),Z4251,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1578 u32 32),Z5219,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2207,Z5760,Z2207,Z2207⟩,⟨Z3071,(R (R (R Z7409 u52 52) u80 80) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),Z4490,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,(R Z5325 u90 90),Z1760,Z1760⟩,⟨Z2401,Z5860,Z2401,Z2401⟩,⟨Z3428,(R (R Z7683 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1064 93),Z4707,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1923,Z5472,Z1923,Z1923⟩,⟨Z2665,(R (R Z6702 u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R Z4122 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R Z5151 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2075,Z5701,Z2075,Z2075⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z7066 u52 52) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z493,(R Z4284 u90 90),Z493,Z493⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5262,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2238,Z5783,Z2238,Z2238⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7481 u52 52) u80 80) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),Z4535,(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1792,(R Z5368 u90 90),Z1792,Z1792⟩,⟨Z2444,Z6014,Z2444,Z2444⟩,⟨Z3505,(R Z7745 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5064 u84 84),Z1114,Z1114⟩,⟨Z1961,Z5497,Z1961,Z1961⟩,⟨(R (R Z2769 u118 118) u125 125),Z6815,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4182 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1366 u28 28),(R Z5171 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2102 57),Z5719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2955 121),(R (R Z7186 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4310 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1704 65),Z5280,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2271,Z5806,Z2271,Z2271⟩,⟨Z3326,Z7554,Z3326,Z3326⟩⟩,⟨⟨Z859,Z4573,Z859,Z859⟩,⟨Z1822,(R Z5386 u90 90),Z1822,Z1822⟩,⟨Z2507,Z6222,Z2507,Z2507⟩,⟨Z3568,(R (R Z7789 u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3829,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1149 7),(R (R Z5085 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z5660,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,(R (R Z6867 u52 52) u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z366 71),Z4230,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5197 u90 90),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5743,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R (R Z7270 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4353,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1740,Z5304,Z1740,Z1740⟩,⟨(R Z2321 u61 61),Z5829,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4618,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1855,(R Z5409 u90 90),Z1855,Z1855⟩,⟨(R u121 Z2548 121),Z6386,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R (R Z7832 u52 52) u116 116),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7837,(R u1 Z6 1)⟩,⟨Z922,Z4634,Z922,Z922⟩,⟨Z1866,(R Z5414 u90 90),Z1866,Z1866⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6434,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5092 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z5666,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,Z6877,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z389 1),Z4237,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5204 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2183,Z5748,Z2183,Z2183⟩,⟨(R u121 Z3045 121),(R (R Z7285 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4366,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1749,Z5311,Z1749,Z1749⟩,⟨Z2336,Z5834,Z2336,Z2336⟩,⟨Z3385,(R (R Z7625 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4688,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1902,Z5460,Z1902,Z1902⟩,⟨(R Z2638 u52 52),Z6610,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R u96 Z1222 96),(R Z5137 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2045 48),Z5684,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2875,(R Z6995 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z460,(R Z4269 u90 90),Z460,Z460⟩,⟨(R u96 Z1585 96),Z5249,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2217,Z5766,Z2217,Z2217⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7445 u28 28) u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4504,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5355 u90 90),Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z5865,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,Z7713,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z4716,Z1079,Z1079⟩,⟨Z1937,Z5478,Z1937,Z1937⟩,⟨Z2738,(R (R Z6746 u52 52) u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),(R Z4142 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1305 30),(R Z5157 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2081 u112 112),Z5706,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2939 57),(R (R Z7116 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4295 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1666 1),Z5267,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 Z2243 48),Z5788,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3257,Z7497,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z825 1),Z4547,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,(R Z5373 u90 90),Z1799,Z1799⟩,⟨(R Z2451 u112 112),Z6074,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3519,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5070 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z1974 u118 118),Z5504,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2827,(R Z6840 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),Z4209,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,(R Z5183 u84 84),Z1381,Z1381⟩,⟨(R u121 Z2121 121),Z5726,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z7220,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4323,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1723,Z5286,Z1723,Z1723⟩,⟨Z2282,Z5811,Z2282,Z2282⟩,⟨Z3337,(R (R Z7562 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z875,Z4583,Z875,Z875⟩,⟨Z1831,(R Z5392 u90 90),Z1831,Z1831⟩,⟨(R u57 Z2518 57),(R Z6294 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z7808,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,(R (R Z7846 u52 52) u116 116),(R u1 Z14 1)⟩,⟨Z940,Z4643,Z940,Z940⟩,⟨(R Z1870 u116 116),Z5443,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2596,Z6462,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5097 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2859,Z6882,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z402 1),Z4243,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5210,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2188,Z5752,Z2188,Z2188⟩,⟨(R u121 Z3055 121),(R (R Z7290 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4477,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1753,(R Z5317 u90 90),Z1753,Z1753⟩,⟨(R Z2346 u125 125),Z5853,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,(R (R Z7630 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),Z4695,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1909,Z5464,Z1909,Z1909⟩,⟨Z2658,Z6638,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z293 78),(R Z3903 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1231 u84 84),(R Z5143 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2053,Z5694,Z2053,Z2053⟩,⟨Z2888,(R (R Z7007 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4274 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u93 Z1590 93),Z5254,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2223,Z5776,Z2223,Z2223⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7464 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4509,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R Z5360 u90 90),Z1773,Z1773⟩,⟨Z2413,Z5869,Z2413,Z2413⟩,⟨Z3471,(R (R Z7725 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1087 30),Z4731,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5483,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6772,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1353,(R Z5162 u84 84),Z1353,Z1353⟩,⟨(R u57 Z2089 57),Z5711,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),(R (R Z7143 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4300 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1692 65),Z5272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2248 48),Z5793,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7523 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4556,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5378 u90 90),Z1814,Z1814⟩,⟨(R u48 Z2461 48),(R Z6130 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3528,(R Z7763 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5076 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z5508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2831,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z341 7),Z4215,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z5188 u84 84),Z1390,Z1390⟩,⟨(R u121 Z2128 121),Z5730,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7236 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4334,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1730,Z5290,Z1730,Z1730⟩,⟨(R Z2289 u112 112),Z5816,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3352,(R (R Z7586 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z882,Z4598,Z882,Z882⟩,⟨(R Z1842 u52 52),(R Z5396 u90 90),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2525 57),(R Z6338 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3606,(R (R Z7815 u52 52) u116 116),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7850,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z4647,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,Z5448,Z1885,Z1885⟩,⟨(R (R Z2612 u116 116) u118 118),Z6514,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z263,Z3862,Z263,Z263⟩,⟨Z1195,(R Z5128 u84 84),Z1195,Z1195⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨Z2864,Z6931,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1572,Z5214,Z1572,Z1572⟩,⟨Z2198,Z5757,Z2198,Z2198⟩,⟨(R u121 Z3059 121),(R (R Z7381 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4482,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1757,(R Z5322 u90 90),Z1757,Z1757⟩,⟨(R u126 Z2391 126),Z5857,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,(R (R Z7671 u52 52) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z1056,Z4704,Z1056,Z1056⟩,⟨Z1920,Z5469,Z1920,Z1920⟩,⟨(R Z2662 u116 116),(R (R Z6682 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3939,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1251 57),(R Z5147 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2068,Z5698,Z2068,Z2068⟩,⟨(R (R Z2903 u52 52) u64 64),Z7031,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z4281 u90 90),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u93 Z1595 93),Z5258,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2233,Z5780,Z2233,Z2233⟩,⟨Z3231,(R (R (R Z7472 u52 52) u80 80) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z749 71),Z4523,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,(R Z5364 u90 90),Z1789,Z1789⟩,⟨Z2440,Z5986,Z2440,Z2440⟩,⟨Z3498,(R Z7741 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5061 u84 84),Z1103,Z1103⟩,⟨Z1954,Z5494,Z1954,Z1954⟩,⟨Z2764,(R (R Z6804 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),(R Z4170 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5168 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2097 57),Z5715,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),Z7160,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4307 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1700 65),Z5276,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2256,Z5803,Z2256,Z2256⟩,⟨Z3321,(R (R Z7537 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4567,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5382 u90 90),Z1818,Z1818⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R Z6162 u52 52) u116 116),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3550,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3826,Z164,Z164⟩,⟨(R u7 Z1145 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z5657,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z361 71),Z4223,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5192 u84 84),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2145,Z5740,Z2145,Z2145⟩,⟨(R u57 Z3021 57),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4339,Z599,Z599⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨(R (R Z2318 u46 46) u61 61),Z5826,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,(R Z7596 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z909,Z4608,Z909,Z909⟩,⟨Z1849,(R Z5406 u90 90),Z1849,Z1849⟩,⟨(R u121 Z2542 121),Z6370,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R (R Z7825 u52 52) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z4679,Z973,Z973⟩,⟨Z1897,Z5452,Z1897,Z1897⟩,⟨Z2632,(R Z6554 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R Z271 u14 14),Z3868,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1207 u32 32),(R Z5133 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2038 48),Z5679,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2869,(R (R Z6969 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),Z4252,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5220,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2210,Z5762,Z2210,Z2210⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7416 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4492,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,(R Z5326 u90 90),Z1761,Z1761⟩,⟨(R u48 Z2402 48),Z5861,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1067 93),Z4708,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1924,Z5473,Z1924,Z1924⟩,⟨Z2719,(R (R Z6710 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4125 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5153 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2077 u112 112),Z5702,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7079 u80 80),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z509,(R Z4289 u90 90),Z509,Z509⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5263,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2239,Z5784,Z2239,Z2239⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7483 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4537,Z811,Z811⟩,⟨Z1793,(R Z5369 u90 90),Z1793,Z1793⟩,⟨Z2446,(R (R Z6022 u52 52) u116 116),Z2446,Z2446⟩,⟨Z3506,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5065 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1963,Z5498,Z1963,Z1963⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6816 u52 52) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4185 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R Z5179 u84 84),Z1369,Z1369⟩,⟨(R u121 Z2112 121),Z5720,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),(R Z7199 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4311 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1706,Z5281,Z1706,Z1706⟩,⟨(R u76 Z2272 76),Z5807,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3327,(R (R Z7555 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z864,Z4575,Z864,Z864⟩,⟨Z1823,(R Z5387 u90 90),Z1823,Z1823⟩,⟨(R u57 Z2509 57),(R (R Z6226 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7790,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3830,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1158 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z5661,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,Z6868,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z367 71),Z4231,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1484 93),(R Z5198 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5744,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7273,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4355,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1741,Z5305,Z1741,Z1741⟩,⟨Z2325,Z5830,Z2325,Z2325⟩,⟨Z3378,Z7615,Z3378,Z3378⟩⟩,⟨⟨(R Z915 u90 90),Z4627,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1857,(R Z5410 u90 90),Z1857,Z1857⟩,⟨(R u121 Z2550 121),Z6390,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3641,Z7833,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R (R Z7838 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z926,Z4636,Z926,Z926⟩,⟨(R Z1867 u116 116),(R Z5415 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6438,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5093 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z5667,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,Z6878,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z392 1),Z4238,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5205 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2185,Z5749,Z2185,Z2185⟩,⟨(R u121 Z3046 121),Z7286,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4367,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1750,Z5312,Z1750,Z1750⟩,⟨(R Z2342 u125 125),Z5835,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z7626,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4689,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1903,Z5461,Z1903,Z1903⟩,⟨Z2652,Z6618,Z2652,Z2652⟩⟩,⟨⟨(R u78 Z290 78),Z3883,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u96 Z1223 96),(R Z5138 u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u48 Z2047 48),Z5685,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,(R Z6996 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4270 u90 90),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u96 Z1586 96),Z5250,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2220,Z5767,Z2220,Z2220⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7450 u28 28) u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4505,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1767,(R Z5357 u90 90),Z1767,Z1767⟩,⟨(R u48 Z2408 48),Z5866,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3447,(R (R Z7716 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1081 30),Z4723,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5479,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6757,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4145 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5159 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2082 u112 112),Z5707,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2940 57),(R (R Z7126 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4297 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1672 1),Z5268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2244,Z5790,Z2244,Z2244⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7499 u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z827 1),Z4548,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1805,(R Z5374 u90 90),Z1805,Z1805⟩,⟨(R Z2452 u112 112),Z6086,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3521,(R Z7754 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨(R Z1975 u118 118),Z5505,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2828,(R Z6841 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z338 7),Z4211,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,(R Z5184 u84 84),Z1384,Z1384⟩,⟨(R u121 Z2123 121),Z5727,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7223,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z592 76),Z4324,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1724,Z5287,Z1724,Z1724⟩,⟨(R u76 Z2283 76),Z5812,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3339,(R (R Z7564 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z877,Z4586,Z877,Z877⟩,⟨Z1833,(R Z5393 u90 90),Z1833,Z1833⟩,⟨(R u57 Z2521 57),(R Z6318 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,(R (R Z7810 u52 52) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7847,(R u1 Z15 1)⟩,⟨Z958,Z4644,Z958,Z958⟩,⟨Z1871,Z5444,Z1871,Z1871⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6486 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5099 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z5671,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2860,(R (R Z6915 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z404 1),Z4245,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),Z5211,(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32)⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨(R u121 Z3056 121),(R (R Z7292 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4478,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1754,(R Z5318 u90 90),Z1754,Z1754⟩,⟨(R u126 Z2380 126),Z5854,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z7631,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z4699,Z1046,Z1046⟩,⟨Z1911,Z5465,Z1911,Z1911⟩,⟨Z2659,(R (R Z6646 u52 52) u116 116),Z2659,Z2659⟩⟩,⟨⟨Z296,(R Z3911 u90 90),Z296,Z296⟩,⟨Z1235,(R Z5144 u84 84),Z1235,Z1235⟩,⟨Z2057,Z5695,Z2057,Z2057⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7014 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4275 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u93 Z1591 93),Z5255,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2224,Z5777,Z2224,Z2224⟩,⟨(R u126 Z3205 126),(R Z7465 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4510,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,(R Z5361 u90 90),Z1779,Z1779⟩,⟨Z2427,Z5871,Z2427,Z2427⟩,⟨Z3472,Z7727,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z4732,Z1088,Z1088⟩,⟨(R (R Z1950 u46 46) u54 54),Z5485,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2745 u61 61),(R Z6786 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R Z5163 u84 84),Z1355,Z1355⟩,⟨(R u57 Z2091 57),Z5712,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2947 57),(R (R Z7150 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4303 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1694 65),Z5273,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2250,Z5794,Z2250,Z2250⟩,⟨Z3317,(R Z7526 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z847 65),Z4558,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1815,(R Z5379 u90 90),Z1815,Z1815⟩,⟨(R u48 Z2463 48),Z6138,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3545,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z5653,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,Z6849,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z342 7),Z4216,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R Z5189 u84 84),Z1391,Z1391⟩,⟨Z2131,Z5731,Z2131,Z2131⟩,⟨Z3018,(R (R Z7246 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z596 76),Z4335,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1731,Z5291,Z1731,Z1731⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z884,Z4602,Z884,Z884⟩,⟨Z1845,(R Z5403 u90 90),Z1845,Z1845⟩,⟨(R u121 Z2535 121),(R (R (R Z6342 u52 52) u80 80) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R (R Z7817 u52 52) u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R (R Z7851 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z4648,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,Z5449,Z1888,Z1888⟩,⟨Z2613,Z6518,Z2613,Z2613⟩⟩,⟨⟨(R Z268 u14 14),Z3863,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1201,(R Z5129 u84 84),Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z5676,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z6953,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z422 65),Z4249,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5216,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2200,Z5758,Z2200,Z2200⟩,⟨(R u121 Z3060 121),(R (R Z7393 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4483,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1758,(R Z5323 u90 90),Z1758,Z1758⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5858,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3425,(R (R Z7676 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1058 93),Z4705,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1921,Z5470,Z1921,Z1921⟩,⟨(R Z2663 u116 116),Z6690,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3955,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5148 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2069,Z5699,Z2069,Z2069⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7032 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4282 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 Z1637 96),Z5259,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2236,Z5781,Z2236,Z2236⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7475 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4524,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,(R Z5365 u90 90),Z1790,Z1790⟩,⟨Z2441,Z5998,Z2441,Z2441⟩,⟨Z3500,(R Z7742 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z5062 u84 84),Z1105,Z1105⟩,⟨Z1957,Z5495,Z1957,Z1957⟩,⟨(R (R Z2766 u118 118) u125 125),Z6809,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4173 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5169 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2099 57),Z5716,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),(R (R Z7165 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4308 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1701 65),Z5277,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2259 48),Z5804,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3323,Z7543,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5384 u90 90),Z1819,Z1819⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6182,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3563,(R (R Z7780 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3827,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z5082 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5658,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z6865,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),Z4224,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1427 96),(R Z5193 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7262,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4347,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1736,Z5302,Z1736,Z1736⟩,⟨(R (R Z2319 u46 46) u61 61),Z5827,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3372,(R (R Z7610 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4614,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1851,(R Z5407 u90 90),Z1851,Z1851⟩,⟨(R u121 Z2544 121),Z6374,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,Z7827,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z4681,Z976,Z976⟩,⟨Z1898,Z5453,Z1898,Z1898⟩,⟨(R Z2634 u52 52),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨(R u96 Z1210 96),(R Z5134 u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u48 Z2041 48),Z5681,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2872,Z6984,Z2872,Z2872⟩⟩,⟨⟨Z436,(R Z4254 u90 90),Z436,Z436⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5221,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2212,Z5763,Z2212,Z2212⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7420 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4494,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1762,(R Z5352 u90 90),Z1762,Z1762⟩,⟨(R u48 Z2404 48),Z5862,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3441,(R Z7696 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,Z4711,Z1072,Z1072⟩,⟨Z1925,Z5475,Z1925,Z1925⟩,⟨Z2731,Z6724,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4126 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5154 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2078 u112 112),Z5703,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7093 u52 52) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z512,(R Z4290 u90 90),Z512,Z512⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5264,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2240,Z5785,Z2240,Z2240⟩,⟨Z3254,(R (R (R Z7484 u52 52) u80 80) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z814 1),Z4539,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5370 u90 90),Z1794,Z1794⟩,⟨(R Z2448 u112 112),Z6038,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3510,(R Z7749 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5067 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1965,Z5501,Z1965,Z1965⟩,⟨(R Z2771 u125 125),Z6817,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,(R Z4186 u84 84),Z334,Z334⟩,⟨Z1372,(R Z5180 u84 84),Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z5721,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R (R (R Z7200 u52 52) u80 80) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4312 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1712,Z5282,Z1712,Z1712⟩,⟨Z2276,Z5808,Z2276,Z2276⟩,⟨Z3328,Z7558,Z3328,Z3328⟩⟩,⟨⟨Z866,Z4576,Z866,Z866⟩,⟨Z1825,(R Z5388 u90 90),Z1825,Z1825⟩,⟨(R u57 Z2512 57),Z6246,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7791,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3831,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z5662,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z6870,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z370 71),Z4234,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1485 93),(R Z5199 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5745,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7275,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4362,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1743,Z5308,Z1743,Z1743⟩,⟨Z2330,Z5831,Z2330,Z2330⟩,⟨Z3380,(R (R Z7616 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4628,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1859,(R Z5411 u90 90),Z1859,Z1859⟩,⟨(R u121 Z2551 121),(R (R Z6394 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z7834,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35738 ok35738)
