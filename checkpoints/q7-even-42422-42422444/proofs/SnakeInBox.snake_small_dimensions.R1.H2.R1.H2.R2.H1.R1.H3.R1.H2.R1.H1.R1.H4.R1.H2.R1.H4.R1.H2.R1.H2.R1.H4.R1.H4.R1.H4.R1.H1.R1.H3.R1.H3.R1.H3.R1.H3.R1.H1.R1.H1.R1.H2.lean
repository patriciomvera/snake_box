import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26482 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918820090991411228) (lf 57349) (lf 57349)) (node (lf 164929764409380) (lf 8265096210403906191418) (lf 164929764409380) (lf 164929764409380)) (node (lf 66526963769431) (lf 1130511269615927332) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7969885242734605287460) (lf 3178761) (lf 3178761))) (node (node (lf 1269899) (lf 119859250413626) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 8486529206778466173004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 1103509466550960216) (lf 7181475939) (lf 7181475939)) (lf 3277119)) (node (node (lf 10256777044239291965446) (lf 810742499382820908) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125907840311429) (lf 1053962168028708954) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164155175485482) (lf 8191246156226359771144) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3187075)) (node (node (lf 6375596055) (lf 8265105214304626065460) (lf 6375596055) (lf 6375596055)) (node (lf 14832738445) (lf 1130511268005314572) (lf 14832738445) (lf 14832738445)) (node (lf 9224480056518695862450) (lf 1071938082556870676) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117009264881107028))) (node (node (node (lf 1597575) (lf 963856090620674076) (lf 1597575) (lf 1597575)) (node (lf 1564847) (lf 1116994970625966138) (lf 1564847) (lf 1564847)) (node (lf 1117015867454570708) (lf 1103503965637296166) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227925) (lf 1071965570347876394) (lf 3227925) (lf 3227925))) (node (node (lf 253969) (lf 1032264) (lf 253969) (lf 253969)) (node (lf 16711622837) (lf 8265123246295321624660) (lf 16711622837) (lf 16711622837)) (node (lf 1603338648727339044) (lf 6124985639985762959368) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375437)) (node (node (lf 101165137297544) (lf 8855392013067104190508) (lf 101165137297544) (lf 101165137297544)) (node (lf 127008023044291) (lf 1117015861346893920) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855504637150434525356) (lf 675616912067182604) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 12214919222)) (node (node (lf 2617548835) (lf 9150639001836842729524) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 1103490770289606676) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 7453376399873705295892) (lf 16712130791) (lf 16712130791)) (lf 1053965467436007520))) (node (node (node (lf 4630683653) (lf 117659287601196) (lf 4630683653) (lf 4630683653)) (node (lf 12148170915) (lf 1117012562409111624) (lf 12148170915) (lf 12148170915)) (node (lf 14832853149) (lf 1130507972423172152) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 8191237178713918963774) (lf 3277089) (lf 3277089))) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719070832476190) (lf 9150666041026793046100) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 108203214782563847118798918) (lf 693629111553441800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 102815008792731) (lf 9150611975841031946284) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663051) (lf 1103464381204840456) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 6125057699778824273932) (lf 131957436235950) (lf 131957436235950)) (lf 16644104312)) (node (node (lf 125906229502117) (lf 9150503894947532996662) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311307530437) (lf 1130525562327777302) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121530463204868280) (lf 7231952421693516349462) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 117658213859356))) (node (node (node (lf 581639) (lf 128654940913716) (lf 581639) (lf 581639)) (node (lf 1098979476296319124) (lf 131949851967560) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025195735) (lf 1103500669115629636) (lf 123710025195735) (lf 123710025195735)) (lf 3424565)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235326147) (lf 9150639020528540401750) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 1044909887320309768) (lf 66527500755017) (lf 66527500755017)) (lf 3441003)) (node (node (lf 121506572230805) (lf 1008905279020531764) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058123378647646346) (lf 1130514566271811592) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1666396739890462770) (lf 8781532961585907662860) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064887291958)) (node (node (lf 127005875364007) (lf 1026920779055136822) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441748167) (lf 16844668960) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040497) (lf 7231952423892539605018) (lf 1040497) (lf 1040497)) (lf 8412526031313100505116)))) (node (node (node (node (lf 286731) (lf 1116978477548503068) (lf 286731) (lf 286731)) (node (lf 15906218149) (lf 963872583295090746) (lf 15906218149) (lf 15906218149)) (node (lf 66526426865737) (lf 1103503965503078436) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 972868784883056678) (lf 3293449) (lf 3293449))) (node (node (lf 42334217805837) (lf 136351925076026) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 9150621000632472748108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772459235) (lf 1130534363923857512) (lf 15772459235) (lf 15772459235)) (lf 3162439)) (node (node (lf 14429905047) (lf 837764097147093036) (lf 14429905047) (lf 14429905047)) (node (lf 1026932878448541828) (lf 8486529217773582450784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1126029664987136202) (lf 8191327221019652587528) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3441023)) (node (node (lf 14966579355) (lf 8855419039062914973748) (lf 14966579355) (lf 14966579355)) (node (lf 5302214727) (lf 1103503963892465676) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 7305658332095684329492) (lf 2007221) (lf 2007221)) (lf 1008923973335646294))) (node (node (node (lf 1335443) (lf 8634085118581622439964) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 112158642372680) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275482) (lf 1130534359494672422) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 7969876246530466807864) (lf 3277079) (lf 3277079))) (node (node (lf 1302667) (lf 136353133035596) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 981901275455766612) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307766132901) (lf 7305577260705321746440) (lf 130307766132901) (lf 130307766132901)) (lf 3539277)) (node (node (lf 118759605059720) (lf 9150548925446248644652) (lf 118759605059720) (lf 118759605059720)) (node (lf 1035945575395639430) (lf 1080989263351119972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856929839) (lf 6051225687487578062860) (lf 62129856929839) (lf 62129856929839)) (lf 13691347020)) (node (node (lf 12013838499) (lf 1116991672091082804) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 1130534358286712852) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 8781541973183208931348) (lf 16577781943) (lf 16577781943)) (lf 1117021359509012586))) (node (node (node (lf 11074084997) (lf 131952938975276) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 123153758814280) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 1130522266074546232) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8560181070686570725444) (lf 3227943) (lf 3227943))) (node (node (lf 10403111059) (lf 14630764634) (lf 10403111059) (lf 10403111059)) (node (lf 12819325087) (lf 8634058128869695373398) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 7969687068957837836296) (lf 131407277777063) (lf 131407277777063)) (lf 3277151)) (node (node (lf 8043492070650799079562) (lf 9150638997438796218412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 58829979623499) (lf 1103472077786349576) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 7305658327697637818380) (lf 16175194345) (lf 16175194345)) (lf 94567329153068)) (node (node (lf 1026919682631049378) (lf 954863185017077814) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121510330671253) (lf 137999044313114) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 7969885235038023893014) (lf 2056429) (lf 2056429)) (lf 126454307012636))) (node (node (node (lf 1630343) (lf 12214403126) (lf 1630343) (lf 1630343)) (node (lf 34638441930791) (lf 954875279644983372) (lf 34638441930791) (lf 34638441930791)) (node (lf 123160269373598) (lf 1130531062973005892) (lf 123160269373598) (lf 123160269373598)) (lf 3359031)) (node (node (lf 12147925125) (lf 136355146301546) (lf 12147925125) (lf 12147925125)) (node (lf 14161633475) (lf 1117010363788755030) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 8191183105831576469512) (lf 66528037642313) (lf 66528037642313)) (lf 3285391)) (node (node (lf 120956816408724) (lf 7822338320538517733428) (lf 120956816408724) (lf 120956816408724)) (node (lf 182524098199620) (lf 1103509461182251016) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007251) (lf 6125012668180596998164) (lf 2007251) (lf 2007251)) (lf 1053944576715079738)) (node (node (lf 1035927981531652230) (lf 9150666024534118629430) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122609976533143) (lf 138001863180320) (lf 122609976533143) (lf 122609976533143)) (node (lf 925793) (lf 882806686598234144) (lf 925793) (lf 925793)) (lf 6863008536317934354460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412634117704157593628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 981886981804605498) (lf 1433647) (lf 1433647)) (node (lf 136903762043093) (lf 137999849701414) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260685) (lf 8560172046994641551398) (lf 3260685) (lf 3260685))) (node (node (lf 112710479093893) (lf 14362001480) (lf 112710479093893) (lf 112710479093893)) (node (lf 171531867463732) (lf 9150666036628746534988) (lf 171531867463732) (lf 171531867463732)) (node (lf 15504007363) (lf 630578716770140168) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 12416376981) (lf 1080958476085690412) (lf 12416376981) (lf 12416376981)) (node (lf 1630279) (lf 1026943868799320160) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 666609713483513868) (lf 15906726093) (lf 15906726093)) (lf 837755301926486044)) (node (node (lf 999903581552459926) (lf 8486511179185817124916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7449731143) (lf 1130485979774369812) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 7969822183543728963604) (lf 8121147479) (lf 8121147479)) (lf 1035947770123173978))) (node (node (node (lf 1089541) (lf 1026906485403975708) (lf 1089541) (lf 1089541)) (node (lf 1974445) (lf 1117009263874179144) (lf 1974445) (lf 1974445)) (node (lf 122610245066907) (lf 138001863180330) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7969885253729721565240) (lf 3244315) (lf 3244315))) (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (node (lf 105015911276699) (lf 8855446078252865290324) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003056068993060733092) (lf 8559955857719852957704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473749)) (node (node (lf 50029725442067) (lf 9150566939844758159404) (lf 50029725442067) (lf 50029725442067)) (node (lf 57730333745223) (lf 1117019159881777254) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324271) (lf 7010456379322219577356) (lf 69826438324271) (lf 69826438324271)) (lf 15033491552)) (node (node (lf 1351717) (lf 8855274924974350483510) (lf 1351717) (lf 1351717)) (node (lf 14430134467) (lf 1130494776001740822) (lf 14430134467) (lf 14430134467)) (node (lf 8121032793) (lf 8560262109091584475156) (lf 8121032793) (lf 8121032793)) (lf 1117024658312331376))) (node (node (node (lf 13221601413) (lf 12080185396) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 1053968763756265544) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 1130511271360757822) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 8781695121958818873412) (lf 3244331) (lf 3244331))) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (node (lf 1556664) (lf 8412724221582542372950) (lf 1556664) (lf 1556664)) (node (lf 8781695141208057757862) (lf 6789149491433807593480) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391845)) (node (node (lf 1286173) (lf 1116987274044571692) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 137997836435464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974509) (lf 7231952416195958210572) (lf 1974509) (lf 1974509)) (lf 837769595577647158)) (node (node (lf 1026919682631049348) (lf 8265123229802647207990) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 84665214173210) (lf 1941725) (lf 1941725)) (lf 8264916049926136627228))) (node (node (node (lf 9740205138888510980100) (lf 123157516910646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855654) (lf 8265123241897275113548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338137) (lf 1130522267014070342) (lf 6510338137) (lf 6510338137)) (lf 3277113)) (node (node (lf 117110136348821) (lf 16644030584) (lf 117110136348821) (lf 117110136348821)) (node (lf 42336097181763) (lf 9150593986731289870426) (lf 42336097181763) (lf 42336097181763)) (node (lf 136905372803301) (lf 7305793433487435923464) (lf 136905372803301) (lf 136905372803301)) (lf 3424627)) (node (node (lf 1302559) (lf 9150503893848021368884) (lf 1302559) (lf 1302559)) (node (lf 13758980293) (lf 1130485979237498892) (lf 13758980293) (lf 13758980293)) (node (lf 2023635) (lf 7305604288900155785236) (lf 2023635) (lf 2023635)) (lf 117656804573256)) (node (node (lf 58827831877675) (lf 1008908577555415098) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076770979996205891734) (lf 138003608223776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3219847) (lf 1044942872669356064) (lf 3219847) (lf 3219847)) (lf 9150404801462079504412)))) (node (node (node (node (lf 1335429) (lf 9150539909450900865052) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 8855473085556978401338) (lf 4228243495) (lf 4228243495)) (node (lf 16711885015) (lf 1130511269750145062) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 8781695105466144456742) (lf 3260687) (lf 3260687))) (node (node (lf 918820095354028164) (lf 15435874376) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1515703) (lf 8265105231896812109908) (lf 1515703) (lf 1515703)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 12416360585) (lf 8412634126500250615852) (lf 12416360585) (lf 12416360585)) (node (lf 98531217785703672605851654) (lf 9150639026026098540640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 8191020978444014092300) (lf 16175177901) (lf 16175177901)) (lf 1035913685531148316)) (node (node (lf 10625756950164884652048) (lf 1008905281033994292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1835212) (lf 1130494775867523092) (lf 1835212) (lf 1835212)) (node (lf 8523800631) (lf 7969876226739257507860) (lf 8523800631) (lf 8523800631)) (lf 1117012563415990362))) (node (node (node (lf 4630585349) (lf 9150666010240467468316) (lf 4630585349) (lf 4630585349)) (node (lf 3959857203) (lf 1117010363385823304) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 138003205521450) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 8560199078488010473528) (lf 3522845) (lf 3522845))) (node (node (lf 2214731785) (lf 123159664394326) (lf 2214731785) (lf 2214731785)) (node (lf 1126004372998078618) (lf 1026937271729553492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029942616135) (lf 7231799291609604079624) (lf 61029942616135) (lf 61029942616135)) (lf 3473751)) (node (node (lf 85231410240267290920763402) (lf 8855446056262632734764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166948361) (lf 1117024657439916144) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994799) (lf 76968632778764) (lf 131407411994799) (lf 131407411994799)) (lf 15436144742)) (node (node (lf 10773348927598900822020) (lf 1116992771199664182) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1531272257522516036) (lf 1130511268676403222) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136904835801273) (lf 6051225692985136201750) (lf 136904835801273) (lf 136904835801273)) (lf 136348771008632))) (node (node (node (lf 1105927) (lf 119858847760436) (lf 1105927) (lf 1105927)) (node (lf 1387139475112755220) (lf 1080992560946430024) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232909938767) (lf 1130525565012131902) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457325) (lf 8781695123058330501190) (lf 3457325) (lf 3457325))) (node (node (lf 10537312403) (lf 131956697071716) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 9150593984532266614870) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (lf 3539301)) (node (node (lf 18143888187405) (lf 819754096684089396) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314784459) (lf 1103489669972656136) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899)) (lf 1053942377691824182)) (node (node (lf 10847144912192639614982) (lf 8634085132875273601078) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523604031) (lf 6125057707475405668378) (lf 8523604031) (lf 8523604031)) (lf 9150359765465805717532))) (node (node (node (lf 221195) (lf 136351656640566) (lf 221195) (lf 221195)) (node (lf 105015642841239) (lf 8634085144969901506636) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305049) (lf 1130534361642156102) (lf 15101305049) (lf 15101305049)) (lf 3473723)) (node (node (lf 47832446984211) (lf 8264952087519248678956) (lf 47832446984211) (lf 47832446984211)) (node (lf 55531042086981) (lf 8855473103149164445786) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549880548) (lf 8560172030501967134728) (lf 136355549880548) (lf 136355549880548)) (lf 3375481)) (node (node (lf 2080595991) (lf 8634031088580233429044) (lf 2080595991) (lf 2080595991)) (node (lf 130305886871693) (lf 1130494775330652172) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 828743699054985236) (lf 2056371) (lf 2056371)) (lf 954875280248963148)) (node (node (lf 90068884532267570048622602) (lf 7822338323837052616762) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53332287348821) (lf 1103483074781839396) (lf 53332287348821) (lf 53332287348821)) (node (lf 3285391) (lf 8560145024297365651492) (lf 3285391) (lf 3285391)) (lf 8633913981795782049820))))) (node (node (node (node (node (lf 155653) (lf 981870486714122268) (lf 155653) (lf 155653)) (node (lf 164929764409356) (lf 954865384040333370) (lf 164929764409356) (lf 164929764409356)) (node (lf 66526426882121) (lf 1103490771363348516) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 8191264186018032074788) (lf 3211529) (lf 3211529))) (node (node (lf 1663115) (lf 123157785346106) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 8634103159368411021388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806339) (lf 1130534362850115672) (lf 6778806339) (lf 6778806339)) (lf 3309887)) (node (node (lf 84023517546408279781031942) (lf 8264961094718503436332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182341) (lf 9150666044325327929434) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234498250) (lf 8560181037701221892104) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3219847)) (node (node (lf 6375858207) (lf 9150548929844295155764) (lf 6375858207) (lf 6375858207)) (node (lf 15906480269) (lf 1103490769752735756) (lf 15906480269) (lf 15906480269)) (node (lf 2040053) (lf 7231862348601457147924) (lf 2040053) (lf 2040053)) (lf 1117009265149542484))) (node (node (node (lf 1204363) (lf 8634058096983858167836) (lf 1204363) (lf 1204363)) (node (lf 1958063) (lf 1008918473160097864) (lf 1958063) (lf 1958063)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1044953867785797674) (lf 3162391) (lf 3162391))) (node (node (lf 385041) (lf 116561923440716) (lf 385041) (lf 385041)) (node (lf 16711622837) (lf 8634058127770183745620) (lf 16711622837) (lf 16711622837)) (node (lf 1603336999258325028) (lf 6789068426640514777096) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440973)) (node (node (lf 118757323341960) (lf 9150539918246993887276) (lf 118757323341960) (lf 118757323341960)) (node (lf 117661100425350) (lf 9150639028225121796196) (lf 117661100425350) (lf 117661100425350)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999)) (lf 12214951990)) (node (node (lf 2885984291) (lf 1053941277307781172) (lf 2885984291) (lf 2885984291)) (node (lf 6107603027) (lf 1130512368053829652) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 7969885233938512265236) (lf 16712130775) (lf 16712130775)) (lf 1117015861950873696))) (node (node (node (lf 4630814725) (lf 119858310889516) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 119855223881800) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 1103490772705525816) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 8560262132181328658494) (lf 3178789) (lf 3178789))) (node (node (lf 10403094675) (lf 128657491050586) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719070564040734) (lf 1080980467258097748) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214755541699262988326) (lf 6051225685288554807304) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440987)) (node (node (lf 120409073885339) (lf 1026915281496997932) (lf 120409073885339) (lf 120409073885339)) (node (lf 50033081294923) (lf 1130485978969063432) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407344877742) (lf 738667307521572876) (lf 131407344877742) (lf 131407344877742)) (lf 16644137080)) (node (node (lf 125905692565637) (lf 918834387998048310) (lf 125905692565637) (lf 125905692565637)) (node (lf 117112149942421) (lf 1130531059885998102) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056427) (lf 7305793441184017317910) (lf 2056427) (lf 2056427)) (lf 119857237147676))) (node (node (node (lf 1122439) (lf 136351522422836) (lf 1122439) (lf 1122439)) (node (lf 1098977826827436180) (lf 136347898544200) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195679) (lf 1130522266879852612) (lf 123710025195679) (lf 123710025195679)) (lf 3473717)) (node (node (lf 10537312389) (lf 136354877866086) (lf 10537312389) (lf 10537312389)) (node (lf 13624729795) (lf 1053959969005453398) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 7231952413996934955016) (lf 66528037642341) (lf 66528037642341)) (lf 3457387)) (node (node (lf 121506572230797) (lf 1026919677798449204) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173196812426) (lf 1103500665089097736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023669) (lf 5682272796012252938260) (lf 2023669) (lf 2023669)) (lf 981886982677020730)) (node (node (lf 819750800901554310) (lf 8634112154473037873206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122610110881991) (lf 138001057775648) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040481) (lf 8560172040397571784730) (lf 1040481) (lf 1040481)) (lf 8486313007608072929308)))) (node (node (node (node (lf 286739) (lf 85770363273244) (lf 286739) (lf 286739)) (node (lf 15906218125) (lf 8486484160886587736122) (lf 15906218125) (lf 15906218125)) (node (lf 66526963769417) (lf 1130525563267301412) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7231952430489609371686) (lf 3178765) (lf 3178765))) (node (node (lf 80999653353768227677749252) (lf 12483280954) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515577) (lf 1035940072937799756) (lf 1515577) (lf 1515577)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 118209782210711) (lf 918828887084433452) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026937276495052932) (lf 8634103170363527299168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1126030764498763978) (lf 8560262102494514708488) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 10470088732)) (node (node (lf 12819095703) (lf 9150566944242804670516) (lf 12819095703) (lf 12819095703)) (node (lf 6375989323) (lf 1130525561656688652) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 8560036929110215540756) (lf 2023543) (lf 2023543)) (lf 1117010364392734806))) (node (node (node (lf 1597587) (lf 9150593952646429409308) (lf 1597587) (lf 1597587)) (node (lf 1433773) (lf 963886874261880904) (lf 1433773) (lf 1433773)) (node (lf 1558295504352788506) (lf 138001057775658) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 8191237175415384080440) (lf 3293463) (lf 3293463))) (node (node (lf 1433739) (lf 13691240524) (lf 1433739) (lf 1433739)) (node (lf 1414164371814629418) (lf 8412724220483030745172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108474179749) (lf 7453151213295266594824) (lf 128108474179749) (lf 128108474179749)) (lf 3375445)) (node (node (lf 118759605043336) (lf 963864886713696300) (lf 118759605043336) (lf 118759605043336)) (node (lf 48933166964805) (lf 1117018060370149476) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 6125012663782550487052) (lf 69826572574823) (lf 69826572574823)) (lf 14228185172)) (node (node (lf 15235063971) (lf 8043618185729653817398) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 1130488178931875862) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 8191264177221939052564) (lf 16577650871) (lf 16577650871)) (lf 1117021359777448042))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 1053967664244621384) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 1130525564609478712) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 8560199085085080240196) (lf 3260711) (lf 3260711))) (node (node (lf 12013723795) (lf 125359358771296) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 8855419057754612645974) (lf 12819292319) (lf 12819292319)) (node (lf 131407143297191) (lf 747672307484590088) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 1053936879261270060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 58829979639883) (lf 1130493675550572552) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 8191102043237306908684) (lf 1974511) (lf 1974511)) (lf 1008905281906409524)) (node (node (lf 1026915284114751620) (lf 8043744286519220420662) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002018649834406084) (lf 1130494776270176282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 8191246163922941165590) (lf 2056413) (lf 2056413)) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 34638441930775) (lf 8412679180088710447180) (lf 34638441930775) (lf 34638441930775)) (node (lf 123160269340830) (lf 1130534361507938372) (lf 123160269340830) (lf 123160269340830)) (lf 3178809)) (node (node (lf 14295408773) (lf 15704506474) (lf 14295408773) (lf 14295408773)) (node (lf 15235375299) (lf 8412724223781565628506) (lf 15235375299) (lf 15235375299)) (node (lf 132506789404901) (lf 8560117987306438590472) (lf 132506789404901) (lf 132506789404901)) (lf 3309935)) (node (node (lf 120956816408716) (lf 8265060178308352278580) (lf 120956816408716) (lf 120956816408716)) (node (lf 182524098199564) (lf 1130531058946473992) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007219) (lf 693635709294297108) (lf 2007219) (lf 2007219)) (lf 102263910547514)) (node (node (lf 8486322024707295297670) (lf 1080963974583681078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061571270) (lf 134703462531104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 891813885987192864) (lf 3162371) (lf 3162371)) (lf 819740898920677404)))) (node (node (node (node (lf 1106053) (lf 9150503880653881835548) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 9150593969139103825978) (lf 3154468903) (lf 3154468903)) (node (lf 14564384981) (lf 1130504672680280102) (lf 14564384981) (lf 14564384981)) (node (lf 3162383) (lf 8191246172719034187814) (lf 3162383) (lf 3162383))) (node (node (lf 112711552835717) (lf 14630469704) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639157) (lf 1080976069211586636) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 6124949611188743929864) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 14563860629) (lf 1116987273641525292) (lf 14563860629) (lf 14563860629)) (node (lf 47834058006599) (lf 9150621011627589025888) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726061) (lf 6789068428839538032652) (lf 15906726061) (lf 15906726061)) (lf 981870490002604060)) (node (node (lf 1297054836638056464) (lf 8634085131775761973300) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 7449862223) (lf 1103466581033435156) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 7305766418486741418004) (lf 8121147447) (lf 8121147447)) (lf 1035947770391609434))) (node (node (node (lf 872488965) (lf 8634112140179386712092) (lf 872488965) (lf 872488965)) (node (lf 16107552940) (lf 116556688949320) (lf 16107552940) (lf 16107552940)) (node (lf 9224371956933029675210) (lf 134703462531114) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 8191246182614638837816) (lf 3277083) (lf 3277083))) (node (node (lf 95668115947654) (lf 131955623329876) (lf 95668115947654) (lf 95668115947654)) (node (lf 137451705688242) (lf 9150593983432754987092) (lf 137451705688242) (lf 137451705688242)) (node (lf 9003074083391570215076) (lf 5682272789415183171592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490133)) (node (node (lf 50031738724379) (lf 981879285223211052) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964745) (lf 9150666053121420951658) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 7305604284502109274124) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 15033524320)) (node (node (lf 55528894341157) (lf 9150422830154240180278) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430134419) (lf 137998775959574) (lf 14430134419) (lf 14430134419)) (node (lf 8121032761) (lf 8560289130689348747284) (lf 8121032761) (lf 8121032761)) (lf 131950456062064))) (node (node (node (lf 11074183301) (lf 112162266251316) (lf 11074183301) (lf 11074183301)) (node (lf 1387139475112869924) (lf 1080990361923141704) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332690034775) (lf 1130512370872401982) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 8560199086184591867974) (lf 3260715) (lf 3260715))) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 8486511197877514797142) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 7305658325498614562824) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424613)) (node (node (lf 18143888236565) (lf 819754093060210740) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291233317385855918090) (lf 1103483072902791176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974505) (lf 8781478918390379118604) (lf 1974505) (lf 1974505)) (lf 954863185621057590)) (node (node (lf 1368103) (lf 8634058111277509328950) (lf 1368103) (lf 1368103)) (node (lf 9003002018649834291348) (lf 1130511268944838682) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 137455329968348) (lf 828746997589868570) (lf 137455329968348) (lf 137455329968348)) (lf 8412490002516081475612))) (node (node (node (lf 1188989885118226438) (lf 125356540198966) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 93696104730989123407855638) (lf 9150566957436944203852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338081) (lf 1130525565549002822) (lf 6510338081) (lf 6510338081)) (lf 3359035)) (node (node (lf 117110136283269) (lf 810742495758942252) (lf 117110136283269) (lf 117110136283269)) (node (lf 46734412161093) (lf 1008926171754922074) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957033582820) (lf 7453367386077380771848) (lf 131957033582820) (lf 131957033582820)) (lf 3506547)) (node (node (lf 2214846491) (lf 918833288486420532) (lf 2214846491) (lf 2214846491)) (node (lf 14832738507) (lf 1103466580496564236) (lf 14832738507) (lf 14832738507)) (node (lf 2023603) (lf 8191048004439824875540) (lf 2023603) (lf 2023603)) (lf 123154362794056)) (node (node (lf 58827831894059) (lf 1035930175722291258) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061472918) (lf 138004682096672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 972886377069330464) (lf 3227907) (lf 3227907)) (lf 819740902544556060)))) (node (node (node (node (lf 1597573) (lf 954848891365916700) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 1035930177333149754) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 1130512369261789222) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 1044936275599491114) (lf 3293455) (lf 3293455))) (node (node (lf 918828891447050372) (lf 15704342600) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622839) (lf 8634040113371674230868) (lf 16711622839) (lf 16711622839)) (node (lf 57731139264581) (lf 5682263782215928414216) (lf 57731139264581) (lf 57731139264581)) (lf 3244363)) (node (node (lf 14563844233) (lf 8486421102795223040044) (lf 14563844233) (lf 14563844233)) (node (lf 98531217821732469624815622) (lf 1053965466563592288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941)) (lf 1053928084040663068)) (node (node (lf 1297089471455674384) (lf 8486529193584326639668) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1966284) (lf 137998641741844) (lf 1966284) (lf 1966284)) (node (lf 7986798679) (lf 8191237155624174780436) (lf 7986798679) (lf 7986798679)) (lf 119856096591962))) (node (node (node (lf 1409392645) (lf 1080949680932519964) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 117656200593480) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 138003608223786) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 8560262128882793775160) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1035944470984310868) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103)) (lf 3490135)) (node (node (lf 85232590831888008332066826) (lf 9150593961442522431532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57729259970569) (lf 1130480481410842632) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436268774) (lf 828739301008474124) (lf 131957436268774) (lf 131957436268774)) (lf 15436177510)) (node (node (lf 99517413499043) (lf 100064014434358) (lf 99517413499043) (lf 99517413499043)) (node (lf 1531272257522515988) (lf 1103490770423824406) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521933528) (lf 7305604289999667413014) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 94568469331996))) (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 1117021358502264904) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451415) (lf 1130534361105285182) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522861) (lf 8560262138778398425162) (lf 3522861) (lf 3522861))) (node (node (lf 12147925139) (lf 136354743648356) (lf 12147925139) (lf 12147925139)) (node (lf 13356277955) (lf 1008923972731666518) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 828737101985300488) (lf 62129454243941) (lf 62129454243941)) (lf 3408231)) (node (node (lf 1279039888305635348) (lf 837768495193604148) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 981896882577490058) (lf 1130511267736879112) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 7453367388276404027404) (lf 811091) (lf 811091)) (lf 1116992772206690358)) (node (node (lf 10847144912193109417990) (lf 8855446061760190873654) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 52232641372183) (lf 1130534358689366042) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 7010501423015074758682) (lf 69826438225983) (lf 69826438225983)) (lf 774704906270769180))) (node (node (node (lf 352267) (lf 12214845494) (lf 352267) (lf 352267)) (node (lf 105015642742935) (lf 8855446073854818779212) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958095064) (lf 1130522267282505802) (lf 123709958095064) (lf 123709958095064)) (lf 3506491)) (node (node (lf 10256632915856606773254) (lf 8412526040109193527340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840311491) (lf 1035947769519194202) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 8781532959386884407304) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 4228112411) (lf 8855392017465150701620) (lf 4228112411) (lf 4228112411)) (node (lf 14832738501) (lf 137998104870924) (lf 14832738501) (lf 14832738501)) (node (lf 1859795) (lf 855765297221861396) (lf 1859795) (lf 1859795)) (lf 1026932874287022156)) (node (node (lf 90068884532267569981440010) (lf 8043699252721969889338) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106603593) (lf 1130504672546062372) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 7453367401470543560740) (lf 3293443) (lf 3293443)) (lf 8855274910680699322396))))) (node (node (node (node (node (lf 286725) (lf 1008892084880998428) (lf 286725) (lf 286725)) (node (lf 164929764360204) (lf 8634040099078023069754) (lf 164929764360204) (lf 164929764360204)) (node (lf 53332287332425) (lf 1130512369127571492) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 8560262117887677497380) (lf 3227913) (lf 3227913))) (node (node (lf 1155085) (lf 128655343566906) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 9150611993433217990732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 12282224791) (lf 9150404810258172526636) (lf 12282224791) (lf 12282224791)) (node (lf 1026937276964839618) (lf 1080983765792981082) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1126030764565946594) (lf 8781541966586139164680) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3416479)) (node (node (lf 10671579287) (lf 963869284760207412) (lf 10671579287) (lf 10671579287)) (node (lf 121509793800333) (lf 1130512367516958732) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 8191093040436098662420) (lf 2007269) (lf 2007269)) (lf 116557561708628))) (node (node (node (lf 1335435) (lf 981870489130188828) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 1035940071326974024) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1103509463195516966) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 1071984262045827114) (lf 3211543) (lf 3211543))) (node (node (lf 647215) (lf 125358016593996) (lf 647215) (lf 647215)) (node (lf 2039993) (lf 8855419056655101018196) (lf 2039993) (lf 2039993)) (node (lf 1603338648727093284) (lf 7010429355525432049672) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457357)) (node (node (lf 118759605059732) (lf 954857687458938924) (lf 118759605059732) (lf 118759605059732)) (node (lf 126457193447558) (lf 1053967665586847844) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856929895) (lf 7231799293808627335180) (lf 62129856929895) (lf 62129856929895)) (lf 12483387450)) (node (node (lf 2886000675) (lf 9150666023434607001652) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 1130514567077117972) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 8191246162823429537812) (lf 16712130743) (lf 16712130743)) (lf 126452897923174))) (node (node (node (lf 9463472261) (lf 123156845821996) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 1035951066443415624) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 1130512370469748792) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 7969885260326791331908) (lf 3195173) (lf 3195173))) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (node (lf 12819325111) (lf 1117009264277127252) (lf 12819325111) (lf 12819325111)) (node (lf 128108608643239) (lf 6125012661583527231496) (lf 128108608643239) (lf 128108608643239)) (lf 3473755)) (node (node (lf 120409073868947) (lf 9150620983040286703660) (lf 120409073868947) (lf 120409073868947)) (node (lf 58829174317131) (lf 1130488177992351752) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 7231862344203410636812) (lf 1974385) (lf 1974385)) (lf 1106046)) (node (node (lf 125906229436549) (lf 8265096208204882935862) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510599237829) (lf 1130534358420930582) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 8191237156723686408214) (lf 2056411) (lf 2056411)) (lf 123155772080156))) (node (node (node (lf 1237127) (lf 12080627764) (lf 1237127) (lf 1237127)) (node (lf 1098979476296204436) (lf 8265096220299510841420) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123710025162911) (lf 1130525565414785092) (lf 123710025162911) (lf 123710025162911)) (lf 3506485)) (node (node (lf 12147990677) (lf 15436071014) (lf 12147990677) (lf 12147990677)) (node (lf 14161600707) (lf 9150666042126304673878) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 7305739390291907379208) (lf 62129454227529) (lf 62129454227529)) (lf 3506539)) (node (node (lf 121506572181645) (lf 1116991671688036404) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 7231799298206673846292) (lf 2056437) (lf 2056437)) (lf 1035930178205564986)) (node (node (lf 1035923583015338118) (lf 1035927978309894198) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610110881943) (lf 138001460477984) (lf 122610110881943) (lf 122610110881943)) (node (lf 991345) (lf 891802890870751264) (lf 991345) (lf 991345)) (lf 9150395794262824747036)))) (node (node (node (node (lf 548883) (lf 7896125283639350624284) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 8634058113476532584506) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900407449987498068) (lf 1103509463061299236) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3195149) (lf 7305739406784581795878) (lf 3195149) (lf 3195149))) (node (node (lf 81000833945388945089052676) (lf 13690830920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136309) (lf 9150639015030982262860) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369789603) (lf 5534653800828964536328) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 1026915279751938092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8412670172895966150788) (lf 8855464099248444571744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177963) (lf 8781623031379431981064) (lf 16175177963) (lf 16175177963)) (lf 10470121500)) (node (node (lf 14966579351) (lf 981883683269722164) (lf 14966579351) (lf 14966579351)) (node (lf 7449731147) (lf 1103509461450686476) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 882786895388819476) (lf 8523817079) (lf 8523817079)) (lf 117656804900950))) (node (node (node (lf 1597603) (lf 1008892086894460956) (lf 1597603) (lf 1597603)) (node (lf 16174669997) (lf 1008922871206674504) (lf 16174669997) (lf 16174669997)) (node (lf 122610379350171) (lf 138001460477994) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 8560172056890246201400) (lf 3162395) (lf 3162395))) (node (node (lf 1302663) (lf 117661971955796) (lf 1302663) (lf 1302663)) (node (lf 1414164371814629402) (lf 8486511196778003169364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074085041039229124) (lf 7969660047360073564168) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391829)) (node (node (lf 1269787) (lf 8265123224305089069100) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 9150639029324633423974) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 693631311247785996) (lf 69826438324327) (lf 69826438324327)) (lf 14362402902)) (node (node (lf 12013854883) (lf 8486340043499488362550) (lf 12013854883) (lf 12013854883)) (node (lf 14295916691) (lf 137998775877654) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 8560199058696801173524) (lf 2039929) (lf 2039929)) (lf 128652189614186))) (node (node (node (lf 10000375941) (lf 11543756844) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1117018059967332424) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 1103509464403476536) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863))) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (node (lf 860289795624386718) (lf 9150566962934502342742) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870068535266394310) (lf 828737101985218568) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 9150666019036560490540) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177961) (lf 8560036924712169029644) (lf 16175177961) (lf 16175177961)) (lf 1116991672963498036)) (node (node (lf 1026919682161262724) (lf 8265105215404137693238) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9003002018649834406036) (lf 137999044395034) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 8560181045397803286550) (lf 2007277) (lf 2007277)) (lf 136349911810076))) (node (node (node (lf 1188959098322862084) (lf 117659958689846) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339772698647) (lf 9150548943038434689100) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610177982622) (lf 1130514570432561222) (lf 122610177982622) (lf 122610177982622)) (lf 3211577)) (node (node (lf 14295670933) (lf 136355548954736) (lf 14295670933) (lf 14295670933)) (node (lf 8338874188302428700867) (lf 8634085152666482901082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835916005) (lf 8781478916191355863048) (lf 136904835916005) (lf 136904835916005)) (lf 3482023)) (node (node (lf 990878240020267148) (lf 8412634130898297126964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1495237412451287052) (lf 1130534357481406472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056439) (lf 6789095454835348815892) (lf 2056439) (lf 2056439)) (lf 112159246352456)) (node (node (lf 32438747504683) (lf 1116992771602710582) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191327264458147414166) (lf 138001997414432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3187075) (lf 891817184522125344) (lf 3187075) (lf 3187075)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1138821) (lf 918820094346887196) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 1008908579568877626) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930391) (lf 1130507971215212582) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 8560199068592405823526) (lf 3211535) (lf 3211535))) (node (node (lf 112711552966797) (lf 15033172040) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 1117004866230616140) (lf 12416639157) (lf 12416639157)) (node (lf 15772442819) (lf 6789032397843495747592) (lf 15772442819) (lf 15772442819)) (lf 3457353)) (node (node (lf 12416376969) (lf 94566456295468) (lf 12416376969) (lf 12416376969)) (node (lf 56630687899719) (lf 1035951068054077536) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 7010429357724455305228) (lf 16175177957) (lf 16175177957)) (lf 1026906486007955484)) (node (node (lf 10625756950164884652048) (lf 8855446060660679245876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16175079629) (lf 1130488178797658132) (lf 16175079629) (lf 16175079629)) (node (lf 8523800679) (lf 7305793440084505690132) (lf 8523800679) (lf 8523800679)) (lf 1053962166686400519))) (node (node (node (lf 1409359877) (lf 9150638988642703196188) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1008923970718318664) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 138001997414442) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473693) (lf 8560181064089500958776) (lf 3473693) (lf 3473693))) (node (node (lf 1140957193) (lf 136353669906516) (lf 1140957193) (lf 1140957193)) (node (lf 137451705688218) (lf 1008922873220038740) (lf 137451705688218) (lf 137451705688218)) (node (lf 9003074085041038983332) (lf 675614713043927048) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539285)) (node (node (lf 50031738740763) (lf 8486511174787770613804) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 1080992561886003306) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090855) (lf 738667307118886924) (lf 132507192090855) (lf 132507192090855)) (lf 15301927012)) (node (node (lf 10773132750418740527108) (lf 837769594705231926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 8781695095570539806740) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 131950724497520))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (node (lf 1387139475112869908) (lf 1117019159478976584) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 69825498701915) (lf 1130514569895690302) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 8191327255104513048646) (lf 3309867) (lf 3309867))) (node (node (lf 46732801187861) (lf 15033417824) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 8634085150467459645526) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 7453232278088559411208) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457381)) (node (node (lf 18143888236557) (lf 8264961099116549947444) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 1130504670667014152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 8191210129628363997196) (lf 974947) (lf 974947)) (lf 1008906381149601846)) (node (node (lf 10846928735012479320070) (lf 981884782781349942) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1761367) (lf 1130512368456482842) (lf 1761367) (lf 1761367)) (node (lf 8523735135) (lf 855768595756744730) (lf 8523735135) (lf 8523735135)) (lf 8486276978811053899804))) (node (node (node (lf 9195012228) (lf 126456051843126) (lf 9195012228) (lf 9195012228)) (node (lf 105015777091751) (lf 981896877409255500) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321437) (lf 1103509465343000646) (lf 15101321437) (lf 15101321437)) (lf 3391803)) (node (node (lf 7822230220957683957892) (lf 7527082324569524437036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 55530505183301) (lf 1026940570264436826) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 7969876220142187741192) (lf 136355080093924) (lf 136355080093924)) (lf 3539315)) (node (node (lf 2214846487) (lf 8265096207105371308084) (lf 2214846487) (lf 2214846487)) (node (lf 13758980237) (lf 1130488178260787212) (lf 13758980237) (lf 13758980237)) (node (lf 2056419) (lf 8781343814799604269076) (lf 2056419) (lf 2056419)) (lf 125353386082376)) (node (node (lf 90067113590792198824411146) (lf 1116994970222919738) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798001593970114710) (lf 1130494776941264932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 1044943972181000224) (lf 3252619) (lf 3252619)) (lf 837755297430192156)))) (node (node (node (node (lf 1204359) (lf 8265105201110486532124) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 1053944575842664506) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 1130514568285077542) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 1044942872669356074) (lf 3326223) (lf 3326223))) (node (node (lf 918828892453707914) (lf 16107044936) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16711622839) (lf 9150548947436481200212) (lf 16711622839) (lf 16711622839)) (node (lf 57731139018789) (lf 666607513789169672) (lf 57731139018789) (lf 57731139018789)) (lf 3260747)) (node (node (lf 14564139157) (lf 918828890439909420) (lf 14564139157) (lf 14564139157)) (node (lf 98531217821735768226848774) (lf 9150666047623862812768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909)) (lf 1116978478823964700)) (node (node (lf 1297089471455658000) (lf 9150611980239078457396) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1966304) (lf 1130507970007253012) (lf 1966304) (lf 1966304)) (node (lf 7986798647) (lf 8560172037099036901396) (lf 7986798647) (lf 7986798647)) (lf 1026943869403299936))) (node (node (node (lf 2483134469) (lf 1116978477951549468) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 1053962166686400584) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 134705744511018) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 8781623057767711047736) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 9150639019429028773972) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 7969669054559328321544) (lf 57731273252903) (lf 57731273252903)) (lf 3227993)) (node (node (lf 85232590957989897477251082) (lf 1008900882987483180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 57730333745161) (lf 1103463281693196296) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080995317913796782) (lf 855760899175350284) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 16107233392)) (node (node (lf 125905692565667) (lf 8265060179407863906358) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531270608053633044) (lf 1130512368188047382) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521933496) (lf 882787994900365334) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 98966515908636))) (node (node (node (lf 188423) (lf 125356405981236) (lf 188423) (lf 188423)) (node (lf 101716973625493) (lf 128651317035080) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658228184424664121374) (lf 1103490773510832196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375413) (lf 8781695132953935151192) (lf 3375413) (lf 3375413))) (node (node (lf 14295408787) (lf 15301853284) (lf 14295408787) (lf 14295408787)) (node (lf 13624713411) (lf 1026938371241181270) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 882780298319052808) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 1279038238836817932) (lf 918833285130944564) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1053954476615417994) (lf 1103490769484300296) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 811059) (lf 8191237151226128269324) (lf 811059) (lf 811059)) (lf 1116992772475125814)) (node (node (lf 88859811120685952352403462) (lf 9150593966940080570422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151174) (lf 137999715434528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884494345342271550) (lf 7231871359099246788634) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 7822230220953321111580))) (node (node (node (lf 614411) (lf 12482838586) (lf 614411) (lf 614411)) (node (lf 135802505322647) (lf 9150593979034708475980) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (lf 3211583)) (node (node (lf 10256777031044682629126) (lf 8486313016404165951532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377182403) (lf 8855491117547673960538) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 7453376393276635529224) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3449251)) (node (node (lf 6375596059) (lf 9150539922645040398388) (lf 6375596059) (lf 6375596059)) (node (lf 15906480325) (lf 1130504670935449612) (lf 15906480325) (lf 15906480325)) (node (lf 1859763) (lf 891794094777696276) (lf 1859763) (lf 1859763)) (lf 963886877550231636)) (node (node (lf 1417261) (lf 8633995063081749282874) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 1130507971080994852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 8191237164420267802660) (lf 3318163) (lf 3318163)) (lf 9150422815860589019164))))) (node (node (node (node (node (lf 548869) (lf 1053928081825792028) (lf 548869) (lf 548869)) (node (lf 11611185293) (lf 9150548933142830039098) (lf 11611185293) (lf 11611185293)) (node (lf 66526963769429) (lf 1130514568150859812) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 8781623046772594769956) (lf 3260681) (lf 3260681))) (node (node (lf 24740152582149) (lf 131953878499386) (lf 24740152582149) (lf 24740152582149)) (node (lf 9076653869361651826838) (lf 1026932873683042380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 1103512766159634536) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 14429708439) (lf 819749698637578284) (lf 14429708439) (lf 14429708439)) (node (lf 954875284410613892) (lf 1117012562812010586) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1126030764565946570) (lf 8560199052099731406856) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 3383707)) (node (node (lf 12819095707) (lf 8265123228703135580212) (lf 12819095707) (lf 12819095707)) (node (lf 8707854107422429315212) (lf 1130514566540247052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 7231871355800711905300) (lf 2007253) (lf 2007253)) (lf 981902375571374166))) (node (node (node (lf 1597579) (lf 8412724189696705167388) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 1117004865827602504) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 1130531060959739942) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 7305793459875714990136) (lf 3227927) (lf 3227927))) (node (node (lf 81605370723245044590002182) (lf 131955086458956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 9150566961834990714964) (lf 1531963) (lf 1531963)) (node (lf 130307766132933) (lf 7231790284410349322248) (lf 130307766132933) (lf 130307766132933)) (lf 3490125)) (node (node (lf 972878684649324680) (lf 8412679162496524402732) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 126458200121478) (lf 9150666049822886068324) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826572574827) (lf 7305586270103599759372) (lf 69826572574827) (lf 69826572574827)) (lf 1105992)) (node (node (lf 11208532131) (lf 1080962875072053300) (lf 11208532131) (lf 11208532131)) (node (lf 14430150867) (lf 1130525562193559572) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 8560181044298291658772) (lf 16577781975) (lf 16577781975)) (lf 126452293746699))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 1117015860944044104) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 1130514569493037112) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 8191246189211708604484) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (node (lf 12819325103) (lf 8265123247394833252438) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 693629112224530440) (lf 131407277777095) (lf 131407277777095)) (lf 3490139)) (node (node (lf 6862900449933387776138) (lf 1035922480751755308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 50032947060803) (lf 137997836353544) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175194345) (lf 7231871351402665394188) (lf 16175194345) (lf 16175194345)) (lf 1138814)) (node (node (lf 810742502000967812) (lf 9150539923744552026166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119311307415701) (lf 134700509429786) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 8560172038198548529174) (lf 2056379) (lf 2056379)) (lf 125354795368476))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 9150539935839179931724) (lf 1499191) (lf 1499191)) (node (lf 123160269373654) (lf 1103509465208782916) (lf 123160269373654) (lf 123160269373654)) (lf 3522869)) (node (node (lf 14295474325) (lf 131957099724906) (lf 14295474325) (lf 14295474325)) (node (lf 15235342531) (lf 1080981566769725526) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 7969822176946659196936) (lf 66527500738633) (lf 66527500738633)) (lf 3539307)) (node (node (lf 86321998758028) (lf 98964502806580) (lf 86321998758028) (lf 86321998758028)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 8559964871516177481748) (lf 2007267) (lf 2007267)) (lf 1053944576446644282)) (node (node (lf 1035927981061849222) (lf 1053942376819408950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415303) (lf 134703328296992) (lf 135804250415303) (lf 135804250415303)) (node (lf 991329) (lf 891803990382395424) (lf 991329) (lf 991329)) (lf 810733703289798684)))) (node (node (node (node (lf 548899) (lf 8265060165114212745244) (lf 548899) (lf 548899)) (node (lf 129753983254668) (lf 8855419042361449857082) (lf 129753983254668) (lf 129753983254668)) (node (lf 123709622509781) (lf 1130534359360454692) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 8191237165519779430438) (lf 3244301) (lf 3244301))) (node (node (lf 81000834017446539126980612) (lf 14227767368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 171527639580724) (lf 1053954471447314508) (lf 171527639580724) (lf 171527639580724)) (node (lf 15772475619) (lf 5682227753418909384712) (lf 15772475619) (lf 15772475619)) (lf 3260743)) (node (node (lf 10134659209) (lf 1035922479140896812) (lf 10134659209) (lf 10134659209)) (node (lf 1026937276964839556) (lf 9150612004428334268512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726117) (lf 8781695088973470040072) (lf 15906726117) (lf 15906726117)) (lf 774704907143184412)) (node (node (lf 14966841503) (lf 8412724202890844700724) (lf 14966841503) (lf 14966841503)) (node (lf 6375989319) (lf 1130534357749841932) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 1044916484390076436) (lf 8121147495) (lf 8121147495)) (lf 117657073336406))) (node (node (node (lf 7158066364012550996100) (lf 9150611967044938924060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974447) (lf 1053958868151468104) (lf 1974447) (lf 1974447)) (node (lf 121510733373595) (lf 134703328297002) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 8781532985775163473976) (lf 3195163) (lf 3195163))) (node (node (lf 1433735) (lf 123159530176596) (lf 1433735) (lf 1433735)) (node (lf 1414162721943142426) (lf 8634085149367948017748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074085041039229092) (lf 8191020976244990836744) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424597)) (node (node (lf 32437539397651) (lf 8486484153190006341676) (lf 32437539397651) (lf 32437539397651)) (node (lf 40136939708425) (lf 9150666050922397696102) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 6789095450437302304780) (lf 69826438324303) (lf 69826438324303)) (lf 14630871130)) (node (node (lf 15235080355) (lf 8633913996089433210934) (lf 15235080355) (lf 15235080355)) (node (lf 14698602707) (lf 1130493676490096662) (lf 14698602707) (lf 14698602707)) (node (lf 8121147481) (lf 8191327227616722354196) (lf 8121147481) (lf 8121147481)) (lf 1117024658043895920))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 125352782102600) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265136760400524181660) (lf 1130534360702631992) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195179) (lf 8560262135479863541828) (lf 3195179) (lf 3195179))) (node (node (lf 12013756563) (lf 128657893703776) (lf 12013756563) (lf 12013756563)) (node (lf 1564857) (lf 981902374967394390) (lf 1564857) (lf 1564857)) (node (lf 9076870068535266394278) (lf 891787497707929608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375461)) (node (node (lf 8043618172539877081226) (lf 1080958477025542188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99739700883462732043010058) (lf 134699301552136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177961) (lf 882782497342308364) (lf 16175177961) (lf 16175177961)) (lf 837769590141796359)) (node (node (lf 8412526040113556504708) (lf 9150548930943806783542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9002984002601856041108) (lf 1130504671874973722) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 747682203089240090) (lf 2007261) (lf 2007261)) (lf 10470015004))) (node (node (node (lf 9740205138888510980100) (lf 119858981978166) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307581975) (lf 963882478899740748) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1103500669249847366) (lf 1843297) (lf 1843297)) (lf 3227961)) (node (node (lf 99516339626117) (lf 16107159664) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 7305766411889671651336) (lf 136905372803303) (lf 136905372803303)) (lf 3359091)) (node (node (lf 120956816359564) (lf 8486421107193269551156) (lf 120956816359564) (lf 120956816359564)) (node (lf 182524098150412) (lf 1130484879725854732) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651)) (lf 116557292929096)) (node (node (lf 58827026571307) (lf 981886979388538938) (lf 58827026571307) (lf 58827026571307)) (node (lf 9076798002144061571222) (lf 138002265882656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 891820483057057824) (lf 3195139) (lf 3195139)) (lf 8486322014807327686684)))) (node (node (node (node (lf 1204357) (lf 8265096193911231774748) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 8634112156672061128762) (lf 7449468971) (lf 7449468971)) (node (lf 15101272279) (lf 1103489671985922086) (lf 15101272279) (lf 15101272279)) (node (lf 3244303) (lf 8560262118987189125158) (lf 3244303) (lf 3244303))) (node (node (lf 774704907278172292) (lf 15301640264) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136901614297269) (lf 8043744303011894837332) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772442787) (lf 7305541231908302716936) (lf 15772442787) (lf 15772442787)) (lf 3162443)) (node (node (lf 14563860617) (lf 8265060173910305767468) (lf 14563860617) (lf 14563860617)) (node (lf 98530627489893313900199942) (lf 8855491120846208843872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177933) (lf 7305577262904345001996) (lf 16175177933) (lf 16175177933)) (lf 1035913685262712860)) (node (node (lf 1297089471455674396) (lf 9150593965840568942644) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 16107962572) (lf 137998641659924) (lf 16107962572) (lf 16107962572)) (node (lf 8523800663) (lf 7453367392674450538516) (lf 8523800663) (lf 8523800663)) (lf 1053962168901124186))) (node (node (node (lf 2483101701) (lf 1053928083168247836) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1053959967663112264) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 138002265882666) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 8781541992974418231352) (lf 3490077) (lf 3490077))) (node (node (lf 2214731789) (lf 14228111444) (lf 2214731789) (lf 2214731789)) (node (lf 137451504287898) (lf 9150611997831264501844) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892455) (lf 6789077433839769534472) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 50031738707987) (lf 8634085127377715462188) (lf 50031738707987) (lf 50031738707987)) (node (lf 57730333745221) (lf 1117021358905032810) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058031) (lf 747674506507845644) (lf 132507192058031) (lf 132507192058031)) (lf 15301959780)) (node (node (lf 10773348923200854310916) (lf 918834384642572342) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1744981) (lf 1103489670912180246) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 693636808134836246) (lf 136905775456473) (lf 136905775456473)) (lf 136348502573176))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (node (lf 1387137825643986964) (lf 126452293746760) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 1130522266477199422) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 8560262136579375169606) (lf 3440941) (lf 3440941))) (node (node (lf 10182981046450943836164) (lf 126459138850916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5033730115) (lf 8855446079352376918102) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533)) (node (node (lf 15944730714125) (lf 9150404814656219037748) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206375243971) (lf 1130507969201946632) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 8560145011103226118156) (lf 974931) (lf 974931)) (lf 1008906381418037302)) (node (node (lf 10847144907794593103878) (lf 8412724203990356328502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232775720983) (lf 1130514567479771162) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735103) (lf 891797393312579610) (lf 8523735103) (lf 8523735103)) (lf 8633850931400998748188))) (node (node (node (lf 106507) (lf 131953610063926) (lf 106507) (lf 106507)) (node (lf 105015642841255) (lf 8412724216084984234060) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321433) (lf 1130531063107223622) (lf 15101321433) (lf 15101321433)) (lf 3440955)) (node (node (lf 1237015) (lf 7822230229749414133804) (lf 1237015) (lf 1237015)) (node (lf 55531042054213) (lf 8634112174264247173210) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355549880550) (lf 8191237149027105013768) (lf 136355549880550) (lf 136355549880550)) (lf 3252619)) (node (node (lf 6375612447) (lf 8412670159695316156468) (lf 6375612447) (lf 6375612447)) (node (lf 112713566560397) (lf 137998104789004) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 81366679289876) (lf 2056403) (lf 2056403)) (lf 9060728904)) (node (node (lf 90068884478223274941366282) (lf 102263037689914) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 137999715483684) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 1044953867785797664) (lf 3260675) (lf 3260675)) (lf 8043618171436002656284)))) (node (node (node (node (lf 1335431) (lf 9150548916650155622428) (lf 1335431) (lf 1335431)) (node (lf 1433767) (lf 9150666026733141884986) (lf 1433767) (lf 1433767)) (node (lf 16711950553) (lf 1130522264866586662) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 1044943972181000234) (lf 3195157) (lf 3195157))) (node (node (lf 7527046286980775231620) (lf 16643981384) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515701) (lf 963886876946251860) (lf 1515701) (lf 1515701)) (node (lf 1603338648727339076) (lf 6051198663690790535176) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3293515)) (node (node (lf 14564139145) (lf 8265096202707324796972) (lf 14564139145) (lf 14564139145)) (node (lf 98531217821735768159698950) (lf 1080987064327864416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 5682272791614206427148) (lf 15906480301) (lf 15906480301)) (lf 85771236130844)) (node (node (lf 1335331) (lf 1026919679543509044) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 1103489670777962516) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8781532965983954173972) (lf 7986667575) (lf 7986667575)) (lf 1035951068658057312))) (node (node (node (lf 4630618117) (lf 11543314476) (lf 4630618117) (lf 4630618117)) (node (lf 12550840499) (lf 1080983764853276744) (lf 12550840499) (lf 12550840499)) (node (lf 14832853197) (lf 138004682096682) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 8781695115361749106744) (lf 3244321) (lf 3244321))) (node (node (lf 1812127763) (lf 14362329174) (lf 1812127763) (lf 1812127763)) (node (lf 11732412989545260630046) (lf 1053958869493825620) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029808136231) (lf 8559964864919107715080) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 8486529189186280128556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12101532535098123534404) (lf 1130484879457419272) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131957436268718) (lf 891789696731185164) (lf 131957436268718) (lf 131957436268718)) (lf 16107266160)) (node (node (lf 125906229436579) (lf 8412634131997808754742) (lf 125906229436579) (lf 125906229436579)) (node (lf 1531272257522401300) (lf 1130514567211335702) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 891795194289324054) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 100066027552796))) (node (node (node (lf 319495) (lf 126455917625396) (lf 319495) (lf 319495)) (node (lf 1098979476296319140) (lf 1117024657037197384) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658223678075989245982) (lf 1130512371275055172) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391797)) (node (node (lf 99516339626131) (lf 128658296356966) (lf 99516339626131) (lf 99516339626131)) (node (lf 14161584323) (lf 1035945570495938646) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 891787497708011528) (lf 57731273498697) (lf 57731273498697)) (lf 3359083)) (node (node (lf 86322065875085) (lf 954862082686779444) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173263995018) (lf 1130512367248523272) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 679987) (lf 8560172032700990390284) (lf 679987) (lf 679987)) (lf 100064618856502)) (node (node (lf 127005875298467) (lf 1008906380545622070) (lf 127005875298467) (lf 127005875298467)) (node (lf 103367511405016791359471638) (lf 137999849668640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040505) (lf 7305658335394219212826) (lf 1040505) (lf 1040505)) (lf 8264952078723155656732))) (node (node (node (lf 1155211) (lf 117660227125306) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 1008918475173527628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 1130534361910591562) (lf 6913040483) (lf 6913040483)) (lf 3244351)) (node (node (lf 10256777044238822162438) (lf 9150395803058917769260) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377247941) (lf 9150639022727563657306) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630361895557480490) (lf 7969885227341442498568) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539321)) (node (node (lf 4228112407) (lf 954862085505450036) (lf 4228112407) (lf 4228112407)) (node (lf 13758931085) (lf 1130507969470382092) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 999880487445200916) (lf 1728691) (lf 1728691)) (lf 1026937272333533268)) (node (node (lf 24741897609229) (lf 918836587021303866) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348809) (lf 1103489671851704356) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 8560172045895129923620) (lf 3383707) (lf 3383707)) (lf 837755301054070812))))))
set_option maxRecDepth 524288 in
private def p26482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1832796cee316f13cae2e285c317962f5c25f8e8717a93ca62508ee58ac23b943674f278baa2c02792c04f012d3c8e381864e9e4305cc0aa80a7011a184c380860a9e3f01fc02280969e3b171c2e18a1b0a4e285a78dc5cb1df505b62e58045008e05b278cc38d072231b278bc617014d2d2e5a580709e2b1bdc3464f13834a075a771c07f0b8a170c7714f1185b20f6c18f4f0f8b8a0fa42364f0d89f60b64212835483a302040e84f0b9d0e31ca784c0bb017e3bac5e64f0797aa3a1c5eb4f0591ce07c44434f0180da000c07d4eef809239c22fcc0bf0bf13b7e02e80fa9dbb020c0594ed59802029a2fcc5f9014d3b0637b86269803189c37b86168bf317e430c4ba997522f640c08baa975305e40be8bc09697001c18c484189f62efa321c07900f62f322f8c52d11f917b6380862284eb0174777425180ba00dc05c81ed80da029c76a8600836f0894033827503c506d66008b4b065e3012000c5f5044a019c000807f03da171c2e285c3036a0b34118818f030e078c6428bdb005a0d8c63f8425118a178446441b583da07f40008841181e30fc0d185f5059e313c133827b178a01745f98edd1dbe03ec31185ed0c8606d431285f10bde01ec03f8043036e00dc76041b78b8a170c0db801109320b4c1b08c7f05ae0c2463541b5806201340da82511751010e0d1807b06fe0dd46358c7f00860b5c0084edf817602fc7758bda8beb3b7c614800100fe088478085f51e070b3c76580b28beb30fc109807b00be063c0c58c85178a3b3c05386170bea192476c826d059e313a780c00117e602e45b68efd808a39c275dc64b0bf317e431480fa9083000410381ec8d3b05e407d4647844a0a12316c03500d907ce3808646800307cc054800083e72e3c5f980b7044201dc2e58c3f0c5a0004056818f0316061c6428bc517b605ac0aa80bf00ba3b3c76e85c31dda029c1098c2903c6099c07d86230c4a17b42f8863b0c5e065409d813908aa07cc41b400183da2fcc1108b8f03fa171c1668267000205440aa8ef517b5000605b8edd00ee064c31d863d0bda17c4311860d01160004001803b006603ec5d48b6d021e2f12316c221003e02cc5c781ed17e600a47758bdb02aa30fc2e4820f034e30a4109805f005a02dc76e80770b8a170c0c7818b06c632145e28c7f1d9e02fc212862c8c6717c431e81928c5b04ec053862f0e0618520f6c841187e01ec5f98edd1d7602a40c7818b030e32145e28bdb1d9e3b4c05f81ed016e02e45c78b6d008a026c1b2837506fe31fc635842505ae04ec1a786330dd21a720f6c0bf00ba01ec2e385c50b863bb405381ed03de287409c8a0d0c5a11542f68ef78c760652776c0bf00ba3bb275dcbf31dee3aea2fec5fd0c353aee61f8ef31d7609ec6148213034a099c5f98edd1dfa3c02388c5cb0b8e170c03f808102d61c6c0f887109e03017c0ea81930c8e1c0431d4eff8326029c76a863a9dfb3aec5f985cb016e02e45c78b6d00fe01140e880971df7043c0b44ebb859e3bcc1338bf31dba3b2c5e2805d1d7603ec31185ed0c763bdc0c980b701722e3c5b68ef9808a01d277bc1511dea3b4c5ed4ef58b8e17140a5c08102953b4e769815500fe2e3a779c5c71de308841664ecb8af215b40328067050a3b2a777c0bf014e3bb630986150c2e17b42f885f50c7618bc31381950276114c07e4eeb830e3ae2774c0fb00da188c38086008c3f1c0c30f4ee78aa608ca772c7070ddd3b8e1ba835e9d7702ec05f8eba9dc3020c1b145fd83aa17f43264ed78c9a029c2fe861a83a3171c2e28ed68393072400c81d09dbf2fcc76ec1710b8e17140b9817517b62f1476dc0811dad3b660d281d49daf03240a74ed58e02184a769c15102a605545d48b8f1da3013404b4ecf8b8a170c1c7838b1d9b31e47438c7e9d97171c05680af059921064208ec49d93210c6074ec39d8601d2763c067044a210e0d381e2908317142b68565054a16fc42688430832107c233884108b63212762c84b0bbe2132761c5c90aea1594024804b09653b067388b6c9d7f006c01681c69d7b012c7384ebb97b63ae62e385c51d4f02040a741af9d4e19ca0d6c1ad035e160275bc10905093ad606981228cbf1c1432f4eb18b123ac2759c59b062a0f72758c23d04c13abe2d28583053616fa756ce7d005d3aae0728eaa8cd31c1c3344eab8b0608fc15182609d53161c1d384130896039c1e64ea78e0e1972752c587047e03b413046f1887e174a35fc6f10ac11abe37e86ae8bff17fc35f84269d4710a41568ea18d8e1b3433d4e9f8d563a7638386be9d37160c27785ba9d33158436186fd0de13a5e1ee86ab0d6f1c1c35b42b58b8e0ad2330c6fd0cc13a5615282d09d2708bc0594e91874a10a2747c3fb1d1b0e841dc4e8b802e00ac1834e8983520ada743c08305c60d8a15bc5c7056d3a1603483250b4e0c8a741c68f1d031ba43144e7f847e097a73ec1a90356160273dc069064939e603483228b83160c2e041bb81b606ec01743f3844615021adc08306b50fb61f9857107d939de23a85d29ceb2d842128b669cdf020c16e8e6e9ce701a416d83249ce3018c03a4e6f86e20d6a1d9c3b1076615fc2b4825f1cdb07140df802e9cd715dc2b48e69889a174a368c7050da1399e28f8e65888a174a731c349085539861d583ad005d397e22983a5084d) (q (ReplayFast.packedGroup 6 0x99c3168c2318b22fc405c8c3b00f608544218c0b006e068c128806d0c021c0434485eb1f5a31f4743836318e600b416982dd03d6004463284b701f20cbc18d4fad8162170c1c4838d18e632147d1c4cb0a853e5627d8c7c8c5b002431681ed982200247d18f3b030e30547ca817100b601ec10a81ec9f4700cc01a8b791eb62e6279dc5c50b863cea316c0b10b8618b477fc3931eea3b3a316c18700b618b434487010c023e8c01b8eff1f5a2f9277fcfa3006e18b434487010c02016c77f8be11f5b02e40364fa7843a30fa77fc62d0d1a1bdc30b8f7102e202c402d85c300f6085405380b91dfe3e9627d8fac9f4718b434686f70c2e099c0c3817100b6210c7d18bfd17ba01ec10a80b9014d06d6054805b00d617142e18c071d0e0d8c60282d305ba0f6c0da83169f47210c5fb462d8c5a3bfe133818702e202c405680a900b617142e185c703c600a4016814d06c605445f78c55186e02e403d82151dfd18b613384c91ee2061c0b8807d0c5a13ec6168be1043a210c7cfc25117ed210e05880ad108518b613384c9016202b402d862d1f3e12dc7888ec90996210c6024ec984ce02c40568ec89f3f02c405685c303d6150c0d38c0e8c5b01f4264818702e202c42e18f9f0a8601f402d84b71e22132c6298bed0c5a30d27cfcc5b17e630fc316c21504a113260048f710312061c0e8817100b62ec45d68bb5178202e47d08bb300f6085405386130c2e1c0437b86010d1a18b41338f9f177e13ec2648bc49f3f02c405680a900b617142e18e8706c62ef401682d305ba07ac5dc84b71e030cbc18c462d83a206245e08fa1030e2ed40048bb1176608545d680b902e2016c03d80a70c321ba434086170dee1a3430987010c0213243164ee9896e0792264c0b100b6170c2a184cb099212dc5de8bc3066a2d2a316cf9f1789132605885c30992150a004c189030e07440b8805b0c5a00245d68bb5178202e410c8fa11f46029c30b86f70c923b645d94ebb8432076a304ced917c1076e02d86090d9619340ea800b000a3ba2004c62d031205c402d8fa50432076c00486090d96193476c8c3a8c13016c304862b1e01076e7d282190c5a05c402d80b9016a2ddc7ad8b9717c202f475d8ed880133e9410c862d02e202c402d85c31f4e1ba430c864b03aa076c00484b7014e150c7d5c3931d9d3e9e7d2862d03a2061c2bc856d03a60a247d58fa710f602c42e185db1f5b3dd45f94fab8c5a07440c385790ada074c14485c510dd3e9631681d1030e15e42b681d3051206240b880a900b617142e38f5d17ca316405c806d0c02181430387010dee1ba4311863f1f4e03ec08089d50176115c7d24fa997de3a1c5f64fa78c8218a40b880a900b617142e380fb020202ec2298fa5829a05440ca4f9f8bb60b0a7cec1710152016c2e285c701f6064c05d8f9e8c5b3e740e8862d16e200cc0c48bc11f42061c5da8219175a02e40b8805b1f4607b2316c1d103122f047d08187176a08645d680b902e2016c7d180a70c261c043008f5b0c5a2e427d1c07b17653e862e285c307160e3c5df8e8717793e760c3805b04de3d745f280b900da180430187010e06184c311860d1f3a084c6164f9f82a205327cec18717ca02e40c48c5902e2016c2e285c31f3a2e7405e80fd07b6314c7438c5500fa0e2c0534f9d830e2f9405c818918b205c4054805b0b8a171c7ad80c316fe053403b8151014e0e2c1c78f4b18a93e6e0b8819317b93d7e2e382211ebd3e6605f817900f60aa413781391f123b04318469397b60aa461f46858d0a1a4a7cbc5df10153e5605c8bde9deb05c477a8f3296fb05440aa865516f93e4e7a38192836f069c0db4f918bbe2ca27c7c2a902713e3605c80b517ba19545bb4f8b9e8a183a7c4c0bf01f53e1e0338f729efb3ae4061816e8e0b02042e585c50b8e005c029804f1ef919d638286749f0b016c05c8175032603ec760863e9f07018c02380749e4b11dc233465580fe081c79245fb8caa004436585fa9f03087c0f14f7f802e01147bec16f02993dee08c82d09ef304441684f77978a3dd62a5853e9ee7087c42146c18e0a1b027b8c5c311d63dc41528f728d5b1c143564f718b8623ac7b88f738bbe23a27b8c5c311d615942b685bf083e3dbe2f188ce9edb08e412a4f6b84720ab27b4c5df11d53d9e1b18c549ecb179459a4f638472094a7b0cc55071a316a7afc187059907460c281d09eb702042e285c71eb53d7604085c50b8e00cc01a8b7f173a3d6e061815f02993d6611d82bd05593d5e1bf809a9eab2f3427d8bd69ceb39d45a24f3b871e0e2c79d4ed181863baa5cac0a91da12dbe7aa8b9516de054c5ba4b9582b205545ca4f55972e2f240ab8b769ea3171c7a84f5384ba071a7a8c299059906be11c81ae9e9f0a7c0e34f339e662eac0b98bac9e9b17142e18c371d0e30d27a5c5c50b860d7c79a83651e9300cc0464f478c7e3d1637b86049e87054c0c94f418b8a170c5b08e8716bd3cfe03d8c109e6f3cdc02e85c50b8603f41ea819b08de119c61183db08a6115c60d8b011d0e13ec60e4f3d8b8a170c1c683911e7730747438c1a9e7301740538c0102053cde05d80bf1e6d06be12981af055919ce383867298ef12ec25f8c769e6f3bac5e54f358b8a170c0418e8706be0dd45c24f3382ea05e45e44f31983a12fc6364f2f8e06) (ReplayFast.packedGroup 6 0x29c27d8e8706c6185c7958bd505a60b7437b8bd30d1a3c0230dc61b17c20e4c33f817100b601e405386170dee1a3430d8b790c321ba436480f903162f8c61685db1826109461b4c1382e202b42ba856d08be11741ea846f186a2fee193839d17eb154c2674be3872619fc0b8805b00f2029c30b86f70d1a186c5bc86190dd21b2407c818b0aea15b418884d717c6305460e85db084a11cc22e4be3897e17146168c370bb6109457d4b798152016c2e285c306820d8c16982dd186230445e78f4c8c370e4c33f817100b601e405386190dd21a0430b86f70c921a3430987010c1603e40c580a90b8a170c30d8e8706be0d8c1b282d305ba3b8c5f18b7917ea2e140aa8f4a96f301e460c8b79007205540464bf580b612fc7894be380b62f7c5f68be9179f12fc780461b82e217142e18b970c3631525cbc5db05520b02189c5c50b86171c1898be48d1313ec506467f81f2062c13580090b8a170c2e380b9016a2f245f28bf117e62ddc7718be106272fbc15484fb084a283207cc0f906262eca0ebced703ad0c4e07c80b10b863ddc07c8bb1042609ac5e08fa100122eac2e285c306262efc30dc4250c1313ec793431380122eac03c81710152016c2e285c31d0e0d8c5de82d305ba12fc5dc832f06321a3437b8617014e02e45d6426b81f206345d8831300122eac03c818f176a08645d680b902e202c402d85c50b8609ac0eb84b70a862f1425f8bbd1d0e2efc1c680a70c2a1c0c3278bb3055213ec0fd4313834a2eca135c18d01f22eb405c8009175601e45d8818f176a08640b8805b0c9a1b2c30d80a70c921bdc33f86510162170c5d981a505520b040fd852f1eed03e60b8805b01f209ac344821904de2e5c30486490dee2f8433f8312973317142e1838d07223ea25cbc00917911a2607c868917c92df627d8c2c8d1303e4135868904262f82344c00917921a2413682cf17c5210e0c78be48d13016c0b886090c9a1b2c3158f888c5b07f40fa426b97be03e60b8805b017209ac0c780f918463cec2f58c2918223cfc10b80a70c26185c38086f70c76189c79b45eb8162132e2e18f7481f303e4136818f017200240b880ad00b60b3c5e78c4b00f202fc2658bfb006e068430686010e0217ac311801101fa0b4c1ea83db06463112265c009179e01e405c81710152016c5be8c2b03263bb41098641014e1ba41c5838f0c223d2c62340f9817200240b880f909962f3207cc17100b63e2431186290e021ba4300864b01f1183602d8605806e01b2265c21303b509ae05c800902e2016c13584cb17a202fc7c48f850c4605440aa870103da2dfc300806f0caa00dc5fe44cb82e209ac26580b91d75132e135800902e2016c5e58c151f12189c37b867f18220854189c2a9057d09ae07b8009032202e40b8805b06262f2c60a8079017e09ac609860d16f2132c0a8815317322e540fe8c11042a0aa432a8bf5023a00dc0d18c1f03ea194432786f70e061814313863d00de03f41ff819a899700245e580b902e2016c265460d80122f2c05c817100b60554265c31b09930aa4608431b817e01e40f581388627002405c8171015a016c2e5826f17a20f8c03c80bf063605440b4816b0326013431f86410dee1ba461685f30c0a189c30c821301fa029c1ea84c900de004418982d30646314a264c0a9006e00e45fe8c51040e3d5a18dc26f07c607b40048bd1017e01e407b8191017205c4054805b0b8a170c264806f0c021c042f58623002203f416983d506c6119c62a846f063513260548031006600e45bf81ef18a10c6e0048bd100f202e40b8805b00de180430287010dee17ac31f8011032a0b5c18d8c5087c7069461641ed81ee00240c885c503da3144197833918a6315c1f18f2483db00245e880bf00f203dc0c880b902e2016c0f680fd0c461c04305863b06360654237839906ca0dfc7a48b7e863702a40a98155173a2dfc02681ef86fe02620f6c0ad0b8a0f54233847718ae0f6462982db064507ae2e286310c5e1bdc38186270c7a03f40ecc19507aa11bc23340f9817205c4058805b0b86076c0368213043600140ec84b70a8630fa004c189001203e40f68c2281f302c42e181eb03de3bfc07c41ef80f601dc03e8b7b02033b8c61b40f9830e05c402d8101185a2f8405c81ef01f2029a0f7c0b10b8608747ba8c3e81f313245f080b901f20c6a080c1ef01f213240c3817100b604040018f5d01f6085476a410183de07ac07c84c9030e05c405880ad0152016c2e285c30b8e04040a68029005602ec1b180fb0c521ba430c868f014e085410b81e518aa316c25b84cb1e22314a0f7c0b503dd04060c381710162016c2e1810103de18340538215042e3dd462d460d81f213240b8805b0c26185c38086f70c76189c07d80bd1f3a2ddc7ad8b9683df3dc405885c301722ddc7718fa517dd04060a88f71030e05c402d85cb010a02d40b7810103fa07bc0ff80a70c261c0431d8f9b05a2069c3828f52820302d40f580f90992061c0b880ad00b6022c307860d0dee1c0c31386150202029c1ea83db042a085c6298c5b09960c9a0f5c0f9099206240c3817100b631645f88c3b017201ec10a81eb014e0c6e30986170e021bdc31d86271f3907ae0c480b10b8a170c7d68c7d1d0e31cc1c88f75190903e626480090312061c0b880b1015a02a402d85c50b86))) (q (ReplayFast.packedGroup 6 0x5c402d819f17720b040c885eb0002085c05386130e0218ec0da827503262fc213ac1b501f204bc0cf8009058206442f58001042e2ee432181710b8a170c2128ba71d0e2fbc13a8bbe974f04bc004864302e22fb413a8bbc836b002407c8643025e2ee40b8805b033e0b040c885eb0002085c05386150e06193c2e285c302a204cc0da8ba718e506d60998151001203e4321812f177205c402d819f058206442f58001042e029c30b86f70d1a1854381864f0b8a170c2128bc31d0e2fbc5df815302aa2e945c38655172a07f40da4bc3884a2fb46368baf82aa3cd2160c0f9025e2ee40cf80090c8605c402d85c50b86062c34782a9042a029c5d786150e0618bc32785eb0272002c0fd82c118e632147438f9485830024321817100b6029c30c86e90d0204bc1604bb9816217142e184cb1f5631cc7d68ece975f0544097819f03161a3c10a82a90012190c0b8805b0b8a170c05386150c321c0c374864f0d0217ac5d78c73190a2e9e5f88e8702a6055463e8ba7171613ec5ca81fd03f12ebe347821505520b062128a0f0bb60b02507c5c50b863b32347c5c50b86314c62c8e87084a31520cfcf4d084a30ea097c0090c8605c402d85eb1e0e04bc5ed8bcd1e7e085c053412f833e17ac2e285c30b8e04bc3478a0d141e063c6168c5b1eba13ec62a4a0f8b8a04bc2e185c70d1e28345088f0d0bd60c4400485750ada0644000852d0a4e282c7a48a0e8d1f04bc786819f02e2016c5d7868f031e210c18d8bb48d1f3c3478385eb0012190c0b8805b032200045dc80a7042e1a3c05f8bb297732ebc7ab80bf17712ebe7868f070bd604c475d818f0d1e2eba097c12f1e1a067c78385eb0012190c0b8805b1f362f0c0538f77062217142b685c30aee0fd40c88c0b00012f0e78680090c8605c402d86130c2a1c0438186010c7618bc09d8003017e2eb40ca806f08de0cd41ce855317853e6e0978f0d033e3c1c2f580090c8605c402d81371eae029c3478f77831e3d9e616821718b51a3e00481710152016c2e285c30322000410b8bb318760f6c21281ef186e18a41b186e905a60b743478317065e30c20eccc4703b207ba7abc6170dee189c30987010c763c340cf817103263d5a5dccf0d1e0e03e405880ad015217142e18bc1084a2efc1b18ee905ba2ee2786c19f1e0e17ac004864302e2016c07b818b188e30b462d8217014e185438186991eba3c3462a4f5d801203e43218f0702e2016c0cf85eb18b630b410b80a7016202b405485c50b860d8c77482dd18a104be099812f1d76063c2f58ebb0002062c18885c50ada170c2bb83f5175e302e10b8bb318760f6c5648531159d2ebe75d818b02a2067c78380090c8605c402d80a70c26185c38086f70c02189c7ab81550c0a07bc1ed8b8b0caa0944605460580b62dc432a8605175d3d5e0b8805b1dda2eb41ed80fc9d7705440cf8f070bd60024321817100b630b462d8be5042e054c0aa80a7173a2dfc30a8655172a1c0c5fe81fd0bde193c75d41b58012190c0fa81f90346303c60584fb03693cfe78385eb01f2002405880ad015217142e18f3706c63ba416e8bd29e770d941af4b9b97c2054c5cd4b8197662dc45d78b950c5b068c31641ef80b603f20cfc0090c863c1c0b8805b0bd63c2c05386130e0218ec5c08f37033e2f8478c8f250c261c04300805b02a2054c32a8b9b17ee013401b81ef18620cbc038419f8bd62e0479b80090c863c1c0b8805b1e16029c30a87030c9e0aa40cf81f503fa3cfa0cfc5eb17023cdc154800901f2190c783817100b63c2c05386190dd21a0405880ad033e3c2c79d81e29e7f17ac5c08f370552002407c86431e0e05c402d8f0b014e18643748681062202c405685750ada08cc79f8f498aa6133279fc1e91e77099c15f4f3780123c9e7b88f5517b50d5627d835483df02a40f74f2582e2064a78ccbe100122f340b88b7b02aa064a412c5c50bb610944124f0b842a3e9a5c0cf070bd6002407c864302e202c405680a900b617142e1835f06c60dc47718365170230fc618821d1dd2029a5c0cf07001203e43218171016202b402d8215014e3ba45e98b8100663c845f44ee98c2e1bdc34682d3005a016c1978ee906313c1e2f58311001205c402d8391071e312c5ed8c3f000232147718c5b031a2e3c1548bf3178a055418d4f0187aa3bfe05f80fc9ddb210c5f847f582aa1fd276bc4fb0bae287276ac5c31f45003e10a82a9001a003c09f834d03f53b3e7438c7c9d7730b400486430152016c2e285c3006e068c00881f705a6315e27d8f6698973c6463c838918fd311e62c818d1769311630980a698333b8c62a4c138c862f340d281d68cff17142e1838b071e3c1a135ce8718a503e62e180b11eea03e40c5826b0c37186c10d821d1829186e614821918b509ae33f80f9031609ac30d8c2917e6316c6428c3f00122f6c03c817100b63b3c05386150e06193c31780a90b8a170c15481a503ea07f47698139027a000c2128c7f06be0d947908b799dc62e3a30dc67f01f2062c13580090b8a170c30d8c2318b22f6461d82a916f20e341c88be39e1631f25bccc3b034a00245ec807902e202a402d85c50b86029c30a86170e061bdc327868d03f613ec63e8e8706c631cc16982dd097e3c04632461b872619fc00481710152016c2e285c30c363dc43218bcd1eaa) (q (ReplayFast.packedGroup 6 0x20c2e3819f182212fc50d8133014a00cc79d808c83db10940f682750442315213ac1eb084a31fc61b81ed04223eac0be807900b609d4189c17d0c321ba43408b9683db07ac2128c7f186e085c7d5817d00f2016c0f68275814e02e45f741ed83d6109463f8c37042e05f4003805b0b8e185c37b86270c9209d40f68c5484eb1864374868104ea31fa160cc7f0aea15b42e384d71e62286a13ac21702fa2e5a0f6c2cd04ce09d40f68c1c84eb016c76c4251844606d20fdc17317e107b613d8f89032507ae11184ca801310940be807900b602947a68c31016a00cc1c7832f0012029a0dac5c50b8604fe041807186c60084059406f834a17f405340098c2e3d1403840078b8602c40048007016a01bc5ba8ee31eea3cda097cc8507b62f12080cee3171503e662c8b7f084a3062052cc3b16f61094080406f800e02d405c85c50b862f845bb8ee317de17ac5f984fb00de0aec7768425118501be00380b9016a2ddc7718bef17c217ac5f984fb0b8a170c2e38be500de0aa416b8a0d17d20d1c1bf89fc80df001c05c80b516ee3b8c5f780f917c217ac5f984fb0146002432180ad0b9615e42b68be506260aa45f8818d175a02fc0378f8d17ba05a40d38207009e3dcc7a9828280df016c01b81a30bf607ea003c0f9001202c42e285c3025e001c5ea8e871daa3cda021c2a9027d001e052812f001203e432181710162016c2e285c30b8e06d40c7818d03b217ac00381eb1d0e010c037862f0e061854053831b1ec20aa45088a0d04ea14bc5f9406f827604f405f82a91769010e05880f9025e063c0ec80090c8605c402d8b710ca2029a003c5eb036a06340c780a5025e002407c864302e2016c2e285c30b8e0544128800700163a1c18d8f61017e0aa45088a0d027e14bc3188bf3141e1bdc0aa83450be6189c5c78f8913f6010c764400b97da2ebc625400782a209442f580b101f204bc0da818f03b2063405280090c8605c402d85c50b86029c30986150e021c0c300862f0c9e1a6400582c11d0e0d4c05f813f05522f9462a81ed06aa001c0374353976a2efc00783548583314c154862c84a317ac05880f9025e06d40c781d9031a2dc45d341b5814a04bc00480f90c8605c405885eb036a07640c58001042e2f845d98f0904a204ec319862e84a303e40da85eb016204bc0ec8001042e2f847a68bb9014a002432180a900b617140a88b9b02aa2dec32a804d172a2fdc04c803706ca01b430087010d2e0d4c294853104622c120dac5eb01f204bc5dc80a50012190c0b8805b0b8a170c05386150e0618bc34c8b9d031600040da813b001a02fc5de8bb31d0e18120dac0090c8605c402d80a70c2a1c0c34c80a50b8a170c16081b51d0e094400680bf0c0b0d545df42518b8617140da8e8705820024321817100b6029c30b86f70c4e18543818699014a09445d68bef06aa03f41ea8ba484a3170c2e28e8702a20024321817100b6029c30b86f70c4e185438186990c261c0430080a502aa18140f783d5174a0d545c3865504a2301a5d2c0ad05a60c8a0dac151025e0024321817117da2ef40aa81b485830544004864302e22f845d9815505822dea5cec6150e061a64327862f0c8605c42e285c303222e7409e813b001a2e8c1548c5318b63a1c1aa8c549747186437486c90c2a1c0c34c8c2d1e9a30ec61f834f0bb60d9422e846f07312e760b880a90b8a170c0a88b9100162e8c6298be51d0e054c0aa8c55173a2dfc27d804d06a60d9404c4ba38b8a170c2e382a90c5a28445068e871733176c7ca400b97e6316c76982a903fa04fc00581f497233de45cd461d8c3a029a0fcc2a90b86171c76b4193978210945df4137990a109450740a5825e03e40b880b10b8a170c0c9818f031a02940ec8137108207ac7438ed51ec20aa418d827503f10c6e5e2838d177d09d602d831a83d706340c7812f0012190c0b8805b17da2ef413a80bf03d5210661a8ed516e107660ec8215042e314c76a8c5a83b330b461a8ed51e1504de0528193031a063c097800901f2190c0b880b100b617142e180a70c2a1c0c317864f04ea3a1c76a8651026e04e400580bf03f621045e241378326029432886170dee189c30987010c76063c22881710b8a04dc15481d917c9194630987010c763c945f04275977a30d462980bf1f1d02960c9818d04ea17ac05281f997322fca052c12f16e20294098813302a200243218171015a016c0a9815503f20e3479a8bbf174a2e1c6368655172a301c0fe8037034607d432886f70be6189c00881ef05a60f5419141f982aa029409881330b86171c5078ed3171e0d2c1a181fd040e27f40fc8c0f0086194437b85f296e33d341c68c3e84eb064c0c6818f04ea2dc45c0cf0b1ecd2dc60c9818f031a09d40998151025e002432181710152016c2e285c3014e184c30a86170e021c0c37b863b0c5e193c34c8627174e18b47438b7117e6210c5f7800f09f60d440fc8365011207f404e8b7696e304c40998151031a002432181710b8a054c0aa8b7103de0f54233846f03352dc65c88b710caa2e02316c15117da054c0aa8ba3170a19545ca862d18092e9e004864302e2016c05386130e0218ec5f08bb31e320b0632a8f9e84eb0544097800901f2190c0b880b11daa2fb45de8c3518a6055410a81b5970a19541288c04832704bc00480f90c86) (ReplayFast.packedGroup 6 0xd141c880790ff6016c00485290d1a1bdc30b80a7026a05cc1a0813117c114a61c883110b8a001c23683d508d2016c29482d305b2230c79886050639230e2e285c31dc11fee10b821b182114a61c885c5000e11b41ea846900b60c5c18f8333097e14a23fac8e111ce14b4477468191be238429388e4868f171c78e8a1880e7002400385790ada170c2e382bb00e602e405a8be105522ddc03f834706863cd45f78bed17be01a4787862d05122eb45f9863384de17ee27d89ae868f01cc05c80b516ee01fc5f082a9000e0d0c77181308687019c10f80b282630c442ba856d0b86171c08084d717de2fcc5ef84fb01f104062ba856d0b8617ea039c00702020aa403981310686029404185c50b8600241b1800708d2008431685c3010617141af8e87068204b42e585750ada171c50784d71e6a02141ca800b02d61fec1a387fe868704c4039810105520e441a180830b8a170c1b18021000e18b21a9c333065e318a1a1c0830b8a170c1b182dd06be04b42e585c718d60dd45bc832f17e605ac3fa41318b8a0024003807308d211b41ea80830b860d8c16e82d3020208540bd807900b6029c30b86f70d1a189c1a18131014a17ca098c073010617142e1800906c60b74743800708d20b4c23683d50202085403c817b00b6029c30987010c2e1bdc346834318be00e430a87030bde182c0d2801102623d2a1a1c05b062e0ccc197847718c501ce0bd8009000e016c2e2835308da11a41ea846f00e60d0c6368f0f177e02fc07e86230e0218ec0cd8bee86870024080835300e61714003846908de0aa40bd85c30b8e0e341a1834b13fa18cc34087698ca2188c3808bf30ecf18ec0cd4681844e1a02319c5c30b8e1da43b38007057615e42b6862d189618cc6148f0f04de0a244d746818b860e5429f462d844602ca039c5c5000e11a4237817b00b60e243028bef00e617ae7a3819a86a7040410a817b001201e4003805b0b8a029c30b86f70c4e0d4c31681f918da3c3c2f58bbe8c5b0d4c080821500f205ec02d80a70c2e1bdc31380090ca217f431646518b8a001c23683d500b63bfc319462d8b8a0024003846d07aa040410a807902f6016c05386170dee189c15485f300de18cc111862c8c6731e47878bc480df05ec03c806e8c5b0aec00385790ada171c2658c7900d23c3c0598289178a09bc3a8435382020aa400480070b8a171c1a981f908d218142eb89f68c0b0ccc23b8c7a8bfb089c265435386a6087c2fe84cb18fd17f6080821500f205ec02d80a70c2e1bdc34686150e06193c3178009001e08721a9c3110aea15b42e1835318fe17ee111853f0a8617e62a484d286a7040410a807902f6016c05386170dee1a3430a87030c9e18bc00480070b8a003c10e846d08d2088c1ea831708ee09461998c82843b001c02d85c50b8611b423483d5062e0c7c19984b70a8611dc641410182f6002403c821d0202001c1a08f4d0722094461f41018b8a001c04185c306c60b4c1a0805b1e9a040434686f70c2e029c10881b4843b07ac1a9821d07222dc210ec353043a05ec0048079000e016c2e280a70c2e1bdc3468627186e17e461a8f0f0bd62eca2fcc2d90203001c02d85c508da11a41ea81008be7001c02d85c518363c3c5d885eb9e0211b2192c4b7064914a623b8c1e86a707ac61f42758b8a001c23683d508d2016c61b82d902030c5c1998477187101be05f826f1e7100262e285c303d600240378e8718e60d4c080807118b207ec0ebcc85042e0e4403c800700b6171c05386170dee189c0eb8c23044a0b34133827b1f122f020ebc217072201e402d81a5097e075a038c10100f205ec0384101816a0402038c5c30b8a3a1c13a8c8518e60e4410b805b014e184c38086010c2e1bdc3468071190a31cc1c8805b184612fc5a54353801230ea13ac5c30b8a3a1c639832f1cde3192037c00900de02e45f841ed8972285a0c9cc23190a15d42b685c30b8e31cc26b80f9897e285a037c1eb0012321463e838d00f204b4003805b0b8e03e462c8c3b042e01bc6118225059a099c13d8ba90bf2064a037c1eb0012321461d821700f2001c02d85c704420b345f8826702e601ba07cc1eb001232140fc8c3a801307b40388008814b087c0da4071843e01c2004c00903da07ac13a80a506a602d411080f886a707ac0f6800904ea029404185c50b860d8c16e82d304223eac0be807900b6029c30b86f70d1a08840f5834500b61a3c60a8bcf18a1029604185c50b860d8c16e82d3042215b4743857509ae3eac0be807900b6171c15480a5014e02d479a8b790bb6286c25f8f2c814b171c05285db1115029630b86f70d1a3eac02d8c7918d60294197845b062d09d60f680718b861714041800700e102962e3888a8013170c2e281ed1d0e07ac7d5817d00f2001c2b685c70aee09d41a28009033e30b411282cd014a099c13d8bb307ea2f8405f83db1f0a3ce40998a050a6228221a3c5c30a4e14ac78e813310650d160008c5a801307ac61f8c11043607b404185c50b860d8c16e800884eb0d1410f81eb187e029413a434583da020c0f58fab02fa01e402d85c50b8602941a28067033e3c2c0538e6f18623ba41b140a5816a02921a2c1eb04ea30fa047c033011d09d62ed81eb1f5601e40be82bb0c36016c05386130e02182c2b685c30b8a07b4743857509ae)))) (q (q (ReplayFast.packedGroup 6 0x86460841318102053c00e80b2801705fc0c18bc103a22f62004c009001602d405c800702610026005800901722f92004c21d055200242e385c511010c7660a83450b8a15d42b685c309ae314c25f8af6863702e45f9421d801607be05c8be083b317142ba856d062212fc26b87fb15f5075e2e285c317c502961b2839a80e70aa413789aa8087176c25f8afa8017002400385c50b86002c033821f008601cc42084cb014a0d14059879b0a5e1e5a052c009000e075a039c21f062206d40f58c4a8087002c10f8007008605ec50d40438016087c0338009025a001c2e585c50b86171c02182cd04ce09ec265800100e606d4059807f0f2e05ac27d871317de05545c34073800e2f845d980bf01663e1403f815516f5010e021800b043e019c0048079000e016c26581d9014e185c37b862700e60c6c0eb80a480e70d140da80730165075e2e285c7063902962e28c3f185a176c3cd80b280e317142e382a90bb62842021c00b043e002403c80070b8a171c188804305760b34133827b03d6000405280bf00e2075c23689fb07aa085c79c4071862215b42bb845107ea01c2052c0430016001c10f85c7059a09ec004807900b62ecc0da8217177e029c13a86090c2901c603c85c50b8602fc1ed8ac9159e14c479c40438016087c0048079000e016c2e281eb1702029c30a86170e061bdc34c868d06aa0d4c021807108d202940f7860505b209d410e435380f2016c005821f03d62e0405380670012001c2e285c7063a0d4a1aacc2d068a06d413a8c5486a7186437486c9001230fc2ed845d08e62f82039c07318a90c6e10f80670012001c2e285c7062e11b418d831d85521d8c059431b87aa016c61a83e91dfe2eca18bc5c50b86171c6398c3b190a3a1c154868918f9010e30b86f70d1a185438186990c5e002c0048079000e016c2e2807108da0f54052831703de00340214071801201e46428c3b00e231f413ac2d906a9075e0eb8c3a84d72c045768457159107be30b86f70d1a09d20bec17b02fa3162005c0070af215b42e3800b04420b34167828503de09460f5822100023eac1c681b518963c3c63e41ef8016088400382cf1d9600242e285c303de06d40f580b3183a00043cb84fb182107be00585c70442001c1678ecb0ada15e41668285001217142ba81eb000209440b981ef08da0fa45f684d7016612fc3c94251801607ac0008079000e08842e382cd04ce016c10d80a7000b184c30b87010dee1804324805b000907ee0aa87c2800b01b400281d483df05f40fd413d84263b62005c009000e17142e1800b027a07ac7b0800f04d504f6005800900f2001c02d85c5027a31645f2817303d611b430d800f07aa029c62986171e1e1bdc5da862703dd04f60058009000e17142e181eb068a003c6298e8708be3152039c5c50b862df43cb400f868a30542e285750ada170c2e38311097e135c3c8879315ee282c57d80b30a4e2be4616822d03e224ba005c009000e17142bc856d0b8605ec007807308d207ac237813d00163a1c787828906361da479e826f13aa14bc4e9400b8b8a001c2348009025a172c6258ee31cde11dc0b58c5f001631c419c8802827b17140038469001204b42e383110722312c737847706a61a4c4f740738b8a170c0f58fab190a0e441c68ecf0bf9003e0bd807900b6003c0f5861b014e185c37b868d0c4e01cc29485f3001e05ec03c805b000e07ac30d80a70c2e1bdc346862700e614a430987010c7618042e2846908de11b41ea806f027a3c3c0cd8bac827b2fb40ca860d02a205546028655170901ce2e2800708da0f54234805b0ca211dc1288072801f00242e285c703d6003c6118c290bb61324508400f82f601e402d81eb0c36029c30c86e90d9200242e285c30b8e17641888e87001e04f41548a0d1732284209ecc3b00d205ec0f580090aea15b42ed831d08ba0f542378bfa813b0554412400f82f601e402d80a70c2a1c0c34c864f0c5e00242e285c7187e283c15481a5001e0d3c3b1813d03ea0d94044815103fa02745c745d9801217142ba856d0b8e135c2fe85d9097e282c57d82a90ff7176c61d45d9801217142e38c85187e0aa42ec8a108ecf1a2c304c7030d310d7e041835e8bfb17142e38c7318f2176c50882a91869117e3048c2c863b176c22f407386220c5c18e82d305b2230c7988c7e8013001c0398009017202d45f2813196ee088403f8f0280131fec2e28009000e11a403585c7043e04c416782cd04f611dc094413182621fec10f84cb000e02940398f610bf9188e31187010ecd07be05f81ee8ff71fec2e28009000e11b42bc856d0b8e088416682cf1d6d1fee5a58523026201cc2e285c318a61fec7438f60969701cc0f583448bfb07642fe4a05882e0fc23fdc61b0bfb04c400485c5000e11b41ea807300f2016c6298f0f176a02fc0bc80a7180203f2098c3110b8a0024003846908da01cc03c805b0ada171c2bb8131014a087c2fe8345189627ec10b8a1b014e28143fd8c54943704b42e381731e662f9450cc27b0599281616c821f00ce0f54003805b0c2e1bdc346831f096e27f60f28025068527ee2e2846908da15b42e38577185a1fee23b82cd04f60fc2098c31100e6002403c800700b604041a283910ff614a434686f70c2e029c0b9813117de2f9446fc221036904c603983110202) (q (ReplayFast.packedGroup 6 0x30a45e28c79026209bc64484bd0d2626b2004c007020206340048087822a0b42039c289177e09bc4d6806f855230da021c26f01f20aa45d9400f8b86171c00782a90bf500360028b51055203ea005c01900e900262b6857509ae00142e28b4d16da2d7c73a804316cd001e2ba856d0b86171c00380091e4e05ec0bc817d18aa30546168345176a3c3c27d84d718a60c7425f8135142d00260068bd102fe002c0048baa801b05ec0bc817d176a00267878100800f190c00285c90b8600240f58f2700e60034034800716ae31541a284fb00ea011c024804502da2dbc1078bfd16fe07fc3eb4031800a2d5c18880690b8a170c3478075008e01140b68b6f1045001e2bc856d0512001c2e285c30b8e0aa40188c1d177e31fc02f81a5017e09bc4da89af0bb614b463e81dd08da19341ea86cb0c56040a018c5790ada0a240038031027609bc0fc8bc480630aa42e285c30b8e1d3c3a889ab135e0d2c212812f09f60d3405f8c29190a069423683d500de040c31486270dd21bdc2fb86530c6200440fa81390062021c0fe8151012e2e3a006c07303d63c9c2b680050aea170c2e384d7001a2d5c62a8c1518a60d1403184bf09f60c7450b8133106605b403a400d8ada07ac2ba84d700e63c9c2bc80090512171c154800d183a2efc63f8f3104de26b2006c07303d63c9c004800d0b8a15b42bb80fe81f3170c2e3826f177a2f1409780f8827707e461440fb800a170c2e38b4d168618cc5b6400d801a018c09d407383d63c9c2bc856d00120a2400380050b8a2d446168c3718222ecc61f806304de0e34007831100e611b41ea806f17c202dc77c8b7a80e7171461d819f0bb62752007cc3f0aea15b461a84d706aa175c4f2400d8af215b414480050b8a171c5a68b4316ae39d40394009801207ac793800f1e1e0c4407d80070b8a170c0c98c5517ca1a3c1a284fb1e360034411815516fd064e78783111e4e190c0c981f9183a2fbc0eb805f1f560c4c053800d016e2e1a0c9c2a91e1e0c442e285c717e604dc78d800d0fee053e0aa8b8e801f15b42ba84d701f6172c2e185c7029e315460a8c53068a003c25f84fb142e04cc77d8832829f15b42ba84d700ca171c154814f183a31b463f84bf068e1d94749414f855215b42ba84d700ca17142e185c7027611b41f28131029e13ec50b8c77183612e4613414f8ada15d426b85c7185231e46418c89066212f44f9413b8552170c2e3813b09f628742ed8192827715b42ba84d718f2321421281310b8a171c1548071141630a425e8c888263154c76184f281f700142e285750ada170c2e38b4d16ae2d845b682a909f6283473a8f0f09ae03e45af4009986e07ac61f838d1822017c0028b51179a001c3218be10012029c05b8b7b001b01140328074801330fc1c68c1100be171430b86f70d1a0024787846d186a0f5416c8355063d002630a87030c5e30fc1c68c11185a30ec2128b91027607640068ba2800f001c10a82131829001e10e8c2c800b001407d8009000e04c2002c0fb0012001c2e38225059a09ec79980048013001407d8009000e15e42b685c70442053c16682cf050a07445e4817717b23c3c0808472800b00140a7c0fb000e237a002c005029e001c07d8131844a04c20a7c1eb08e5001607d85790ada00140a781b583a206d47af414f817200245e4400581f6001c2bc856d0b8e001410882cd029e07440dac2cf0509053e0048bcb043607ac5ed400581f60024003805b0af215b42e38221059a0b3c133828503a22f5c5e5807d000a0944053412f88ba2f1207fc46d140a11a207dc0091ee2001c2e285c30b8e07ac07d8bd1068a02040a7802b18ae30b407dc1eb000e03ec10f8131036903ee00480070b8a170c2e3812f01f6020c743836317aa00ac0a740fb825e07ac30d8f71000e016c2e285790ada171c239808103a2053c0988289003a00ac05d80fb08da0f5416981ef09f630746368bbf034a09bc11680fe83df074461b8bb302fe07ba169c05b178a30fc6148c7902fe09bc0d283e9045b18a4374864b064a077207dc5c50b8e0204003814f017607440048f7100b6002c16981ef1e9a075c60e8bbf034a176c13789b501f607c431489070dd208b432589eb0a4a07720f7c5c50b8e0204003814f017607447b8805b00fa0e3427d8c11176609bc07d86290dd218640f780a685a7002400585c50b8e0204003814f0176074402d8c3f190a0fa403d8fab0c521ba430c831b014d04be0f5861b0012001c02d85c50b8604bc23683d506320d04041836300560b4c75c8bdb17963cac1c8831f0d221b2c326800900b63c4c5e643198b8a001c097846d08d20c440f5856d0aee11cc0e88a04825f15b40f585750622135c30d8009000e016c2e285c3001604bc1a0808306c600ac16982dd1d722f4c5ed8bd91e560cbc1c885db06321e9c34686f70c2e029c05a8ee316e904be2b681eb0aea0c4426b861b1ee215e42bb8c4b08e6074414483f506a601ec09784fb1e6231f45df85db08bd04be2e285c70102001c0a780bb03a200240058bc5025e30a4137831b1e7104c62e285c7026111ce0048f26836b00247b8800717b606d47aa445f87b62b7a1a9c56d0aea0c4426b8c3b06aa0d4a1f4c05b178a0fa4614445d89f62eca1f4c26f01f50d5661f84bf18210d4e61f8c111766176c13789e4843b) (ReplayFast.packedGroup 6 0xc7e030831e8207017408140fd80ba03f21a7c07d069d023603b808c89671bf435f44b18dfa1b4a257c6f70d7912b637b866e892b1bdc31044738e02311222fc7010d2d1176343866688731a1c32d44378d0e18e221ac6cd0d8d10ce36686ba87d31b3435943e58d9a1a9a1f1c6cd0c6d0f4e37686e287a31bb436e43cf8dda1a921e6c6ed0d290f2e37686d4868f1c1c1a343638e0e1b7a1b0c6cb0dd50d76374867086ab1ba432040118e0600421a9c7030c890d3637a856086971bcc2b043478dde1582008c5ef002103e605c805b01f104f602f813c865302fc02e869c864f019c7c0409f80fe027a04dc07f01350c962c284ae84c7162413141e380ce078a191c08306b90c7604183608637170c28241e780ce079a0f2c06703c907a603381e88633160c2dd43178b0e0f32189c5c508690c462e1850885a7171421b42c18b8a10e215cc5c508650436032810c813301fc04c409780fe025a159c58509590a262c284b484eb161425842658b0a12ca130c58707a5097e2c383ce84a3161c1e5422d8b0e0f4210ec5c30a0d08462e1850a83f7170c28141f98b1209820fac58904c907be2c4825e83db160c2de41dd8b0616fa0edc5c7057107662e382b2829302040a441478102051a0a6c0810299075e034832680030d0400041b5800a3d020cfc5a11d35064e2c48e7e83230b8c73c417d800a2db20bdc00516cd05b60028b64829f00145b0413b800a2d7a09cc00516b504de0028b54826b00145a84131800a2d32097c005168d045e0028b42822b001459f410f800a2cea080c005168903fe0028b5681f700145b540f99f2601b2053c495005d027628885d280df198c024c6ed0cb1010e28d85d2806301a4194400f8d961a0a004c26d03b5000600385790ada06d47b880070442171c04e82cd031e000405380088003001c04e82cf0442171c166818b001e010c0c785cb0b8a15b42bb804902d2046c1f781eb000204bc01884fb182230ac61c826d07ae272a024c2cf0442171c166818b001e17142e18f1f046214fc000812f09f63044615826d10dd010e00382210b8e0274166818b0086063c0b885c300922f2c5e48bd9179a3c9c5ba82130cfe150c05b806e809302742e5800702d603e402480fb17c103e600382210b8e0b340c780a7884a07ac018409d814e15b42bc8075050a03e404e85cb02d6170c0878b6f106e177c41a81171d5d03e60038ecb1df10276003856d0af201d4142818b1d9608842e5857502d60274787810109ae000479384fb18222f845bd8c3502aa12fc38c80b2813b00242e5800702d6029c110856d0af201d414285c501f2027407f8bf0813b172c0b585c5013a03fe2128713021e2dba04ec5c3187600c404e8b8a81f3001c2b6857900ea0a140c58ecb01f103ee2e281fb16f503e611080b2814f003c7b8409d8a7e055411887110e1d01d61678006809313ec0f585f4801f00140074031809230ea003c007006201d47384087818600ba03ac0470102172c2e285c71efd01c64e085df1385010e02e805f176100c67b8800516c2003e0f58b6d09f62d42003c0070011002e0d381ca800f001c03380050aea15b410f800f03d600c40058b56806307ac0078007043e019c00285750ada00c40058b60806307ac0078007043e019c2ba856d0062002e02180710aa6133400581e480e3087c2e4823305a201c4043820e8087172c2e48075002a006c022804b01660c8c1c38465073100c60028b6d03f22d42007c0070c86019c00285c50b8605f40078b5718aa30b45f28c59071610940f58345170213ec3ca803118a609d434c87030c2a029c05b8ef916fd003e0078c7d03d631fc2ed8007186e2fbc0028b610b961724168808700e22e1c0b5820f180e05540ff87da801f001c0f5800f043e019c2e585750ada17241688071010e05ac107804304660c442a984cd053207a2043c0671df101c603382991ee501be25b8c12809313ec642400d882e11ea003c007001307ac7934007801a30b400681eb1ec20d1430d8007182a0f8c62a800516ae00240b880ad09f601bc0c888431df2017c0028b5700f22dfc05b80a70c2a1c0c327807503ee01240ff8bfc80df0634018400d8af215b40f5800d183a01bc1448bbf04de30dc63f85750ada170c2e382a9136a26bc293852d13622fd44d6406f801a00140438b60801b001c2bc856d00de0a240f580ad001a3be4038407380be3e62038c5790ada0a2400685cb0b86171c0b58071055201cc27d87f91ef62dba039c5c718522fcc5c78bc504de05543f44071987e30445bd8bb317c209bc0aa85d70fe501be0f580090622001c0c6800f1e3601bc022804280df02b403a40438b8a171c02182a900de0c5c03887f7029e2fca037c5c30b8e109409b8bf1171613ec0aa87f8808730fc5bd8be1013a30ea007c00516da39d45b3807116a100260038101001231541a28b7d001e2ed42bc856d05123054080834518a612fc0028b570aea135c2e585c30b8e0c7450b89e3026609b44198c41023205a2007c101068a03dc623842516fa0c72004c56d000e04042ba84d70af2171c0048c1d18fe3cc4039810118fe063463e85db00de0b02004c007020215b4056857900120a2407c856d0aea135c2e185c7001a003c09880431836304461382a909f607b207cc56d0aea135c00285c716da))) (q (q (ReplayFast.packedGroup 6 0x127a4d6c5d1135705ac0b4804d013524be26f847f093e237e1b488a387ca1b5a365c3250566015c36548438b560faa411c36309f91f5e028809e8bfb020c2fe47b599a2382c1978e0c8f5b120425086c98d921b623d0c41d03b91e5e2d081ec8ed7151c1ce475d882a1fe23acc41f03b909ce13980ab01521f5a3a5c2f90e930d2c3a3c3e907711cee1f4834a8e6714542e9472f9af235b40aa8d1284e70a943a182730e5e177c3a4472f8bca08c43da472989421c961e586628e3708dc12a4273854a1d0c139876a8e1b110c207869484e70a943a1807f01021ccc139871b0e1a208c421876108921cbc3948133011234b2391c5df0e8d1c6e13985d101ee0a943a18733015600940f181fd010601fc00a81f1059e08cc38d8495043a072c30985350e460aa4392873709ba1cea392cd5703fe37e2391c1fd004a00540e580ab03c601fc04087230e4a07fc3ae8dda8e4b347c695826f1a611c6e3ac871b0f2e1c9442184430f411c9603f80810e4a1d2a3cbc79708761e823abc481094109ce15287430e6622c413988a311be1d5c41181f10f59237e45882a50e861ccc13981fd0156143411947ad815602a416687ad0e95208e41188df02aa055c6bb48df904601fc68881531a7109ce04180810ba615a413982c10e1a1cbc03f808102662dcc5c98159178d22c605580a901060b3400348a383fa172413988818156181411947978f2e1c6a437c57d04c51cce40187328ec3020c040843d0ec1210e011801510830a7c07a44ff890207c41a484fe90670eec412c2550fef117435a476187520b023aecdd904de36e2392c75d04de358c6db81591a3d03de05580a901ee1d8439282cd004602a408687f70f861d0a3fbc2a50e3a04443a5475d80fe02046e78d6902b234aa392c7610e4a008c054810d0fee10643ae47f78e4a02a4011810d0ec21fda325c64b041d1fde3fb875d8eba0af43dc47f7854a1fe23b0c7250fee1d8415e8746904701fc0408d2d1ba205646b547b58bbe1ed23d6c759057a1eb23fbc0f70eae02a405582cd0fed1fee05582328f2f04cc3cb47f79ef21d2a3f4c29f05a11e862f387a08faf0b34168474b80fe1d2c3eb8d7b02ae34f23a5c07f01021d2a3abc5df0e3d1d2e3f48dd48e67179c39945078b12174a139c023002a16242c380f481ef1fec16887f70e4a03dc03f80810576200c0b380d301ca09cc2f3875684e709cc2f3874a84e7164c11d828d04aa141c139480380fe0204223816a8ec3177c3b047fb80fe020408881668fef008c05487f7021a01fc040816702221d0c3fcc5a303b91fde03f80810226059a3b5c5df0ed51fa66b781591a611f5e0a981551a291f0e2d1841903b91e5610f87948f4f014404d479b9162228c17a888e8f2b069c0f2438d871a0b6425f831e8f270c8c770843f0dd50e2e03e838b08e51e462a9839a8ef717942ef8a608ed301943b44689875e1a223bac48109451db63ba876d05ee1dea3bac2f905e61dd23b4c06907d91d9602b802e8ec712443a8c5a90b011d3e132851b0a3a027a38cc18501920432389c21f04650a5e2d2829703b918d6044836f0c6a0572388c2c5048a0762387c44d012a05ba369c4430da51c1e23f84a08e070e841fc83ba8e0311fc79446fd883e1bde223847a8deb03940fc46f381da0a7c0fc46ef88860942376c5a509e207b2375c3af06251ba606181468dc70ea412846df8a1a174a36ec2a503b91b561718e7a8da711ec187c5f705a10c16182801b061d1b3602883770d970b7418346c988ba094a363c57d04c91afe230847a8d7b0f3c1b546bb879e0db2359c43d07520c5a353c23f056d1a9635686d1093e156c1dc469d853e07d234cc1090b560fd234bc5ab05050b7e2bd83250566015c16f83068d2b0e9c18b469385fe0992348c5ab02120a0a347c48903f51a36220868982860c4a343c48d005d1a0e246848b005d19fe07383168ce30f8c337c0d502b9199e1e786c48cb708e41574659859e07b2329c3a3085518d61e786348ca3005c0e3464f887e0b02326c2db1cf1097602880988207097402981cc80bb01741ed84c91d06040a325c5890b0a073215fc48f03f5003e00782be8c93111c0b7453d8446152c29e46458a3e0e1a2fdc2210bf608ca320c17f04de3b7a31cc1c9039609040fc44958a1e1252053c497014d18de22585d28c67113404d42e585ce0b942c0463185c20c1a317c6c3084d18a61d184268c4f08f40f7462180ca062c059461b8702174a30cc5110621185e2f68ef68c2b122415946138446152411946058aa2174a2fbc2210bed17f624783108bf7145c2e945f7831e02ca2fac0c1021917ce02b83068bdf06540468f2f0c79176e170830a865309b4194449589120c42147c4950c1d04f6147813c81f300cc0aa817301f1176611c82aa8baf00cc02d45bf8a9a174a2dec5830ba516ee74481c68ac308a42a045318892174a297c3470cb90a3e325835d051d0a1e13682868a5312ac185443388660d2a285c5050c1d14261bf809a85c30b8416f8580841b08342e945078cd21972282cf4500b5140e2dc84f6850f04f43258e81065109fe13f8573050d132e05b8f20837703a40dd44c987163c4225ac0690165023e03b808e83ab001473a406d80a63d4a02dc05b00d9017e02f81d483ef01ec0fb408b80ee022a1a8c07d06a1) (ReplayFast.packedGroup 6 0x40c02184510ed20e641bd84490ebe283415285ea941b01a40318cad1b460cbc6cc475f82062d841cc45eb8ebe2dbc3be44a780d2018c09d85d2866f0cc419b8cf088eb019403181288207040c02143c98792391419e8e4887930ce419d8e5682071144034810316da2de423d839d0aa60f04637833918b90f0619783350666393a081c77f08a2174c23d875480870f042538043141a040c1978333079217ac19a800516fe17ac0578e4f0aa62dd41cd43c9879211d4726479f8e4a12922f5cb6d18c1040e1e084a7008628343cf800500d211d45b88c6f0206395c19d8b7f1c89040e506804300d22dc46f980b9168a040c722803900b601940348dc91be605d405c85ea8207010c032806916e237241e08a0d1be605d405c8e31168a007c0818e010bd618325b8ca0d067a0ce425383c100861e7c23a800500d22dc47248c7516ff174c56fc37d15be0e6a5b8ca0d0672129c1e080430f3e11d45b8800500d22dfc62e85be96ff00145b685be96e3283419c84a70782010c3cf8475168a01a45b88def00d201946e18175017231741cd80050336174c31f83831e8a175c6ac4b718736129c1e08043141a1e7c23a800516da0df42e94b6f88060fec3c0479f80d2395419c879f1c8d0f26010801307922d8e2228306941b129c1e08043141a01a40318b7107362d8c5bf8331066e33c456f8b6f00c601a45ae8e7696ff2d8c1cd8b7f16de2db41cd8adf1ced2dfe23a8b6f16f216fc034806316fb340c1958cf896c70e6c5b7847500c62d8c0348cff0b7e174c6858adf065a33d25bdc01301362dde28c85d296e3129c1e08043141a2dc45bb8b7980d2018c5b18b5d06562d625bbc39508ea2dbc0578b758ba62dce28f823296e30f042538043141a0df45b68e7716df02b403480650aee15b42e283f108d92db601080130b0e16141854a0d80d2018c6848d01065633dc3cfc47b0f3b0084009837b07920c1a021c4a70782018c0218477023a33a23bfc06700c6008446187798002053a3b6c76d0ef20bd43bf4043894e0f04021832f00d211dc3ce4043894e0f0423b80428f3b0474719404388f2106c0214767859e3902021c043023a38aa35cc39b0a3613e2021c0050042004c18583070b0a010a34dcceb065a338a1e0c06300d20f046d280650996129e5a2873087832d1403384a7065e0cd419983c11b6236746c58db308ee0e741cc836506e236b43b3879f097e14a62a58db48783129c19783c11696018c08a83608783129c19783330d722d2c03181151b5e366c23c8d7f017228341b2837d06e21e746d58d7307120b6450d842305720d3c1e0869b0a523d143068d84941b0084009841b060d1e7605c836506fe34640aa850a8d73018c03284cb88ee048a253c063194632bc50684cb067e168c20a8cad06320cac5b684a7194d132e506806300ce32845a284cb0f462dbc65884bd09ce0e743cf86b90f392dbe5068b6b0997019403184170245129e0318b3d022a0164010801308c21c347378529094e0c1c64e8cab193e0d941bf8a1b00fa0e2464584cb19352db60318067194208641678ca4941b018c6578065024611dc0318a0d195d2dae2a9839c968b11bc5a24b679a1e0cb467d4b65890e0c92265c03d09952d8600e8013089211344204b5f89f213dc243826496b702bc2a784f90a3a08ca03cc0790995040e255810296af178c3db4b558cbe09623b3c2d9071202b425b846b08d20f542118767063d13560348da700ce362429184bb0e72134626a856f09a12d461ba8d169697008400985870b0a0c2c5cf436187320e743b58b4b06c12d361b989ca86c3019c6c38d9f097e086c1c883650a8a2d346cb82d906c213ec6c64b4d86e616fa5a5c37b0b7d2d1e5a3833b065e38d25a3ce27066a38b2294c021002614a25a2c33f1687179c3a0450b8066142c046428f82b20a3a59fcb3f1bae055c69f4b3f82b2054c6994b3b887e286a35cc4eb0b4e1ae256fc0210026145c28a83088ecf1d9c1a74a1b815a0074734814894330e8c1dc86ab1d3a3d0c2144a17942e32440ab8cc0942f05640a98c8e942306cc252428f811a0a3c06b4a0f8a2a0aca506c0ad08d51e9621f8506894f008400984a706151e262d28773853607b23b8c51d0ba51d7e3af83f9080a1dc23afc77307f61e22390c52f04a50fb63648706867f0a9419f81dd067e1d7c032806907da16842d2872d0e4e1c8439c8315141d1d7e05687f908d51bc62e283990de21d561ce851707310cfe20c87550ebe0e7427884b709b20fdc20e833e8ebf1d541ce84ef0e711d561528a0d0f4a1d542f1875e8f4b02b420c846b141e07b42d0878d14220c543d2478d8f1a178c3c447a58f4a178c3cf4a118eee178c3b94a0f80d2019c0328e331b9609b47094a0d8b4a07b2505c4410ba528163fb8f6c8e5708c40e346c78a3a070436381ee8d7301a403383cd890e134a19fc7270e720cfc18a872c867f1cb4395873507420bdc759833f079a1ae2219c59b08663aca4fec44102dd27ee1128a188d3f0b741ad443188623a9a299c1ad03c50d861a8853306c21a7a4f9c0971cd2026a4f7c30300a60992362c3d30d89126e32e845d068e1bfc24d85b493cb0194031812293c7019c4fe49d38902121454049cb8b8e174a4dac2f71067120424f45578aae156441949b1852a3ac24d7c2f509ce)) (q (ReplayFast.packedGroup 6 0xdfc1cc83610ba5010623c85d280770dec2e9401f80ca049a00ec18107b603f2008c33b18b9003e01d804300d201046f5800f0022082c00e8013013201a45f580630276174c2238398803b0044105806917d6018c09d861a802301a45f58063027602bc0098097013611341b38df50ba6153c119400f80d201946df80bd00ce379c01a80590042004c69f8077016a003c00e860f011602340fe8365003e379430681a10c06004430f82f101ae37bc1db8306803f004c00f8f4e803b01a40328dbf017a019c6f38ec10c820b3c6f6400f80d201946df80bd00ce379c056801d02a22cfc0a382a7059e37b40bf821904de1904007862a86cf0cec1bf8dee8437010c069875e808301040ba806500d205dc6e581731b7600ec021806301a6132c0328069177602e401a806302760e643aa839d06ca086c6e6833b1b86016c1bf86031a4e3cbc16b421b967616fa020c03b008602e401a80ad00d2007402083990eaa0d941b3838d094e113421f814904350e36069806900ca16142e78b6d177631745c1816f017a056414782f70e290d9e1ce8755073201a41bf8381094e317419d855318e9086e59f870a80f7086c1098e20808300ec02180b9006a01ec020407d88f21a2a03dc5050c7d0106237803b0172066a01dc06900c604ec021806516ba32ec05e807d06ce33fc667817501fa3b0431f803b08f201ec05b804080f711e4237806300d2019465d817516ba04ec0ca815900831a2c64b403b80c601a40328cbb008601f46678175017a03f4312806300d2333c1cc807b0076010464b837f19e101ee1b28f2f00c601a40328cbb017a019c669805905ae325c1bf8cf106ea01ec67e42d782b20e3203dc2d719be01ec0d28010871b02dc046436780c601941fb8eb486c30084009844316c50b560ac85ee80fb01f4237806300d2019465d8b5d0276010c06980210026333c0ba82d513ca11e420d841f06c20e541838b7b19e2325c02086b90eda056405b82b3032a122431e83231e5e33f41b3808c86c301a40318d030e8213a439e42d58086018c03280d305aa048c031806919ca17ac14c806300d216e40328cbb00ce334c3ad826f059e33ba16ac04300c601a403e8b5d0276034c4f284790b7d01f6031806900ca32ec672807d19fe1cc416a85b916850c7e159857b04590b56031806900ca32ec03e8cff0e620e643aa8d0305aa0f54210874109ce138439a873905fe0e3216ac33f0207115c3a2407d87ae0ffc201833f0f45010e0348063020601f41b0804305aa1cb403183c516d6018c19684d485ab010c1ce836100fa01a40318ce50aa61a6a021c3610206010c16a8063023a327216ac04306c2018c666404387260d8403e8103008601a40318177099204dc5a98ce519c60e3c34d82d508f20c7c294868b192914a6031805900ee02dc30e821319b50c7e031806919ca019465b83db071e02bc342831f096e12fc2948cec89930d84081806900c61324396c11d19511a2e2e9838316f60e6a264c10300fa0d8423c868b00c61e74653832d1962107c26446b9873614543b6468b80861ae408183610d16174a35cc451015a01a40328063004200742bb856d0b8a045c4618eb907ea0f6c0ea87868d17018c08e8b3c8a53151c2a0438b80ca018c08b8b4119720cb465f84790b720e2a26ac11d19610f1608e8ca687270d84081806700c6334408e8ca0871713242e9436186c20014081806909aa0e2c23c83931886174a1c9c479000a01a408e8ba10ba50e2e1b0810307160e4c034811d1af90e4e1b080691bd50e2e1ce83c500720cec1b0807d0206010c034838b0aa62d1a1c5c17701720e640348059023a369c420876b1b520e4c02d8601071611cc6d0807716a113561e2833b06c2040c26a879d00d2369c2dc84c889ab01f40578069168e15345b9839a8993153435c43c586c201f408180691c4e04746ca438d890e0aca1b0c3c5065e010c03e810300d213241b08b4716d60f6c3be43618086040c03e832f066a132408e838d000a2d2c1b08d9c899301946e0811d1ac90f163c88335065e01f40818069168e04746ce407d82060084009807d022b0c1c20d839880fb0f14081811d022a01f21c6c3db082e1cb208ac44500c604543c5407d80c6045426a8b6d05de010c032807d07b6326419a83611acd01f60318115008613545b682ef09920cd41b084c9071e019c0328d8b1ace0dc41bf839d030236b468d807d071a14a203ec0b500fa019c6c580591e2a3c5c1098d8e8993018c1b2838f015a019c0328059003a3264650837b06e20dfc65582d916d632c425e84c90d1618241a78423084a326c0b78148941b068402f484180ce01a46c48219059e364a3cec11d0205135608184d508f201a4031813b0f172db45bf44d582060f1408e8069073a154c2a584d51b510f1656f83c500c604dc5b685d28efb0e5420b841f0ed317ac3c5475f80ca018c09045eb8bbe17943d943c58206008400983c506f60c1a081c0210026040c2f5875f0ed20dec183844307311da603480630ed2339419c8e268ed30ccc1958ce28ebf17ac081806900c636446738e310f3a0cbc71445eb8206010c22887690042007400985eb088a111c22183070ebe2104506475f803a004c3af80f505462dbc3be84090f151d7e03480630ebe32a419c8d948ebf0ccc1958ca68bd7) (ReplayFast.packedGroup 6 0x27944f349fb88ba095a48bc9f30bc626f44f2891693e724744e189e58366265611b825692f729f42f18a94925f2cac2f18b0e91af29dc2f18a86916324042f188f8911b25cc2f1896a9083267c2f1898e9077091416281da905b06cc151482b887616f21c4c389064600b4057c2eb05ba02ba3e1c30704c91eee39282568f6f1b5c36c845d07d2095c2af83bc8f670fa41df47af85461e8e451836c899313242f185e715891e863ce8b370bc62c623cec5e70f23177c46a478b8dca0f941b445b1893e16c41df4787907a178c415477d9352178c4cb476d9aea36040aa8d1c8ed70b741914769890e13ac19243b58876272a0a2c3b5028a0c4a3b3c5a709991d7e17183228ad3050c2b4475b88920dc412883ab07523b823aac4e111ad021e0418251062e0b74043474585ba1d0620e8250855f3a84157473d8e7a17842ef8ac08e7b2b0c2f28ac48e731ce42f085e315611ce656185e915691cd617b8a628e2b1c54396c7170bc2177c58e47178e2a2c7c2f28b208e2b178c2f485e716711c2e1b985bc8a9b1534381c5e30bd22cd235cc6b90de326542f089988d73178c2f489a68d370ec4017468f882a1a2e2d183ea8a0312142ca85008d130fa436b4685882e0faa325c57b0ade0faa064c18501920522320c6fb0cbe1ab412a855f077518ae72f8e9f0e05189674f83bc88ab149c2968a528817115422b8a96880310042058a2a8c470e8c3298e9f07710b5616a81288a0317d4280461f92fe17844bd461d862a1302280c4850a5a140230dc59b1dc9185e06a87028c230bdc747421b843629622b4c3130ad217142e9460f851a1c6a306c45d0e35182e18081c304c9180e30185e10bbe2cca301cf65166d02b605687b30bbe1eba2fac4b30dc117be2ef85e5134d13a627485e10bca26a22f5cb110bbe2c3a2dccb110bc22c322a6cb1b0bc22c5a294c4e51369142e4bf85df12f914162ef883a89d3269c2ef89a489ab101420383f91471132e40d85df1031132655985df156913162ef882c8973177c4cc44a78b8e27ca1e4c5cd0c95060617a892e80bb060402e43c187820f22169c44105a505fe21e817e88f30a943d04477831627ea22fc4410d11023e05a808e886317142e3814d0056170c0a58ee1030e001a1edc23f03b10f5e287868e81a306240684035898a00d21e2c0e513610e4e15287c2871f171c458438d8a32143428b835f06460d9c00d809e85a7050c169438b81360e2600d832286cf17441b0c14306ab0c4c1a7c57f056d05fe0a1817e83d3087c0f441e7834e079a178c26d14190b66244850f06490b5e2bf828485ab17d409542cd831e11a2153ce391c7e13ec70d42a385f21dd2147c443062d09be10d8a570a4a297210dc52b0a4e294210cc5a9090e1332106c89709d2236a0cac2f905ee2232068c0d10861017e0d0821900bd05fe1d4831282ef062437441158b020b8406bc493005d02e615b82cc814b02e402d407d854607b203bc7bb0f8e06cc3de4065888e2dda01ac56f0ace15d42bd81ad0027087c0f2400f80ee00d4009821b001e01f4197833502fe0e64052806500c6045c3aa85d2814b01941bd80d71b8d01f601a83990026019403180350436003c3aa807d06f632e419680d7197d01f603180651682045c2e94043889a05ba01ac013001e010c08a832f066a05fc01a847908ee11bc0328063022e174c03e8adf1b7a37146e38d25017205dc2a680a505a905fe0328b6d176d045603280630026045c10d800f1682010456f838a80771124116401d87460ee2009c07704360074009803a815b17942f087b6807702b401d4013803a01dc1b88012815f071c13240ad815e02b47a8800680cf10fc0a4401d803a01dc10d800f00861dfc034806700c6035c0ca81150aa2152c2688b6702fe11e43788399143611341c08a170e2e12e425f8cd882ff018c06b8195022a15443bf8063032a174a08ac39b073a05fc23c851f022906565b4832d16b105fe0578232822b1dfc2e940d78efe16e42a98b5b073a13e405ec4790b0a174a00ec01d001e0cd4197800500ee086c05e8be71be216e42a98b5b00820e7205ec00500772db456f803b00270084009811480b31d042ef8744803b003c19a832f008601dc00e847907320e741b2837b070205fa00ec00f066a0cbc021800500ee086c06b801d0eaa0e7405e80590aa6319c2e940bd87320d941ce8335065e02f40bfc0b90aa6357c0ac850a817b2db43aa80050ba500760ba80b9006a02f4010801308de11dc20d819502fe0c1c1b282d5041a007432082cf1aa9083605c862282ff05d405e817e832b11bc0ba80b9000a01640bfc623003a19043b3405996da016206bc1750172003c19a832f008600d40028077017a019c06b84770836105c20f817f032a007461080591c1d065623780b9000a019c0098ec10c7e06540a88099012e0e541c1837f1c22305c1068b5e82ff01dc23b846f02ea010c05e800f00ce05fc6a38e0f02b2185c00e417f80ee11dc23781750086003c033802100260c1c1b2839505aa352c1ed876881af05d405c803507ee02f4033839906ca035c0bf837104de353470a82d7051e0e2416c860f0c161844760845f06aa007450c834e84df2db41ce80050b7d05fe1ce80670aa6384206bc39d07320014033837f1c22305c2df40778086034c4f2405995be))))) (q (q (q (ReplayFast.packedGroup 6 0x6042ef876f0a32212a0c0c09f0a32213203bc5170ebe145428c834106c20d8c0c087d500ee1f6a0c0c2f90a320d0406a81810bbe10e446f82f90902146424f84d904aa1b84420884684ab198435783bf077a0fdc2af85c10516095221cc78b0cb1060628c89470a320d040c0891486c7145c28c891b123a210437084b10872242a1b0c5170a2a146448c89430fa624fc06a88410dc21abc2ef8941121a0bcc74783bf077a249c1fb839f0d150c3604f83670f7a0d0404f838d0a2a145c3af836706c21a1c37287e10fc60be4240826701120db435186a109620d8c24f84fd09b2148c26888650baa357416e830d109f006419347e386821b9428b89730bbe1dbc4b847e1933e177c4ce876f89de23ca372c5150a321b943b787e10fce1f8c03bc8410dc212c403b47e185f202241b686a106c62194420885e8edf1b9428b897312de210437084b108722572372c5170a2a25b44cf899b0fc2210404486e507ca1dba343c711109d0d8604f85190a2e14541a088fb11ea240417c83610d0e177c47f88f38b4222c615281ec86c3146428a88fb09020d8447e84fd0dc212c424f84df11e520ae4b985df12e11dbe1b682f312c51a1e27785df11fd167611b859d068d1876242852d0c390c06144832506021a1a1b5c00f0edd027e1b5809f087e0e542e385bd09911fce11b82528f0f1c9412c47738bea210239ac57d056d0dae04f843f06d616144e544198832168c18c4569853a1bb21b5c09f087e0dac2b483950ce316c425dc4c50f0d0dae04f843f06d612ec2d88b370bc60e5458c44bb8bbe179c1ca8b1a86d708c404f84bb087e0dac33887110ee606cc1ca843f0b62035439a85e313ba08dc12b866307961dd417b8a468e6b27b411b82570cc60f2c39a87748fa316c433747738b620e5433746e785ee2922338c43f0b620e54497460f8b8e16f4595436b8bbe179c338871101aa183c33183cb06d60e54524460f8c1e21ea338c395162119a627781ec897710fc25d85c70be316f41ca877c8977177c2f38395133110e626f89b4885f13bc3b9436b89ce26d21b0c5f1120109c61b688a30945074e17c8089086d0516370866104ad027e1b085c7028a027c40d85df1431027e0a2809f157e171c2ef85e3157a16f421d8aae813f08c41c481450ebe08c42e3834103a609c425d85e30e2219a4240867103661f44044809f0b7a10ec21789c5056e08dc2b984390d460daa21cc6610962094c250828b09b207b204fc5c70ce2178c3e8808906c2132421d85d3087213f42ea8b891812013c04f44398dce10e410247d194ce20ac5324671924620ac48f4669956e20ac55544bb828a0d04118875f03a609c41b08a69124a2ae404481b3157229a4191802d00360b7404f81cf1a8a0ed617a8a3284e325fc4be85e30b060ed44ba41d38b8e16b426485df0e2210ec4bf8925157227242e98481036608dc2c9828d0ad6158c2b3825303b2198c32e82bb07960f4c3348271094213f40e984bb0a46135c55d414586c2051433888370bbe20d42c185e3076a20a2338c231071208c41b081450ce2171c1a087f30fa222c448b8827105620ba48bc1b305f2237c15148b1901e20ac40947d18b8e1f643ed85e310561f423f9c3610bbe1c443ed881510621fcc0d98237051a1f7e36482a28d77177c3f246718fce171c2ef87df0fc90d862208360828b08c41c48231028a22c406a85c70682245c338894501121aec2f1871113c206cc17c843706da10ec35189d90cc226524f0cb2310562c2a35dc0d50d7525162e3894b1292178c41589368ce328343388a8c922f03542ef8a8f0d772c9438882f90d7522c64d185df0bc626844c986718b060ed20a2c23107120512337c9510bc624ea32cc951108225121aac1b10ed1051632c80d504620d0433781450bc60d5421d842f056e091445880890ce2232a458c5e311ae245c0d9866307961dd43d7c2f714450d561188659028a19bc1a0835501aa171c3d780890ce210dc17985bd14991ebe3af85c706821ebc24081b30e22272c2de85630ace270411b82570cc60f2c1e984a1108213f426c8a5115111ebe2e385bd1509051633783410462196406a8145085e0adc12287af011219c446e46bd8d7a198a3d7ca8713e606cc33183cb0d521dd20a2c66f068208c432c80d502a205143d780890ce210dc1798a4e8f5f2a1c0d98323005a006c16e80f5039e360c354c2f7145119be118866f087621342f188448cdf08c432c834106aa171c2de884a8b63160c4e5443781aa0db435186a90d5e10dc1de866f073e04b418943558bce177c2d888ab011219c4588843b06a919c60d982f90f5d0d5606a871113c20d54307812d0ce219922d8c5df01aa250c48e871109020be4483860f0cc619941e583e90b61196611883890cb102be016801b015d2106242852d09f9196611883411456294c21d842f056a0adc2b9877d1082223424082f9116202241b686a30962127c26c865894a728ac2e385bd10c512e62f384b894a3148c2664a2b84620d0450d84810bbe24044b9808905f20db435184b1135e259a50dc5df133d286640c85e30b7a10ec40b491f924a178c48f4a178bbe2afa03bc0770545203e40a85e3101d209e41885e3104d1f7e2de843b0bc61f7a262c5e709891aee4a589e501121aec3314a0d94f2178c54749e59296) (q (ReplayFast.packedGroup 6 0x1a2e14f86f48cc303bc0e282628beb178449245bb8e6a145427886610b760c920a2c1450e2a11042e386ae880b034c0b443558a2a1da2125c5150511051612a860d0e8e05142f3849f04960e8c2f185e70f42298c20282f30d161d141dc424b8bce25ea0a2c7470c1a1c44347835513ba13545788b19046e29f41a48a4705e62c842cc85e1163a14543708401028a073c3b484eb0b4e015c16f824b038d051658985f502891b8628a83490772188c358812d07a605140e787690b77015c2dd43558bbe2bcc1d185df0f42277c52486e10e2e08dc2c9828d0812007428a86ab0d6a0d1c22e848504a60d5458a47478d1e13221b4c3a30692101417983b906d21d161e786b08e830b141684733803200b4183470b8b0a121c3a846e194fe0bcc524436b86d61d4c14687808d930a3443544d595e20e8c559402188d60082200c6e109aa100436446e18e661c2c370473395322acc2018a2c8e170ff42048a348dcf39e426846e581020ada370ca4707f62b62364ca9d07fe28c235ecee1070d17d624285f48d7716442c989cc8d5f161439946a385fe1daa125c5850b8e092c24685808d43107415285c08d1f16142e3844b0ba6145430683968d172a54343c34906d119c6073816e8cc31cd415946599cf2134a307c18f056918362c2851b06d90bae17582b2822b171c017824b0229157e16e831c892716342c989e682ff156436440778abe008603b843d02fe0ea41898395004105fe03b843d0b8e05fc24985bd0a2a10741c4417f82fe1e822f8c519139505fe0bf80770be20d7c2248ee105d21d122f8c077075210f40bf85f10e8a0c8a2f8c07702fe0dc421e83a90e8117560d9884482ff05fc2afc49306bd127e57885e3160d124e0cf8076812f16a42498580809b013404b41d3851a21ca0cfc5870a2e11244e5417f833e218c03b817f093e12ec2c3843d1396145428b81d2893f067c03b849f0b0e10f44e585190a2e14541c4841b0cdd127e03b819f087a161c4e585190a2a145c24f855f036612042c3843d1396145c28a83410712175404482710bc60bd420d8a468bab106c4bd455f887a161c4e585170a2a0e2420d892e893f0d044a88a95165606cc044848104e20bd4531419f80ee05fc0cf849f0a47177c3f3449f833e01dc21e8587139614541a08a1b0bbe120428b851912e62404044896705ea1e8c4d7419f80ee067c21e85871396145c28a817f03a613120cfc077087a161c4e585170a2a177c0cf81d388360e220cfc43d0b0e272c28b85150a320d040e987110bce29fc49e89df011206cc0cf4389887a0ea412886b305ba0154184430d8a2a0e220e7c515090e13ac15940878f0e1dd2010c323005a008400d841b010d05165908841162502be28a80ae80ef0c3428b80770b8e1c2a03bc1cf00ee05142644471886e20ca21cc2f7136a10de3a386d6839f073c03b851706bd0e36772877483a72cac2f38b10839f01dc0a281cf0b06074c186836d06e619c21b6c5c71cd1073e03b81cf04620e320e7c1d300ee08c40a281ce86c31aec3f341cf8b8e12ec12a835f089a174c7378ee1005a006c0e783610cde24bc0d98bff05ee298c1b3c5e3148d0d862ef85e71622292449e81b305ee2ffa12ac4b90ef9074e03b8231071a08c40e980770e2209542f18145119d09561a08b01164a268c1d180d513ca19743328e9d07d2109c1dd83bd08e20be458d8395151d074e186836d061a08c41ca825503a6171c1b385e306e616f43e88a4706c224ba1b3c30d04620e5412a81d306e60d9c3e8438d815e3b8212ac1d300ee08c41af839504aa0db62c28b4c84ab179c2ef8b11127a06cc373825486cf171c1b985bd0c1e298c1b0c1b305ee09520e9c5c703a60c341b985f0861b01dc1af41d380ee177c2f38999028b0e541af409f8ac6159c266407780ee027c0a28abf0bbe178c55e8361155d051604f836700ee051440d85df0bc620641b08816828b051404f80770682074c186848106da06cc1c6808904e20bd45188a330bc60d84516438d8a2e29a453385e306c229921b6c519123e0d84491430d8a2a2ae455b85e306c22aaa0e9c14500ee027c28b85150a320d042ef8a691572249404481b30e2227240cfc237051a1af41294145813e146428b836700ee14541c6834111ee25a44bc87dd12fe25dc0448481060a257c17a836d1aba1a842ea882280ef027c1a0836700ee051441b85df106a178c1b08828828b145c2e88145033e0c340e98a8f141a177c1b08a8c861b145c28a85d11506022421b82f31495067e28c894b0bbe178c4a48361126d05164d185df0bc626841b0899280ef0d041868077028a245c04f83670a2a067c41888270bbe0d844174363904a0efa1b0c5d1083e11ea0cfc145061a01dc04f85d10682022421b82f30a2a225a0a2c077061a027c28b83670ebe14540a28811102a12040d985df101e204c38888010fda0bdc11b85990eea1b3c1a3839f07421a3c4064145861a01dc04f85170a2a0d0406a8361033e06cc12a82f7028a1dbc2ef8a26828b145c38889b7144a08dc0a28840833f03543af834111ae177c5428711137e08dc2cc8363087213bc0cf85a107ee07b41dd828b0c1a1ad221cc9d30ee62a021b1c39f07421a3c53543618a2e145454381b30d52095606a87b70ee906063d986d680ef027c1b3830d00ee) (ReplayFast.packedGroup 6 0x14842c185a30b7e0c62056c34b00420e4c05683950c0502b605686e1004210141ca84c1074617d417b8439086e195e4a681b31349101601083950e7902b62c480770042111c2e385070dca02b41c1816b0282101405945f594c6178452f44c18bd62c1a21bc7f30039101616381d887730e8c21c434d8bea24821a5c34d086e1304370834b15c22a3459b8aff07420be422d83b90d563a743d184288697008422384810c5e1a2c1a5862305f224c4566840513150d2e5398a6d12e2051422d859706961c444e0462f960e188c54a44c1869a10dc54e8abd14ce120415b812d02862a9c0a28e630d861c444e387db0d1625f221bc021056e05040a184c0880b0e840d98436869b00841a683950809183e0a0860e880b180c2d7862f028a10142f08ae4880b120401084470b2e116c39e85e10d1613a41a5871113d10d2e3ed82370d860d2c21483e9025a10141dd462f8dc217ae2f08b028b5f2ba45628b39074210e4531458b851607ba26dc5970b32273a238c2a105a10d36010834d084611c40a084c188da1bf2238c021088e171c2de838302d510e617b84e508e10d362e38021088e1a3c37085eb0b1616841a68a3d15922c045518afd15ee0bdc272831508fe14ac35286db09810d362d7834d0bc22b3c57d843914850d365658af9147e0e841a644398742136c21c45eb804216e620f86dc8b5f2a942f08aa88a9b0bdc513434d85ee137c238414587460e9454e4021869a05142a680210bd51276042816e869b00843d0849d0b7215341a68245046a00842d785df0e5a24f44ef819f03660a3453f862b05ea2922315c80d04a516e62d7849d0a9a0d34122856b046a00842ef84c90e2e24f44ef807703660a343ef8a7e8b5f0d3411f802104a9127e0d987bb0ee90d361a680210f410d362d78ea9093a177c2a68711127a16e40d9849d0902153437080210d76177c56d849f13be0e941a6417f82fe12822ffc5a70b02035e24880d68b5f00842d787a08bbb0a6416845af893a16e42a680210902177437085df0992127c2d7893d074606cc1a6871113bd1776240849d0b72153401086e10bbe132424f83a30e22277c1c6c593071916e62dc85df0bb9025e04b802e8bbb153434589988b731534010868b132d15362f3849d8042234c01085e311e10a8e17c82a307f31a2400e438d846e0a341a3874909361be4129849d0b690d3611b828d0e4101de28b836c80430e4c3d680770e2205142e3834d1616275c5688b110b722aac1d087d314ee3aac4c7802115d60d2422d84270d861f6c242876f16110d3e2d08668869b01dc0a285c70bc617a456e8b2515722ca43e98a87069a008457a8369149d0d36592823f05421a9c0fc814301a618ac57a40778f5a0e4c1fc8711028a0d3475587e308ce0d3c03b8a0d126e2abc56a899315da0be40d9845b060a07246fe40778e220fe41a68eab0fc60d3c2ee8077137a240c4aa89cd138a0d2417c81b308b60e942ff877480ef1c441fc834d1d561f8c2ee8481069e119c2a68077028a16640e4862f046e175432b83a30f5e0e3232bca6515320d24407462f860a23e44b589751002204a2eec481125a2b1c55089d1130e1f842cf83a10fa10d3e56d8b1b15e6266455a83a5069d1536378854d0e721d7c24083a3069e178453d8ad713b60d24317434f89022b6c49e89df14fe167c0d982371dca0a8a1a6c3f90e22171c226868f0a9a1ce4240834f0ebe0e8c75586b9054a0b4415d834d0bc224e456b89db0366167c22d87db0cae1b0c3848201084e13ec2ee434d95b624f44ef87dd0b3e06cc11b8657069a081422e808504ae034c0b7434f82860d3c34643f98f5a0fe2381c1b310990fe61c985e30e22171c75587030fa6008440c87510faa120440b8753046e0fe240bc5e3139208dc40b47d58bc623aa1fcc5e30902205c1fc8a6f06d228ea1fcc3a30902178c2cf83f90faa1d241a486a88ea3178c3a8897e903329d44c68acf13aa2c0455482f9046e167c1fc83a109021d2240bc5e3153e29a41a487d48e0717a42f186b90e062b9c56189eb046e12042cf83f907421d2417b8a6090270e8c17c83490eea1b3c74e842708a201dc17c8349039237ea408c3e90039203e22d8e02901b1c943ba48018366216a317c45b0c5d1ebe17c87ae8fe71a243ba47d58b3e0e943ea45ff8bfe1b3a21bc43705451f8e2c181450882272c290839300411cee39d83bc8fc3261c4168a708c5f1f6c31747dd93be2b6c3ee899885a7024402141db85ee1d22010c1430d1a15fc0ed82c9004211ac16947ad88961eb23eec3a50fb708dc2cf84b28fab3a6472f47ad88f215c43d647d3889a1a3a217c5a1085d1f4611b8ee48f5b039c20e83168d1f145c2de468d82861a3c346437986f205aa362c1b30f590446088816889fb1b1427e47bd877a1a2441947b383661fca311c34905f2188c3d1c12d056d1e2e17c801d0e8f1a24252416185f211c20a2c161028a16ee11f868a893f2bcc2ef849e82c316ec3888585054a0e4c1688719044208cc28a89cb09e205843a345bb8d4e16ec152878785a21e0611082328efb11a41f747738ae622c23afcaf30bc22bba3a9c9c306d226ea3a8c5e3111a268c1b489668e8f07b4090856f1dde0c92113c2270a651cd61598057038d18ae1a4862a8deb026c0b546e182860ada347c60f08d5))) (q (ReplayFast.packedGroup 6 0x5bc3078ed100da0b420d4c57d03521cd20d2c23f03f105960c38ea682c700a4328415f8bc6234a028c0350a2a161402885d30aea0994057c77f02d605bc040860f01863b4402a800700eb0b74017405180a201ce14f838c80a31134220851504621da405780750a12014403980f18bce2352028c5e30bbe2c64509893b132e135453e8b1315e207c411c8050815f0084220844d091214541888075815e0d6a01ac03500ea14542c2844b01e2174c2bb8579045a198413182ff0382026a03ac03500ea070402785150b0a18cc2e981118af21a2a03ac035022214542c285d300ea15e42c5411182ca1a72039cac516422cdc5318a9506d22c1a028c3490a0100d628a8585006a112c2e9857500e60994349805102bd041e43285df10c501ce2c28515006a112c2e98efd009e08c40e381a71dc61de201acefd0a2a01cc1458111034a111c226816502c608c4168822f0f4e0994144857d006a041c26041a58a2a04442c285d30aea099411884928223013c088844d02bd04460278111046216ba088c04f0222057e118809a8223161428a85d3009e01cc1458efd012a071c01681a70c1e04440b6840105a215e422f812903163bca088c5790b86108422f82d11de61de40c7879280e701cc03a84470c45041e210845f0242041c05c40758a2a3bf42c285d30aea04dc13286cd00e901ce77e851502a216140398447058e04440978575026e04d40e7861f0566057c0808173025e11bc0278299032e079c31e81310a8e16bc7718f23042606940be81fd029e13ec0fb407380e60446103849280e73bf428a8585039e18940b2815f0ba604dc09a85c50ada15dc08081510532047408881e702da045c098840100e61df41f7818f01fd189630f8623889a0e6230fc04f0a2a16142e9872b02d2183e01680291dd617d646180068bd7039c2dfc41b04c116be1ca809a8b1b042422f8697044a0792294c2290a85127624e89508a13122428a831089c70cb467f44db8bc62252260c1650255037e736824901bd12c62d482470b01037e06f81f8894f0b6c124449d966e07c4510449b864a15f40f742498482090c0174247848e0922249c0510a11102e0c6812884930924017400f801e1c9a1bcc40b06f1117e2d58eb6880b042413f438d81ca07d21c1c69908410de654c845b1541031606280c70b010dae2c684da869b144c2e182c7888e174a048c7110042010c1fb8395071a16b404886030042111c1fb847b0b7616b4307839506f2200c1c184e70812187c1b580b3058e0b440ec828b046a1b141a643838042111c1fb847b0b76117c3078451072a0de4401840505a2076414582350ad60db41c1816b0c9204b4069814509361b1424e4405858e177c3bb80b2812300842238090871b0084021839509260e341c98602871b0084223804307ee11ec249845f072a11441bc838d072610142b5873d06da13041c183a302d619242fa812d01a60bdc3128428880b008422f82b7080a04b426083a30bea10a417b86c3096214a432b8774893b24542f08910893712042df861f074610a43de86c305ee12cc4a9859912cd124e010844707ee024623d860f08da050c370816b0ad602441c184a6886f10dc20483fd146d10de517840315350ee62d384ce871b171c01084470b12174c1c180e502dd02b63cf82528087171c01084470086161c2e983b9015a26b40a18ea907190ee605683798b8e008422385870ba611ec1be860f04a20ea41d38378871b0084223847b0c1e11b21bcc46d0ded0d2e0d9884a85470b6c018414589ce138c44e40ad88360082021c711054616ec0a280ad0086285c24985df1346252c4f38b01036608dc14683a30719051601084470b8e1b842b585d300ee0512151c0ad008616b430140ad8042010c22385c70bbe0d2c24d82350ad608fc12285d300ee05141bc80ad120e27544ac82a3138502b621b83a3015a0ee224dc34b0086177c38880210d161b841bc849b13aa188c1ca89c28937008421b8623074602b41ca8972886f24cc4c681b3051a08dc31582f714850de64bf89c9124a0a3411b86c509ce28ca1a5c0430bca177c1a5871113d50d2e02185ad0e7a17942ef8021088e171c1a5857f0ad608fc2e989a70a4202b41bc83a316090d2e02185ad0e7a17942ef868b0dc2269c1a58b0487730e8c2408959077225ca151c1b305450ee62c9874a871b094c332849b10210d2e1d180ad89020e32021c021088e171c05682350ad608fc122834b008601dc2e983b9028a12744748481118e0e8c2a684370e9206cc4a885991209153617c854c893b25c44d08957131626a417c8481074616643a443b98042111c4918abd14ce25f40d98481028a2a9c1a48a3105ea127c13880d3093905160a189ac808702b41a5856b0042111c2e38689047e010c39e86030042117c0a284c1074617d417b8439086e06cc4a64145934226944c583b912c9010e122856b046a15fc01084470b8e174c39e83790c0612042d784db0bd605141a386ab0776034c1c1804286f3050c1bc82c08b7f26342f08988869700842b985b8815b1b941a580ad0b7e18bc3d4868d0c0518be334834b015a16fc3178623115118be33480ad069616fc010845f0c5e1b943cc85eb0d1b0adc0a08e928d1314842e94669869602b42df88b488bf118422f45bf8042111c20a85c70b7a) (q (ReplayFast.packedGroup 6 0x1d5627387548fe7014c75647a7840e1e9a16bc57105ad18de28c86368dbb07943ca848d064919fe20d867e8b43168436e47e38a3e272a317c4430c5d13b627687888fc303541df452b8a562cbc2968b328a57149c2958b2c8a4b2cc459c8525166d0a5614a858d01d23ac23efc44904a10a0e27887dc844b08e412b41ad85060a1411281ac8fbb1454192436d854207760f7857303b90b16288836c848b0b1412286908f47143c3d1471f83661a66368865f0e3e128230cc6190af61a6224fc2ef01a6127a140c281099d1f6e47687d58bbe23ba3cdc5e111e1129e1c9871487db16b438a40ad847202b215cc4dd07d901a603484a6828f051c0a68189057106560ca879b11491f46014802d0e660c04185479b8f3606541798896832b06543cd469b853e07ba063c0c70d35025e11e84c1012d1ef62f38a7e8f5f145c73246df8b861b7a149c2930d19117e11e829508bd0dd61ba835e8ee316143b8469588261a523d6c0d5140a0efa3d4c1f102ad036606c870e88d7063c235461986b21862140c57d0ade0a023d3c04f013639a432a437786ee157a3d2c18702cd0e2e1ba838a835b06b40f247a38912099200fc063003d1e7e1ce8e6707351dae2a5839c8ecb062c086472f85160b42172c2e51cf10b8617087648d2f213c73843e786e21daa0a9c1530e5d0f861f383e10b0119be33785df0bce24f21f7c2470d2d042e08585ab07dd1e661d284268f273e0c092478d8aa631323bfc05501e910b615b818703b1052e0c4842d02951dde2f187ce819f033c0a347738d960c123afc7230ebd1dbe1d083fd07751db606a876c8c4b146c22482ff0c4913f60e38354884f0d2427e84268bfb144c2fe47698a3e39a2266c5730afa13323b1c08906dd1d7e3a184d90f1209cc05480ab09b21e24040875f0ee602e2037c06f040108a659f82288ebf020415a46a781021a9a180c51b06011d6628d82b28ea7020c24a47518132083a3a5c5df12cd1d262a484f8811f3e2c04747398bbe269a364c5830b0e22d42c386c90b0e162442a47358ad61b9413947318686133a396c5df116d1c9e4c285df130517562ea88ca8e430dbc45184a48e3f1574129471b9d7a319a38bc5850b06154c27c47098bbe28ca37ec5e115891bc61bf825c8b3b11fc2ce46eb8b9e119423d46db81aa2022366c5e116551b0e06a87c48c6f161c31b427789ae1b0c13b85808d87089429945f58a3a07045b244e58a3a0c920bcc17902e632d21f8c3a70b5604241f844af8b0e171421e85d2881b10ec223814887b3011404d43c78bea0b7400342ab80aa09420acc3a11d2d055e15e823b055501b6247806c82a705640a981571ba50ede28d8288857f14d415f415982b2054a0f1c22503c508a61148d16869739e4198c01b1ce108a66be81551ae1054e69d81531a5d045646d834b10c503f62f28876811b227c46d84e511d90016114853e80071bac35d86c3016e3af4237819d0c7e18f47608f2f0de2001405f86cd08860f1c2c3811507360d9404680030ba605b477a811702760f6407e41158aa6174c0b6813b066203ea05fc6bb078e0f0c33f40058b0e02fc00284430db502fe35d83c70c9a0f5423786c3016e067431f84af1d821bac75e83b7017e0204401871f0dfa177c20640bf88861aec1e3847b0c9a11842328e7305b63a14034846f0d8602dc0ce863d1e5e18fc76086eb07863af42c3811501ba02140b5864d05b63a140348055016e00bc3848175017d1c2608b86da817f0f5407e8003017e022c3708e7d198e07fc66146fd997a33240ba80bf01f9045602a80c3022a3a9a378c6c30d761bc40738f968de31b0c37586bb078e3af409480e7054a2022375cebd0dd6171c2e28e6f000e11dc3bc46eb8886161c36d46e78bbe22fa371c5ad09f11b8621881008db7174c1be86c48d871b0c366c37d0b92110c2c386c58c0a0e6a361c4431d7a055435d83c708f605442c389cb02ee04042e946bb9d7a03363868443083604ac23d8123062e0a640c680cd02191ae628c85171226022451342ad84760ab2352c5e110790a4e11e829300a607e219fc50f067d1a661ac864e8d27035438d468f821204a20bfc55502fd1636124802f01b607e2248c4910642134a26ac295047a13542c644c18b121302346c2930c4d1a262e287a48b1b0a542c644299d4210a219fc4890635040e39885e70f1a1cc419f81030e6119fe225867e87bb0e841ee433f867e2d5a334c239068d168e289831a882b168c20a406d8a1a01b2305c51f0c150e0e21d838289c314742704661887a1b8a14ec5a5053a1d6202fc26900bd08ae11580b2882b105418c46578da21292328c0d51ed918ce02a8306851f106c147462f883611ea315c0b10a7d189603f8083070d138e1e08cf509c6342a311c48b05fa0aca30fcae914c60fec562458b85120c9424583068a030e8c1de43ad87520eb4753431d863a001a270c48d037a0c921d8c35f000d0bb61d882ec81bf071406f44d5834e117a260c23d0ec508060f882008707118437543698b8e0b1a03ac08300e90d6e27088e484c70ee437342138ba63df40b541f78706210a0f3c223063501b629a831a80a3015c1594035806a14540288447046201b2028c03500a208c428a844b00db16142e98575015e01b41324051806a14542c280510c46174c118806d82d6) (ReplayFast.packedGroup 6 0x1743ce846707de0e543188307078e3b1c24844679d7e0782229cf6f11d5042e21a828d021510d643285e310b5109e2ef887a881f0b2441443ef8b121d7c26c8127064209221f1c11d05a10f3617d875886b7013c029816e85ff121c1e682db0cb10b8617f875885bf16b439e42ab9e0a212213fc5d105320b442fb847a80bb0174123c5e50fa9086605882328217177c085417b84020124358410b90ca22dc3e787ad1115017602e8281048e025c28a84d90c461d7c243817b0166042c73c821882170e9c207810a848f01741ca80970502136424380f3050213640e782db0433152c10c41e1872a03ca0efc2990596041413f417b8b5214dc0f084ce829703544c040f38a2a283c2f98324817716143af84d90d060b84507405d80ba025e2ef835b1141017614085ad039e0d5402b84870b5212dc28a82670ebe13640a583e3012e188c32c824703be3bbc15580f3005e01b4233855f078e053c05d817b1cf209ec09d805d022d025e1f181cf06aa015c28a85850ebe136416f8e8b08421004777816d0e16025c11881a887c7073c1aa82ff08421004777816d06f61aba0a5c399039e0d5402b82fb0ebe091c14c81090d220fbc0a543cf890a109a032c5c700c90f0e221858701ce106c06283c30be2124c0b743a38876174a1c1c02d0036072a1b7c75509ba1d5444b4367824a0bf67c18128857f0ea421e814701860b02140c5df05010aae2c385c507521602079c587104a12c2070c0f301c10a0645084e711b906be1558316829b030c0a640e181c200ba0aec5a90442088c14041578bca3e420a5c2cb016504b61d080d510220eea001c831108e298c4dc815d06ce20244fa8a63149a04b4001814b1481000e11d82bd02663d6433d83e3000628e422d83a51d45000e386840f0dde034c001412d901208ec15e8a31035e29040ab8965099a08c4489867f04ae19743398f590bb204b40f8838314b61864036845282af06bc520843b0b8a162428387af05fa1b7c35c854d144e244c52d81f102ae19e41e7836e835f08ec2cc813307463d6433b867b096610d423f8481035e194a0aec84714c605741b341af94aa0afc52d415d9062211c5268a6313ea215414f89650516111c4dc82bd046206bc096884e82b7103c377400382b6000c0ae4855888e0b441188ef1030e213e1ca89aa908f177c4504359812a11340b5414b887a0ea4317841b02960b041c483590eb5206e222881a908b177c4dd430f90060c3c37b45398a7202ca421c23b108307c415742b9846e0ae2157c349074a04cc157842a905f20bc4284831913a179444f41af93ea19fc0d7482f836620fa33fc9650366244a068c18702d10316225867f01ce106c23d80d102d1003e00780c4852b003c14a47f3801e1fca406c00f10190fbe00783ee861f003c18747d1801e1f42063c00f018d035e00780d68bff003c2ff4097801e025a416c00f1db90b8600782e08c5b003c31644b1801e12c2341c00f0d0508ae007822a8b1b003c2c64075801e01d206fc00f01bd09260078248848f003c1234301801e0c02369c00f0da517de00785f69053003c74941bb801e06ea413c00f1cd90ece00783b28167003c059402f801e00ba412c00f1cc1208e2c487ae80cb111c03286df0085206e28f8506858b1f8c162809088a7289c51c8a551012166c23f845288e7085c23946f38b1208f4172461b88fe186c38342bf86820afa36dc51f012a083a26ec4dd113114c618189ef04591466518854d1499029e00780a6899b1b6c51844758382147424d43f38a36065a0cec511032f111428341038a2e14c2050c5170a0d01660ce80a1032d003e02c800f0726040a007c00f05160fcc02c4205811208121f9c41f08e90bf628c8506851f0224390425f87e60c6a076c89f11b6137c471401f853e03b434e801f0fd23ac437984130196089e7778120824f15f42b985790afe134c11384cc81ef13e4269401f81da0a7c758869d1d4a007c12f80f71dde049a12fc0ed0d3a1bcc2bf825f00ae0c5c2248243051e206c01782fd072e015c11881ca90370904379431f8a360bfc224831e8787112c13040c58b0e03141e187f2903312340d3832480c71a5c738801500c6078405982cb0bb9205e2f388948bab175442d420d85960b420a2c109024902360468145041a2362260c7e101aa204214ac08309820a52409c5df0bca2a4a260c2e909810e1657385df15c90ac61c2825c84530c54114417982f233040ba8cb2819f061c15880ce8c27154c3cf86128a63161c298473b9ca2387427d8e4a8a4b1c0c432444195ca062e2f08ae8830b062c1684167830a059a0b2c16702de11040b2418593fa06120bbc52b0a49052e068817702960c5a229c0d507420be439d43ff87fe0e9422984328fff0e9c209825087e30e9c20982511ce60fc2085c465021510a620488a0855b04cc1d1842905590fbe055824707dd068e4ad87ff01aa280a0d0c1a303423822323ce8b0efd0fbe2d5864707dd175e05a85d68ddf0e9c37746bf881e1afa0d6c57d0359057e0af88f090231fdc12b40cb81961d920a3c1470581203e1b5859f13d9203606e80eb005d024624c80908087126402146eb882e1baa1f8c41307e112462d384908c2b143c30a42bf8a1a0afa0c2c1851db516fe22185be9003146410747c38a2a1f0a369c41b0da5)))) (q (q (ReplayFast.packedGroup 6 0x8840d081a504ce05dc29d8e25027a38620d0c1dd011a0ac40d0417982a60a2c0ee82b11dde1004210824d0f2a05e413382fe8303060446d415d85620774046815302ba05e43f481a50442068611980cb81f61624065417985160eda0aec08d01f60a2c0ae85a90e220e743f48179025214fc23b86f309a105e607d823d0b120a4c2d489b102260a1400580cb8412010201bc24d05220d7430384ad0c7e19b41a9828b03de064c0d0846f0fd20a04065817900b6175c01b8d291a82350c1438d228343100421081770a76381c68681a1006e06e21dbc42105e10ac60a9828b076e0ac41edcf8303e90ede0a9828b03ba13e4158836e846b08d43c3436f8c4e0dbc0d242fb876e0bec139858c86df07bc2bc842107e60e6a158c1dd05610bc6094818505a90ac627c81c11dce08843f4426f9466293c514878b148507760ee839c847f07e40658120833713cc0e082211dcd062e44e85e111410296137818a81470a8c11f832d0335016e148866b06ba07cc30380a500b6175c0518d351a420bc469b423f99ba33ec27d8cf2833733f468284fb19bd05e60bc82910cd617b411f82b1016e066a194c05500ae07d2158cc8d19260ca464742a39a0e338427d8d0e847f32d466583291981080e1e08b7c8403396472984fb1c3d07862f08a9483b735446f480f91bc1060617b81811369062e22a8a6082a70e740ee820110621fa414f82210a7e07740ed818b03c21bf41fd8ae9103e149c0a98c4f01d20fcc04c8a6d1aa608d4044892883c30a7c3f481dd03b6062c110853f189238f41f985270dfa20f4574815301a608d4101418b8e7a08fc1fd818a83b71fa414f82210a7e077441c8ae515822ce40a983a107f6165c06980db18920dbc1dd86b10d560f2c024867303b607845934201873a0774418839d04020fdc0ee823f0d4a0fdc0ee87e9053e054c069811b026e0fcc37e82350316080e1d083bb0d62012410181930362178454a820512a1080e1dd86b10092178454a8951093a0224101423f8e7a08fc21c86cc847f0e840c5420187ee07743f4829f14be20e43d88ae51582054c1d080d301b6046c1dd81370d621aac1e5804907a219cc59c85970546076c59381e10c5618b20f0c7b1053e1fa459c8221046a253410089e9047e1ea450f81e10969080634687410362080450f423f929a0a7c4f487a9143e08fc0c982b703c20f6c20684d10952141a11ac29f0d8e14740e087710562083a0edc2f703b61dd411a81b10d350a8e5728b390b2e297c0bb853b165e33b430e831506760a8a0eec29f053a107c0ee8eef0349076e24081da854738bc1518e3684ef162426b82771f0e15fc0f7436f82ee0dba0d2c29f055e1fa20a9c1a503ea0a0432a8152896f0bdc3a386108437086c52e44b38892161c3f144b188260e9c3ef44918b8a282a233c16f104e0c021dbc51b16be0eda227c2530ab216d2203cb5f05110f6e76383da86df14ec71e415d843e0572162c44d058903b61b780ec879b164440740ef804a03ba180c16f060106762e1819c84f300dc05240af8b9602ba0b7c48b0799032e13c80ca808b172c022804702dd0fbe10f86dc81df00643e840df81be03ba049c01b0126015435e43c78afa15cc29f84d6857f0c8c15f4161874205821dcc2f705ea27e21b1c5df06070c0c51d83fd14650c0e2018409153d0bfe7118e3b027a385a0c7c18f1de1026e103809a855f04a43b280c18256030409441278ad6049a140c0cf030e1ba40fc423b830a0b440c783f481df07bc0fa80ef049106a62ad84a2832f177c4ac414788c218ba04bc0d506c5003e0078096821708ec15740e1857e1aca033c5df13d5003e123823100ce1e74140805d001e110c26c85150c460d540e7875f037e141c7c380e10ada1c3417f400f86aa019c2c385150886272c0e785ad006a136424382e100ba003c351810b00ba109c2ef88650f9e222c47588ab119221340d488be8217161c22189cb0752058c0a3400f8b0e145422189cb039e0c0c26c862306aa1d7c24385a70e1a18bc35f810b001e053423285370af202e41e3410b86aa145424383b91032071a079c417061d019e123810b04621c2414083550b5a1d7c01a848709b203cc033840f07b503ce26c805d050214541aa80f31f0e042c0e785ad006a0fbc17f856d0a0e211440b81970876177c51d891514ba202c4fb8a43108628a20ecc4db114103ce085828106aa121c26c8ebf01e6076420383950bbe29220ecc28106aa073c17785ad006a121c26c84670921042e085872c835308dc42041498b5a1322085c28106aa06c42d6803500ba136420483ef021617d42ef88bf10f61f3c43282370259042e14085150b0a042c4e585c706aa073c2d68035090e1364033823f056e06a40ec88231d1605240f0c2c907b507661bd844e83530174085828106aa136424385ad006a073c02b80670a2a3e1c34481e080cf14542c289cb02c606a475f82b703b203cc164806685b708e409641478876051a085c40907de0a041aa81cf00ae16b428a805d09b23af40858f8705fe0b6c2b6819703c10b6e210816d0a0e0dec0f0c30705b6152c268410b80ba0a042d68035039e0bbc1aa8427090e136475f81e102150fbe11883ee892316b42ef85e70b66095426287ad1429121611c84c087df136414084870b4e0d540e780570b0a) (q (ReplayFast.packedGroup 6 0x29a052c0090726028614f80290af207bc3c381c100d313e407e405b829e3e1c000402980120e4c014804d84620e72014c00900521a3426a802900120a4c34683990e2a0284005837b039d002e005845e80731e740af40298e2a00a41cc829f0462029401c804d03e900e6052871504620e640148039009b154c73d816f070500e638a8231009a02940f480290daa017c11783990a2e1a2414f824d032607bc0a6857d00d20c4413280ed09ea02cc3b5818508a602d415382a300721e7402d40a58e2a017c14f8829030a045c38a829f0462017c0148009105206142d385890182014c12d80d70396029409440c180120c842d3858903de15fc2be80c10aa61dac131402980be1c5414f8009005207e42bf8573014f08ec4144029853e1c541cc85170d12017c01480c70142014c06d85530ed60dcc1bd82d1081e119c053800301da054c3d040d784b616241d980db0411031e00481f503de15fc2b98113047611a2014c0090b4e0a7c07b812703f207bc0298f87018e00a40d585f901ad049e00485a7024e15f4168854904ed03de00485a707320a7c09e817103f2014c06381bf0356069c07b4171853e0e6409e80090486049c27c81c5104e15f409384f909560bb41ab8f8701ae088c1e3413d83de049c0c084f8818f162412d80c701b617fa089c3f502260faa06bc5a701ae135a08bc22703e901a61948068821705cc0ba810103a2045a07ec08d01f503e672d80fd1c45030610f85328177119441440a583560f8203dc4e307820cdc101400980120a7c03d8eef03e90026072800880f70024072807a8013007c00440a38bbe237204cc5df1525017e353827280ab029410d4009834a015403d80db01d20024286854b014d015602a868d00120a7c34d869d0326090407480a301760b64046832700be06743f483050132065414080b48177015405184f9053e0dba05cc2470f3623b2051c0550d3a03a434d8241048615cc14f800903da0db41f180a309e61e8c03a856107ad028e02a829f0d3615cc0f6857d0012028c0c884c70421028e02a869d06da0f8c34d82410d1a078c14f857303da15f400485c30b12184c26b407d8a820c6a02ac29f00fa030402a800901461d4c244850f08ce02e2051c12b00a6030405d82f10016072c012802d092e028c07c81e70a82029a07cc51104fe0e5a05dc5c30b121e7a05cc6cb092901f602a807d084200240ce839a814f0c6c10e8083014d028e2d4865880fb002415081ed0f2e15bc15087870a26097a02ac29f0012170c02a807d09f213dc24a81bf052a0bc203ec4710b42066a02ac29f00aa13e40e0878680ab0a7c00485c30b1211c42db807b0336096c24785810f0e123c28985fd03760ba4188403780aa0c2a004c29f019606e414f80370b12002434681ef0ae6090403e82f1064e028c21040b59be2378c6af80f919f10026004807b853e08fc168400984b6036c02980d3036206e414f80370b1208c4168822f001204a417881850e8201ec05a853d0b82075c0858621105a1d7c10082a3066605ea05ac27d0b8209340b6817901da06fc05d407b84fa09ec2a584cf0aea0b9426840098b1200dc004829f04620b4403d80a3872a154402085c506be1de203dc0531f0e1e5400582cb039e0e54319802706850026089842103b200dc14f822f05a200240c380810165002601b829f03721e5c3ca81ed0ada1e242d6822f0caa0b4412d80b903ae0b44294817108d616241268605073210fc1b9837b0342002405184528013114c09e873b03b605dc19a80b51b8601ec004413d867604f20d0c7b503ba08f40518cd70342335211ec29106ba181c2eb8d4d066a352211acf6911d108260298e7d0b021fcc24581ca82f7226c41f8891111e21f444f817b0edd07ce45085df113d07766ef8ddd065e33120dcc553006d069614f80ca806f0a7c01b83db1dde00da085c43715c22af41fd8a5a806f00dc085829f052e0bc201bc0370c05042e01b810b0c050686212826a8217107c1ce40fd89f63972067c5e50bbe253a065ceef07b500de01b829f07b63bbc01bc10b053e032c0fa80e903de0904121857d0afe064c31380370b5a1fa406781a104ea126c23a818100ea174416080fc834300dc065810b053e07d407481ef001e06841828099032a1fa46f88d5f19f2033c07c8de283430a7c0f782410af2189c00785ad0b120c9c02f87e9103611142fd405f8802108471d8d0b1bee381470b82af04f2390c30081f300bd060614f81f501d207bc12081930c4e0bea085c29f019607bc01b86e30af208d207ec10b01f905e6133827b05fd032e06581c102b9042e2f282ab117623143e588870216229a0bbcd4f1ab613ec6b0415385461cec09ec32f0401032e01b800f0dc603ec14f8589019604a4095825b00a60e743f481a5044209f42ed8233034a003c37180fb0362206c10486f30a0e10ec1b184e30279032e01b87e9044208cc2d68421001e1b8c065413d801e177c137403782a60a2c09e81f503de15f40c98627056207740748177093211d413a849b04e601a428d87d71ce20a2c0f782410c4e049c193803682ef054c145813d03ea03a47388153027a077414586270326000c0fa80d3011a06941fb8181116904f61588153051604f423a815d8f021fa209ec1dd011a0ac40a9824d1dde05740bc87e90f2a) (ReplayFast.packedGroup 6 0xdfc116406980d21e72067c0e305a501a60a380f1028a16b424c80cf00d2113404a816b0312200c11540698e1e1bdc08d84f900d21da408e8c4c819f051c2d680cf02161dea067c147019e051c2f740cf82521bec38f80ce828f0e540a241298bbe16d42c98129120d05161238231093204f60e480a68227044c317413b88fe0ffa08cc4e7108d03c62ef80f102320e541234129836605fa08cc4990231049e2f188d081830bdc06041198012037c12382310391041622d879881d30be41de40df8f3a091c02080a3008203a4053828b020a037c11880670e2206542ef87cf11161c0c1818485116d0416388862f08360d9c084810501fa0e2423640df81be03a208bc1d310b9044e20d81470cc23af404e40e981d2029a027c5bb009d04461ea83cc81d7102404b40cd846e08e443340a7814e02b6118824680fb144c2d1842d0a7201f2053c041014e1a3402e81110bbe02b4089870301d6247438f86fb0bce204c53f80cd0eae1c1c547806d151503ae2ef80f10082029c34681110bbe02b4089870300ba045c38f86fb0bca03ac066c6d908ba094c12c855901a616d422183f7062e0eac130830900960332075c05d0eae1c1c25284a105de0bd42aa815b0b6a2984075806d14ad045e381805d02321b6422e8f6312120a6408b4119894a0bd448a4113814e037e34680de815b01744328703015a29a408986d908ba3d8c38889fe82271aa425240ad90ca1c0c02e81130292179c17c80ad0e222852089c11910ca1c0c02e81290e3e1bec09386d908ba094c2ac81130b6904a602e892505f202b438889088233219402e811914d2205404b84091451046602e87030232198c1e581278252129208ccf6304b21c440d1411387ee0a6418741118bbe010446e40a78082049c08885ad014e003a088c79d0012010408985ad0222177c42688dd115621ec432870302320bd40f941138bbe22dc42688dd115621ec43282f902261c945084119894a1c8436c811908ba1eca094c2f90769044620d8110824f01042ef88dd11ca21ec093800910c9049e38182b882331f9c0448972822f110c2c385c711021b4a088c0e7061e04440664113909a23743d9886482230f6408c86488217102439e40eb8bbe2b8c2018a5c81c30e8433440db874a19a2065c57b0aea06b2063c0e10d66198416e82be816b112c33840418b5a010401a82468083036c0204067821203ac20b82fc808316b4020851d0462101c12e820e8083002403380c700821e7414c844307e21d041cd830d0a2a154c07e83ef03bd01061cd80410aa6092a020c0b50082002432380670b5a3af40654041848e02d439980090c8e08bc75e81e50a2a031c2c2805b0abe1de42c28515008204aa07ec41b0c5e038423640f7874e104c2d581090ef903ae20b814481af177c2f3881708062b6a065c12b0842042409040c78736035c16c40b58532019e12385ad006a109c0338009051a037a033c067018e1cb2033c0670812032c422409781aa03da033c0eb0196019c1aa80b5012e03dc06a87ed05e61faa07bc5570c8216d204bc0f70df616d42ac858f012e1fba07bc6ad0fc21efa075c009032e032e0758009097200240758523001203ac2c980670a2a02d42c280f70b6a1bec356885310a20bcc02d80ca81ef0024204874a81d702d407585df0b2616d437d865f0d261f3a075c5df0851019e2f28067018e0b7c00485e50e72179428280b50b261a4c22e86ff0b6a10243bd40c78f3a110c063851d0ee215dc2ba85310ea103a600480dd81be0a3421340c7818e036e1aa8246818f110c20d80c71d7a39c40758260818f0e6c28a85850886272c20d800901b60c3407082730b5a033406980eb01ba1a0c06382ef01ee177c3e788ab119203a442640f78bbe222a074c1330c69037e2ef886481b716b416c80db06aa0e6a06dc4f701af151c19f408f811e175a065c01d0fc22162063c27504ca145427b40c18812007205ac4d905b2003a053c06d011902962f188ca8137036c074802e809f1a2c072829f0d3a090c1688165009e026a050c34904e101ce0398518813b102c16a407380e62adc17982f7150901ce17a82f714cd017e2e1809c80b717141d140298f0a0ff43c7400b92f6177c3de4009853e032c00483c500150026005829f001203cc0058111005208c4014800b01ca1c3c1cb4029801616ec02f800b053e00a406f801b0056016c23380e5071a048404d816680b7002c14f80290b12016c0fa84a902421e9c0b3405b81ca002a014c00b0d1600a41ce838300be002c14f825b0492013c41487a505a100a6039800b853e0024014875d014215e40f780a500b60a7c050857903de17142e1802900121d740058655021e04d40538e870e261de2053c4310c861b84237813b00c2170c09782d1021602dc0aa8005033205f431d839108e502960e0823100d1016e14f80a10af207bc2e2856d0b8615dc004805b1d0e0b4411d8ef281430284014829f0012105c34740a18142017c1178029053e002416884170c4204a2050c02902ba206c1cd402980120e4c052829f0052002405082310017171c2bc81ef0b8604d432a810f0dc204bc0aa800b014e12ac07d805d106a1f640f887fc814f15d42e485530565002e2bc81ef03f2014c00540a5853e00a42bc81ef001202941c785c50ada170c2bb805b1d0e))) (q (q (ReplayFast.packedGroup 6 0x20bc38083a1074a223c089889280cf02d4046405781d622ba029cc7500970cbc63340418e22013a011c5850a2a016c2a983950a2a008c20d8041064a0acc02880ae8083145401185750179008e28a806700a215bc18c851500ce0144054801b090e39ec325847b0886111c02583950046010412586f10c66048c06480808047145403380510152006c2438e7b0c9611ec04d80170886111c1ca80ab014a012c0298057024604ac03d828b05320434058889f001e025c2ef802301f1014602883248137006c00a8019038a026c437832480cf145403382b3015211ec22183950b1602be00487330e55019e054847b08860e5428a858b091a0392025c0a9072a14542c280671dde0c9412585750afa15bc025862f0c61019e77784f10152019c2b7851509d6030c2bd868508fa0e5402088e301560364082409790c210dc5178097100d02a60718395015202bc1188015004a00240e38128815302a423640e580121caa071c5850a2a39dc1ca80ab06be17dc00340d991e214b4474403f807e1dc2061ce7b1ce60b9c13240ab872a154c0558508815f13c420a40798a4a237203ac11517f1011e3fc8e71002e011c3b2812480df088c398406180de3d8a02fc01d00be045a01fc5750a3a00fc27282b31d7a0dc400387791d8e06dc026c01d026d00fe2ba860b005e147401f820f06fe1d3a01fc02f0caa12ac2e5802f06ca19140f583411dde05f408781b502721b8409a8061072200fc10b8079025d00be057804d0e1e0d64061802f00ea161407184f101b1038e057804d0e1e0d64061802f0b0a00d41ac80d984561e7c0c385dd000102be026844d0b0a025428e870f06b2030c067868304ca02bc2e9407581b20136401804c80ab1c3424f815a805722f41468856800b072408a8c0c80070d6c0e34001803600b4738800300020c9c3bc801b005600b41a08075036a04e4196855301f500060168327003639c40008137026200140be85c300aa053c09a84fb11ce1784475405582fa04c42e285750ada170c1a08e87036a135c25f8680800b170c2e3802b000a18ac07f81351d7209a408082a910cd00062e285c301c60154001801b1ce217142ba856d0b8600ac016877900023a1c03a81b509ae04e4196832b01f6140c0b64055805a0c9a001c01b1ce200b400183270b8a170c02a80e3800a18ac0038223027d01562ba856d0b8605f402a84d705c61de2001c5c710fa006c738802d0006136419381310b8a15d42b685c30ef2000409a8e87036a134c25e82311ee207c44874003908e006c73885c701c6000c07d84ef10d2006c73888990b8e21f42e1889b114214b415e83450a5203fa071c5c50b8e03d452080351012038c07240f58ada13c418c80fb023e07b2072c57500ce1b82065c29b0e8100be0e181bd005d02ae28a80a50c2a1a7c24487730b8610f435740a586460f9c17540838bc622fa040c8e3113e1f3411488bc80cf14547778ebd04c9009e23f84c280470c0c30f401d8012039400e802700ce029440180830ea613b439180ab0a7e008c00a80f500fe02043a687ab0f621c743dc87830a4e1db2041c0670c4a0e6a033c015004a08c427e4027803a16140728081015602a40418027002a009414589e3023a04241c98067080a032c16b80f702360b3432784a70462071c3e1411d823a0074072828b0dda04ee3918742825301043a1411d81ca020441d801d0ea602a404180a5053a200c07e824702390076072801d0e6d0476011801501ea02ac2a1807f01021d343dc87830a561db438e40f781521d8407b411b804e39ec0fb40cb8ade032a06cc16f01b2138401781c30601042e3a28762820b22f447888a9118e0414474410383c22a42056c0ad091a0b82052c0a50e2902b60b7880d063d029600e828b018a1bb405288dc803b0074056874301cb0a2c070c2d1041a088405940d581aa22d200ec29d009a007206ec5e3116d031608e80c4803b16942c187891d5e13641fb839308f2002406e871102520e74217854f09220394085801d0276292200ec10308fe1c1c2ca86cf0dae0fa400e8a3512c203844f8401d85ee12dc00e8ac6821728045568a9912ea2ad45168aa1047211fc1bc811a81cb002407285e30276259c4fb8a3b14ae08e4085413b85ee12dc25283f9159d03962f18a03157625fc54f8a3301ca2aa206ec1290e223abc00485a508f20e4c1fb878909b2037409d8805146a25844f882db145904ee45782f7094a1b5c1f482f70c220efc0a5881c81bb3abc38885a508f20e4c1fb878909b200242f1813b1466259c06e8a3a827722dc17b84b71042282424289848253002424c85d50bc6149208ec5e90bc2235208dc3a50865046617b896882170e8430d4103948a26445698935036612da073c1910c9a0e1a072c2390275038e09989f4815b1c8c00480ac81bb12dc4fb82db101502b6056805d05161e7436980670bbe219438188a1116e12dc45f40d182121e4c34740c5824e23ba058c0b10a8502d603680ec809f03c402f804f093203c402f80e5053e0e34067870f0c71017e08c80dd00bd01a677882d080bf01a42c380f1028a017c16280c480bf01a40788587028a113402f80d100d2051407883ed0a2e040c2578e6b000e039c05a8377007503460a2806901a2067c1ce40d181e20514226806901ce05a406880b5075a) (ReplayFast.packedGroup 6 0x236c04283f700be02e2042c28b061d01fe145801d10aa1e1a03bc3fb00f501d628b8036805b002401640738a3e111401b406f83660962035cf6303621b6a002c0050699019600286c480c70014163405f800a019202dc0050f5d015e00286de80a700143b4404b800a0da2022c005139500fe0028604806f00142e940318b5a179c12a8057098900b60028447069a147c0718769012a0d6402d80930c1e07341074025816201147384019800a01da00ac2f500f5004e17c81a901d1004600888c7008e107c07a88c08023177c464400f8dce22f2002c011002600142c2858301da02341188535001e212a008c0130b0a160c3a4801500222da401f8696802b004401b85670ac6033438b865906622da2009c01100f600dc2c285830b12005427a80ed16d2321c75e8e7118ce006400d80130062309463a84bf0656238c640805f023e313200ac717002200dc2c285670ac6160c2e68589099e027c0c881fb00c62da4046800f0462072408a8b488023004400a80370ace158c38b8e7903ae00b4012839b0a96133c03a8326804b161c01b858300f6004432687170096009421081d7002a159c2b1839500a608cc10c806e80a7004401b8e790e2e160c0c8858700f61934025802508420e542e68567062200b40eb80150ac601d411583270c56133a008c717000a01ec2c2858700220c141b2805306fe023c5c640538b0a161c1828365000a01ec19a837f011e2e0a008c06b0022014a002c5850b1207f40e4800480970cf419c8c66804b318419d8c80802300940088b5c804b0cb419a8b58800b00940fe807b006e16142c185890e2e012c002808d01fa152c007809f022a19341a580de800b07f438b800480971c5c03d80370b0a160c0eb80ed18ea2e3477e849300962da2002c5850b12303406b8004804b021403d80370b9e16142c385cd004a0c14073807f01660cd475e8b4f03fe2d22012c08500f600dc2e785cd004a01cc073807f065a02ca039c5850b06161c03981fd0b1202aa059c0b303fe1c5c61e40b38e2e303203fcc0303fe30ca012cbff03fe30ba00ac56b0dca09cc14c8015004a01fc1e4856b0dca09cc00e87fb0ebe1e3203ac29901c100fe00e8299189900de01b80750b0a160c2c4805f007e236c059807b05ee1c5c38d8b68816716142c180750b12017c05e80b2806f02f403a85850b06162402f80370167023441486eb02bd00de06680f9064201d401f807b0b0a160c2c4805f11b60bdc059822100d602f414585870e2e188401b8c6681f302cc05e80cd0b9e159c38b85f70ece00343b540bd80ea007439a40b38e5e01d638b80b3053202cc2c28583189a017403a8231011901d62c285830b12072403a40b38b0a162408081c901f202cc2c180ff017a177c08a41018e6a02cc11586eb073903fe2c28583011903e6059858501f2160c47840ef85ee01ea05ec5850b0613e460640b38aa608c439a822f019a02cc2c2858903921bac03680ef001e02f460640ef80f616142c482310392159c2b185830b0e0454002854b099e0c9c34b80ef01bf2d2419d8bfe800b16142c18589000903362c180b9046216142c18589039213d40768c0d015b035c08a40ab80be04f2028c23109e2008c28a80470ad20fdc20c82a50d4207b400481010ada15bc0288283056606c40b182ef060e1f4c06f87190eca0ad407f80ad019a130405540df89e21a841188009054a07b42b7828302c61454159856d00a2040418387d30efe037c0904081826e0b3c040410180363afc311816f0b1502b6011854510b602b442b40ff804622bc2a280ad1159037e7778ebd051102ae3e280ab0f81035e2ef80788193177c5014029848e1e74014841700521e7414c83950d1e0c3c77780de8053179c02e801d0bbe00a456d859101ae16d2014c231003a017407f85df005216d42c8892b019200244c240c983660322014c023003a0e5409e87e9003e0b2c014882881ff008c2ef8add0b2216d4201889681fb01b416c80ec81f70bd408c40f9809e055a07bc41d008d03d62f188c881d7017c43c40d581aa218a015c02b003a21b2072c2c902820ad205dc80301761bda071c0950c9102264b887e5011223fa06cc41f008d034600e804e8193017400e85b5089e155439440b5816a216a063c41305320342061c36b02222ba205fc59b0b3e21d2041c0831171011e1528046817b17542f18078808f1fe47578e95008e0bc204ec09b0c5e11b404e875b018d02d67b68882806f00dc09040b1803a0a6c09b40af8bc201f2056c07d0157178c27885150ad200241fb887b10ca08dc152841d03da08c445b856d0ade283c3ee805103623afc09683070fa61f3a03ec8ef00fa049a054c6250159029614c8244807f007436440038aca10c42e485cb0c1e000c1038213030e171438281cd007e170c1d8409d813603f203ec07d0fb5026e22380bf0bd501f604b873f0f961f6c1c982a5053a16e420f85a1117621dc2b885730ade2384477809b11660e8404e844508760b4445388c50576088422d82ad0466221c03e88e70fea0f3a04ec41f053a11ec04e8e7106ce005c0c6810c8137110c31781af1ce2027204bc2a5083e0c3a040c5c30b8a000418e407b83e601ec20f81d880f7002442888a103e63abc43482370b320a941c985a10b82224444c84d9031613c444b81d90462)) (q (ReplayFast.packedGroup 6 0x16f40c7800d012a230c0ea400d830e01a2005c0f7000b00e40028443001601140068031012a106c128837d00c9002e002800d0072002c0028039088600b2005c00b083618bc053809c801b010400280390886001c00680b90046024400b800f033e015c11a8481015a004c00a80b3011202844154013800a0a2c09d86d2801f02e4007806d007202e4006802300260e940038235015a041c0118091090200140058015003a023402f852f009500560118091072a021c00a8058802f0f0c002401380720014005801300a6005c002800b001a1c9c2218007004602440d980190102067c02b807f005608d400a808680330014005800d0e4e008c04881b3000e089433183d30886015c11a839509fe01fa00bc005001600ca009c005001601ac118803e801f004c05b800e802713dc007839b01520012007c0b901da022c0068231015a024423f84a10db2117403780070071003600f8005817202dc01c80b904620024002803d000e041c006805d04720244056801301820162002c009020e02e4118803d001e00e40118007015a001403b8016800b008c1188ec5088e006c002805700ba018411a40178742041c03a83bb025a1ad411b845d01260962008c3bb0fee02d2006c017003600d428a800b0e7a005c00d80350a2a00ec01085d1002208d428d800d08a202141a4802e80230264051809f0021005e05c8039002e145c0144017817200e40528043002e01640118ec5000e024400581b3009208dc03982f90031012604881b3000e002c00982570996198c024820480270be412b87b70cca0fa400940438012171c005804f06c2142c2748255000e016c00b882b0166042c28040178136005a005c0630086023c048800b018e3b140268067046a007c083823700aa00e2031c043008308c405c400b8012010c05c80631d52010c0478091018e08c4005815b05de3b140038091015a129436b86d907ca117403887210ec602244ca804080e301c44ca882a801719bc00580970976005414740638892018c1be87fe80c7112402284490086023c04880c709621a5417780d300c608c41ca866f04aa025c508805f0f75025e12a8715036608c4337408f817a018e02180b88097095c11b804c80871044023403b8036143c01ac0350b8e018c38a4035806a006e01c8447009600ec00d802d80ae02e200dc447005a010c04f808f0afe02ac191801b0de9023e04f82b680870244016804307ee171c03185210dee02ec07280b0807700b4288803a805b00b41188714805f00bc31486670d0d01be05680911d8a041c0378257046e024a037c1b30e5201ba01fc5e10709005e051800c800f030c003800901b2023c03a4007812e02e4223805701a605a401686490b5e0e2c00b803f1dd6001a061c0d30d7616fa060c395007102f602880b7804600e2059c82b0046005404840b1884611b2008c313002102ae1608010814f118c00840a388c2004204fc1430021026e21d801081330ebc00840958b8a0042049c01d01d501ee18a807a80bf08e411b805e80331edc28084a30d6a15744fd400580320012048c01911b5022600c8088811f006406a408d8032030a045c01911c5021600c810281030064503407f803229b203ac0190f9901ce00c89c680d70064574405f803226ca02ec0191111016600c88a880a70064494404f803223fa026c01910f1010600c87f0807b006445a403b8032024430688da806f137c03d403380321102018c3a9002100a622280448007000c02940198bce00643c880a30046091a00cc0d1009e0064053803100ba00a437d86d10362005425240318bca00c401e80f10066000c31b403380320262018c04f00f600a437d865f00ba006400480a70362010432b80fb1ec60ee200cc04f00ba0134126807b0066171c01b803b00b60064018403b8066171c02c4037807a12cc019c033087e00f428f85c5006d00ce02f804d009e00a437d86c10cea197c37c826706ca00f4008803b00d601cc01983a50902120c2ef883702663a4432d8f6b085611640c1821505860d44304867c80e701cc2ef804f018e22fa039c04f00521bec356807b00220304396403b809e01d4063887f00fe00ec069804f00ea013402e80290df61b4441982ef09022d5403987df0bce106c441407f80be221201dc04f00ba00a437d805f0da201fc040807500be00ec4428481009e031c43f80738aee0e7c026824d009e00a437d865f0df200f42c88347049e179c03980b48103013c02e80290df6017c36887570bbe287203fc2ef1066221203ac04f00521bec356807b00220304064405f809e00a437d805d009a017c0d8869880bf170c01e805f10020e0403a405f8b86016601e807307d90136004803d046217ba01ec0090f3a013c00e824709320e5409e40338b22036a017c2f300f5000e00185c50022170c0198095007a0134017837503a901360018efd006500f60018033012a3bf40e88f5b02420a2c14c80808067172410740038b9615e43458207000605aa017c5c50b8e0d7c00382cf009a063a016c09b005e00b40ca802f013600b41828097088e11bc0fe81510462023427c8df118d2016401b863d1e5e082c6af80b7011600f40198dff1dde33e2017c231005e0e6a002c8db0516017c187809b01e608c4016800507ee22a447488b5011a058445e405f80fe) (ReplayFast.packedGroup 4 0x282a5000a0e4c06c80830016001c06e80070002004c00186170eed000e00280070012167c00180010026011c1fb86ab0d6a1adc22e800d0d261f3c3e4845700f60f72006c0050d561adc35883d10742001c004859f0006011c1fb85e311ca01ec1ef826d0bd201f402888dd006e009a003c0050012002c06c80030026011c1fb88cd000e22bc46a83a107761aac2ce88cb00a202ba004c0050016036402383f7001200340078007115e21c41d0801d01960042007c005001a000c0008013008e0fdc005800f10d621ec43a87bf017e115c03d81590c2d003e002800f019600740008013002a178c3e786511115005600580dc801f0004005866507d2003c06e80050026011c1fb8014801f001406c800e801b00141c9886d01960032001c005069e000a003c0070002004c00586c3115d0056746861701de1f1a006c00507260014006823100a2036400280090002004c02383f70016020c00a85e3115e220c2ea82db0f89005600080130f9e222c11c80050026011c1fb8009001601e409688b6801b0014001c0d9073900060008003002a0e5a001c2d10442000c1198001800a003422687d3004a3a540678000801b001406c83988003001415285c9000239c4006401581b20012009c0050012036421a400f80a20312006c0050b62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26482 : (runProg 6 (evenMask 217) (s26482,get4 s26482 0) p26482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h85 h88 h94 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s26482 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4991 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5544,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2248,Z6372,Z2248,Z2248⟩,⟨Z3351,Z7548,Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5107 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1389,Z5738,Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z6694,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩,⟨⟨(R Z518 u12 12),(R Z5207 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1757,(R Z5834 u127 127),Z1757,Z1757⟩,⟨(R Z2745 u61 61),Z6866,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3866⟩,⟨⟨(R u7 Z723 7),Z5383,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1965 104),Z6072,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2964 121),(R Z7081 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5028 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5586 u127 127),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2289 u100 100),Z6438,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3415,(R Z7672 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1433 96),Z5761,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6735,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3671⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5274,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1805,(R Z5852 u127 127),Z1805,Z1805⟩,⟨Z2821,(R Z6902 u80 80),Z2821,Z2821⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z5413,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),Z6142,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7152,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4660⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5064 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1270 121),(R Z5685 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2384 126),Z6536,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,Z7773,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5165 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1577 u32 32),Z5786,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2634,(R Z6764 u80 80),Z2634,Z2634⟩,Z3735⟩,⟨⟨Z628,Z5301,Z628,Z628⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R (R Z2876 u103 103) u127 127),Z6946,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z908,Z5462,Z908,Z908⟩,⟨Z2164,Z6224,Z2164,Z2164⟩,⟨(R Z3123 u128 128),Z7249,(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R Z4912 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5084 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1337 u94 94),(R (R Z5706 u100 100) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2428,Z6614,Z2428,Z2428⟩,Z3566⟩,⟨⟨Z476,(R (R Z5184 u20 20) u84 84),Z476,Z476⟩,⟨(R u65 Z1695 65),Z5812,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z6827 u85 85),Z2674,Z2674⟩,Z3805⟩,⟨⟨Z685,(R Z5356 u100 100),Z685,Z685⟩,⟨Z1922,Z6008,Z1922,Z1922⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7015,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4368 u127 127)⟩,⟨⟨Z961,(R Z5498 u127 127),Z961,Z961⟩,⟨Z2217,(R (R Z6304 u80 80) u85 85),Z2217,Z2217⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7354,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5000 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 Z1115 88),(R Z5558 u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2256,Z6390,Z2256,Z2256⟩,⟨Z3357,(R Z7574 u85 85),Z3357,Z3357⟩⟩,⟨⟨Z267,(R (R Z5113 u20 20) u84 84),Z267,Z267⟩,⟨Z1393,Z5745,Z1393,Z1393⟩,⟨(R u121 Z2538 121),Z6712,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩,⟨⟨(R u76 Z529 76),(R Z5234 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1761 u100 100),Z5838,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2770 u85 85),Z6878,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z3883⟩,⟨⟨(R u71 Z746 71),Z5394,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1990 7),Z6090,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7100,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5038,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R (R Z5662 u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6448,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7744,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5146 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R Z5767 u127 127),Z1461,Z1461⟩,⟨Z2599,Z6741,Z2599,Z2599⟩,Z3679⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5283,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1817 u103 103),(R Z5861 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2829,Z6918,Z2829,Z2829⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5417 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),Z6168,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7157,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4714⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5070 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R (R Z5692 u100 100) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),Z6556,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z7801,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1582 96),Z5792,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2646,Z6775,Z2646,Z2646⟩,Z3754⟩,⟨⟨Z647,Z5308,Z647,Z647⟩,⟨Z1879,Z5974,Z1879,Z1879⟩,⟨(R u88 Z2911 88),Z6964,(R u88 Z2911 88),(R u88 Z2911 88)⟩,(R Z4252 u127 127)⟩,⟨⟨(R Z912 u84 84),(R Z5472 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2180,(R Z6236 u80 80),Z2180,Z2180⟩,⟨(R u126 Z3197 126),Z7274,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1346,(R Z5716 u127 127),Z1346,Z1346⟩,⟨(R (R Z2451 u103 103) u127 127),Z6624,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3572⟩,⟨⟨(R u76 Z480 76),(R (R Z5188 u20 20) u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1703 65),(R Z5816 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,Z6845,Z2683,Z2683⟩,Z3823⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5363,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6022,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7055,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4408⟩,⟨⟨(R Z968 u84 84),Z5506,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2233,(R Z6320 u80 80),Z2233,Z2233⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7445 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z5565 u127 127),Z1129,Z1129⟩,⟨Z2271,(R Z6404 u85 85),Z2271,Z2271⟩,⟨Z3376,Z7610,Z3376,Z3376⟩⟩,⟨⟨Z291,(R (R (R Z5129 u20 20) u84 84) u100 100),Z291,Z291⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z5750,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R u121 Z2547 121),(R Z6716 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨(R u76 Z575 76),(R Z5255 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1765,(R Z5842 u127 127),Z1765,Z1765⟩,⟨(R u126 Z2806 126),(R Z6889 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4068⟩,⟨⟨(R Z754 u80 80),Z5398,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u7 Z1996 7),Z6104,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z7133,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4630⟩⟩,⟨⟨⟨Z35,(R Z5046 u127 127),Z35,Z35⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5670 u100 100),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2334,(R Z6464 u85 85),Z2334,Z2334⟩,⟨Z3445,Z7750,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5151 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1485,Z5771,Z1485,Z1485⟩,⟨Z2610,Z6746,Z2610,Z2610⟩,Z3712⟩,⟨⟨Z606,Z5290,Z606,Z606⟩,⟨Z1826,(R Z5868 u127 127),Z1826,Z1826⟩,⟨Z2840,Z6923,Z2840,Z2840⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z864,Z5428,Z864,Z864⟩,⟨(R u121 Z2123 121),Z6184,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3088 64),Z7168,(R u64 Z3088 64),(R u64 Z3088 64)⟩,Z4724⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1302,(R Z5698 u100 100),Z1302,Z1302⟩,⟨Z2401,Z6572,Z2401,Z2401⟩,⟨Z3521,Z7817,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5175 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5796,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2662,Z6808,Z2662,Z2662⟩,Z3776⟩,⟨⟨Z652,(R Z5312 u127 127),Z652,Z652⟩,⟨Z1894,(R Z5984 u85 85),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2920 88) 104),Z6993,(R u104 (R u88 Z2920 88) 104),(R u104 (R u88 Z2920 88) 104)⟩,Z4316⟩,⟨⟨(R Z916 u84 84),Z5481,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨(R u126 Z3207 126),(R (R Z7295 u80 80) u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4930⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5095 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1363,Z5725,Z1363,Z1363⟩,⟨(R u64 Z2460 64),Z6640,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3585⟩,⟨⟨Z485,(R (R (R Z5192 u20 20) u84 84) u127 127),Z485,Z485⟩,⟨Z1713,Z5821,Z1713,Z1713⟩,⟨Z2703,Z6856,Z2703,Z2703⟩,Z3837⟩,⟨⟨Z705,Z5371,Z705,Z705⟩,⟨(R u104 Z1951 104),Z6036,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2956 121),Z7061,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4478 u100 100)⟩,⟨⟨Z1032,(R Z5525 u100 100),Z1032,Z1032⟩,⟨Z2239,(R Z6340 u80 80),Z2239,Z2239⟩,⟨Z3320,(R Z7466 u80 80),Z3320,Z3320⟩,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5019,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),Z5578,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2278 76),Z6420,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3386,Z7632,Z3386,Z3386⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5754,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,Z3663⟩,⟨⟨(R u76 Z586 76),Z5262,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1788,Z5848,Z1788,Z1788⟩,⟨(R u126 Z2813 126),Z6898,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4104⟩,⟨⟨(R Z782 u32 32),(R Z5402 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z6120,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u57 Z3031 57),Z7148,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5054,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1242 57),(R Z5678 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,(R Z6480 u85 85),Z2346,Z2346⟩,⟨Z3458,Z7757,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5158 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1499 u85 85),(R Z5778 u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2619,Z6756,Z2619,Z2619⟩,Z3721⟩,⟨⟨Z620,Z5295,Z620,Z620⟩,⟨Z1833,(R Z5872 u127 127),Z1833,Z1833⟩,⟨Z2864,(R (R Z6934 u80 80) u85 85),Z2864,Z2864⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R Z888 u20 20),(R Z5452 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6204,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3117,Z7174,Z3117,Z3117⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5080 u20 20) u84 84),Z88,Z88⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5702 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2412,Z6592,Z2412,Z2412⟩,⟨Z3531,Z7832,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5180 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1672 1),Z5800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z6816,Z2666,Z2666⟩,Z3783⟩,⟨⟨Z663,(R Z5326 u127 127),Z663,Z663⟩,⟨Z1905,Z5998,Z1905,Z1905⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4356⟩,⟨⟨(R Z941 u20 20),Z5490,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u64 Z3221 64),Z7307,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5100 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1379,Z5734,Z1379,Z1379⟩,⟨(R u104 Z2491 104),Z6652,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3594⟩,⟨⟨Z509,Z5201,Z509,Z509⟩,⟨Z1729,Z5829,Z1729,Z1729⟩,⟨(R (R Z2718 u84 84) u100 100),Z6861,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3858⟩,⟨⟨(R u7 Z716 7),Z5378,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1960,Z6052,Z1960,Z1960⟩,⟨(R u121 Z2960 121),(R Z7072 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4514⟩,⟨⟨Z1047,Z5532,Z1047,Z1047⟩,⟨Z2243,Z6362,Z2243,Z2243⟩,⟨Z3324,Z7537,Z3324,Z3324⟩,Z4975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4994 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5550 u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2250,Z6374,Z2250,Z2250⟩,⟨Z3352,Z7554,Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5108 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1390,Z5739,Z1390,Z1390⟩,⟨(R u57 Z2515 57),Z6700,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3611⟩,⟨⟨Z519,Z5215,Z519,Z519⟩,⟨Z1758,Z5835,Z1758,Z1758⟩,⟨Z2766,Z6867,Z2766,Z2766⟩,Z3868⟩,⟨⟨(R u7 Z725 7),Z5388,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1966 104),Z6074,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7087,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5032,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5656 u100 100),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨Z3422,(R Z7683 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5138 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u76 Z1436 76),Z5764,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6738,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3674⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5275,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5858,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2825,Z6903,Z2825,Z2825⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5414 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2089 57),Z6144,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z7154,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5065 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1271 121),(R (R Z5686 u100 100) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),Z6542,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,Z7792,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5168 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u32 32),(R Z5787 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2637,Z6765,Z2637,Z2637⟩,Z3737⟩,⟨⟨Z635,(R Z5302 u127 127),Z635,Z635⟩,⟨Z1873,Z5964,Z1873,Z1873⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6947 u85 85),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z909,(R Z5463 u127 127),Z909,Z909⟩,⟨Z2171,Z6228,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7265,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5086 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1339 u94 94),(R (R Z5707 u100 100) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2431,Z6616,Z2431,Z2431⟩,Z3568⟩,⟨⟨(R u76 Z477 76),(R (R Z5185 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1698 65),(R Z5813 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z6840,Z2677,Z2677⟩,Z3806⟩,⟨⟨Z687,(R Z5357 u100 100),Z687,Z687⟩,⟨(R Z1923 u103 103),Z6014,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2949 121),Z7037,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4392⟩,⟨⟨(R Z964 u84 84),Z5499,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2220,(R Z6312 u80 80),Z2220,Z2220⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7375,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5001 u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1118 88),Z5561,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2259,Z6392,Z2259,Z2259⟩,⟨Z3372,Z7589,Z3372,Z3372⟩⟩,⟨⟨Z268,(R (R (R Z5114 u20 20) u84 84) u127 127),Z268,Z268⟩,⟨Z1394,(R Z5746 u127 127),Z1394,Z1394⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨Z538,(R Z5247 u100 100),Z538,Z538⟩,⟨(R Z1762 u100 100),Z5839,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2771 u85 85),Z6879,(R Z2771 u85 85),(R Z2771 u85 85)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5395,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1992 7),Z6092,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z7105,Z3018,Z3018⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z5663 u100 100),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6456 u85 85),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,Z7745,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5768,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2602,Z6742,Z2602,Z2602⟩,Z3707⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5284 u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1820,(R Z5862 u127 127),Z1820,Z1820⟩,⟨Z2830,Z6919,Z2830,Z2830⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5423,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),Z6172,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7160,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5071 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),(R Z5694 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),Z6560,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z7806,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5172 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1585 96),Z5793,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2658,(R Z6780 u80 80),Z2658,Z2658⟩,Z3756⟩,⟨⟨Z649,(R Z5309 u127 127),Z649,Z649⟩,⟨Z1885,Z5976,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2914 88) 104),Z6968,(R u104 (R u88 Z2914 88) 104),(R u104 (R u88 Z2914 88) 104)⟩,Z4288⟩,⟨⟨(R Z913 u84 84),Z5473,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2183,Z6244,Z2183,Z2183⟩,⟨(R u126 Z3198 126),Z7275,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4918 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5092 u20 20) u84 84),Z141,Z141⟩,⟨Z1347,Z5719,Z1347,Z1347⟩,⟨(R (R Z2452 u103 103) u127 127),Z6628,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3581⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1704 65),Z5817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2693,Z6846,Z2693,Z2693⟩,Z3824⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5366,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6024,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z7056 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4420 u127 127)⟩,⟨⟨Z969,(R Z5507 u127 127),Z969,Z969⟩,⟨Z2236,(R Z6322 u80 80),Z2236,Z2236⟩,⟨Z3317,(R Z7446 u80 80),Z3317,Z3317⟩,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5010,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),Z5570,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2272 76),Z6412,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3382,Z7615,Z3382,Z3382⟩⟩,⟨⟨Z292,(R (R (R Z5130 u20 20) u84 84) u100 100),Z292,Z292⟩,⟨(R u96 Z1421 96),(R Z5751 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2548 121),Z6718,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨(R u76 Z576 76),(R Z5256 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1770,Z5845,Z1770,Z1770⟩,⟨(R u126 Z2807 126),Z6891,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4092⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5399,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u7 Z1997 7),Z6106,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z7138,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5047,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z5671 u100 100) u127 127),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2342,(R Z6466 u85 85),Z2342,Z2342⟩,⟨Z3446,Z7751,Z3446,Z3446⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z5154 u20 20) u84 84),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5772,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2611,Z6748,Z2611,Z2611⟩,Z3713⟩,⟨⟨Z609,(R Z5291 u127 127),Z609,Z609⟩,⟨Z1827,Z5869,Z1827,Z1827⟩,⟨Z2848,Z6925,Z2848,Z2848⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨Z882,Z5429,Z882,Z882⟩,⟨(R u121 Z2125 121),(R Z6188 u85 85),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3089 64),Z7170,(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5077 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5699 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2402,Z6576,Z2402,Z2402⟩,⟨Z3522,Z7821,Z3522,Z3522⟩⟩,⟨⟨Z440,(R (R Z5176 u20 20) u84 84),Z440,Z440⟩,⟨Z1659,Z5797,Z1659,Z1659⟩,⟨Z2663,Z6811,Z2663,Z2663⟩,Z3778⟩,⟨⟨Z653,(R Z5315 u100 100),Z653,Z653⟩,⟨Z1895,Z5990,Z1895,Z1895⟩,⟨(R u104 (R u88 Z2923 88) 104),Z7000,(R u104 (R u88 Z2923 88) 104),(R u104 (R u88 Z2923 88) 104)⟩,Z4330⟩,⟨⟨Z917,Z5484,Z917,Z917⟩,⟨Z2188,Z6264,Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7297 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4931⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5096 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1364,Z5730,Z1364,Z1364⟩,⟨(R u64 Z2464 64),Z6644,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3589⟩,⟨⟨Z486,(R Z5196 u100 100),Z486,Z486⟩,⟨Z1723,(R Z5822 u127 127),Z1723,Z1723⟩,⟨(R (R Z2715 u84 84) u100 100),Z6857,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3840⟩,⟨⟨(R u7 Z707 7),(R Z5372 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1952 104),Z6038,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2957 121),Z7065,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4486 u100 100)⟩,⟨⟨Z1038,(R Z5527 u100 100),Z1038,Z1038⟩,⟨Z2240,(R Z6348 u80 80),Z2240,Z2240⟩,⟨Z3321,(R Z7470 u80 80),Z3321,Z3321⟩,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5020 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),(R Z5580 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2281 76),Z6424,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3388,(R Z7650 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5134 u20 20) u84 84) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u96 Z1427 96),Z5757,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2563,Z6732,Z2563,Z2563⟩,Z3665⟩,⟨⟨(R u76 Z587 76),Z5263,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1789,(R Z5849 u127 127),Z1789,Z1789⟩,⟨(R u126 Z2815 126),Z6899,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4108⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5403,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R Z6124 u85 85),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨(R u57 Z3032 57),Z7149,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5055 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),(R (R Z5679 u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),(R Z6484 u85 85),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,Z7764,Z3469,Z3469⟩⟩,⟨⟨Z387,(R (R Z5162 u20 20) u84 84),Z387,Z387⟩,⟨Z1553,(R Z5782 u127 127),Z1553,Z1553⟩,⟨Z2620,Z6757,Z2620,Z2620⟩,Z3722⟩,⟨⟨Z621,Z5296,Z621,Z621⟩,⟨Z1834,Z5956,Z1834,Z1834⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6936 u80 80),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z895,(R (R Z5453 u100 100) u127 127),Z895,Z895⟩,⟨(R (R Z2159 u46 46) u58 58),Z6206,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3118 u128 128),Z7181,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5081 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,(R Z5703 u100 100),Z1322,Z1322⟩,⟨Z2413,Z6600,Z2413,Z2413⟩,⟨Z3534,Z7838,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5181 u20 20) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u65 Z1689 65),(R Z5801 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z6819 u85 85),Z2667,Z2667⟩,Z3786⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5339 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1919 u103 103),Z6000,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2945 57),Z7010,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4362⟩,⟨⟨(R Z942 u20 20),Z5491,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,⟨Z3231,Z7311,Z3231,Z3231⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1384,Z5735,Z1384,Z1384⟩,⟨(R (R Z2503 u80 80) u128 128),Z6660,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3595⟩,⟨⟨(R Z514 u12 12),Z5202,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1744,(R Z5831 u127 127),Z1744,Z1744⟩,⟨Z2735,Z6862,Z2735,Z2735⟩,Z3859⟩,⟨⟨(R u7 Z719 7),Z5379,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1961 104),(R Z6056 u85 85),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2961 121),(R Z7073 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4530⟩,⟨⟨Z1049,Z5534,Z1049,Z1049⟩,⟨Z2244,Z6364,Z2244,Z2244⟩,⟨Z3325,Z7540,Z3325,Z3325⟩,Z4976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4995 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5555,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2253,Z6376,Z2253,Z2253⟩,⟨Z3353,Z7562,Z3353,Z3353⟩⟩,⟨⟨Z247,(R (R Z5111 u20 20) u84 84),Z247,Z247⟩,⟨Z1391,Z5741,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u76 Z525 76),Z5220,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1759 u100 100),(R Z5836 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2767 u85 85),Z6868,(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),(R Z5389 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1968,Z6076,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7092,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5035 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),(R Z5658 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z6442,Z2310,Z2310⟩,⟨Z3424,(R Z7687 u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5142 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5765,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6739,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5276 u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5859 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2826,Z6909,Z2826,Z2826⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z5415,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z7155,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5066 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),(R Z5688 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),Z6544,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5169 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1580 96),(R Z5788 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2643,Z6766,Z2643,Z2643⟩,Z3738⟩,⟨⟨Z644,Z5305,Z644,Z644⟩,⟨Z1874,Z5968,Z1874,Z1874⟩,⟨Z2878,Z6951,Z2878,Z2878⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨Z910,Z5466,Z910,Z910⟩,⟨Z2173,Z6232,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7269,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1340 u94 94),Z5710,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2434,Z6620,Z2434,Z2434⟩,Z3569⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u65 Z1700 65),Z5814,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z6841,Z2678,Z2678⟩,Z3808⟩,⟨⟨Z696,(R Z5361 u100 100),Z696,Z696⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z7045,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4404⟩,⟨⟨(R Z966 u84 84),(R Z5502 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2222,(R Z6316 u80 80),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7404 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5003,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,Z5562,Z1121,Z1121⟩,⟨(R Z2265 u12 12),Z6394,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3373,Z7590,Z3373,Z3373⟩⟩,⟨⟨Z269,(R (R (R Z5127 u20 20) u84 84) u100 100),Z269,Z269⟩,⟨Z1398,Z5748,Z1398,Z1398⟩,⟨(R u121 Z2542 121),Z6714,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨Z545,(R Z5252 u100 100),Z545,Z545⟩,⟨Z1763,Z5840,Z1763,Z1763⟩,⟨(R u126 Z2800 126),Z6880,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5396 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1993 7),Z6094,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z7110 u85 85),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5041 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1212 88),(R Z5665 u100 100),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2325,(R Z6460 u85 85),Z2325,Z2325⟩,⟨Z3441,Z7746,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5148 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5769,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2607,Z6744,Z2607,Z2607⟩,Z3708⟩,⟨⟨Z599,Z5285,Z599,Z599⟩,⟨Z1821,Z5864,Z1821,Z1821⟩,⟨Z2836,(R Z6920 u85 85),Z2836,Z2836⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5426,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2119 121),(R Z6176 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7161,Z3071,Z3071⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,(R Z5696 u100 100),Z1288,Z1288⟩,⟨(R u126 Z2394 126),Z6562,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5173 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1605 u127 127),Z5794,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2660,(R Z6783 u80 80),Z2660,Z2660⟩,Z3763⟩,⟨⟨Z650,Z5310,Z650,Z650⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R u104 Z2916 104),Z6969,(R u104 Z2916 104),(R u104 Z2916 104)⟩,Z4308⟩,⟨⟨(R Z914 u84 84),Z5474,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2185,(R Z6248 u85 85),Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z7276,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5093 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1349,Z5723,Z1349,Z1349⟩,⟨(R (R Z2453 u103 103) u127 127),Z6632,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3582⟩,⟨⟨(R u76 Z482 76),(R (R Z5190 u20 20) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1706,Z5819,Z1706,Z1706⟩,⟨Z2694,Z6847,Z2694,Z2694⟩,Z3830⟩,⟨⟨(R Z703 u94 94),Z5367,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6028,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z7058,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4470 u100 100)⟩,⟨⟨Z1025,(R Z5508 u127 127),Z1025,Z1025⟩,⟨Z2237,(R Z6324 u80 80),Z2237,Z2237⟩,⟨Z3318,(R Z7454 u80 80),Z3318,Z3318⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5011 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),(R Z5571 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2274,Z6416,Z2274,Z2274⟩,⟨Z3384,Z7621,Z3384,Z3384⟩⟩,⟨⟨Z293,(R (R (R Z5131 u20 20) u84 84) u100 100),Z293,Z293⟩,⟨(R u76 Z1423 76),(R Z5752 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2550 121),Z6721,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3656⟩,⟨⟨(R u76 Z580 76),(R (R Z5257 u100 100) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1773,(R Z5846 u127 127),Z1773,Z1773⟩,⟨(R u126 Z2809 126),Z6892,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4098⟩,⟨⟨(R Z780 u12 12),Z5400,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z2070 104),Z6108,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3029 57),Z7145,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5052,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,(R Z5673 u100 100),Z1235,Z1235⟩,⟨Z2344,(R Z6468 u85 85),Z2344,Z2344⟩,⟨Z3455,Z7752,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5155 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5773 u127 127),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2612,(R Z6749 u80 80),Z2612,Z2612⟩,Z3715⟩,⟨⟨Z615,Z5293,Z615,Z615⟩,⟨Z1828,(R Z5870 u127 127),Z1828,Z1828⟩,⟨Z2852,(R Z6932 u80 80),Z2852,Z2852⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5430 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),Z7172,(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4728 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5078 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5700 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2404,Z6580,Z2404,Z2404⟩,⟨Z3524,Z7827,Z3524,Z3524⟩⟩,⟨⟨Z459,(R (R (R Z5177 u20 20) u84 84) u127 127),Z459,Z459⟩,⟨(R u1 Z1663 1),Z5798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,Z6812,Z2664,Z2664⟩,Z3780⟩,⟨⟨Z654,Z5320,Z654,Z654⟩,⟨Z1897,Z5992,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7006,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4342⟩,⟨⟨(R Z938 u20 20),(R Z5487 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨(R u64 Z3219 64),(R Z7298 u80 80),(R u64 Z3219 64),(R u64 Z3219 64)⟩,Z4932⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5097 u20 20) u84 84),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1372,(R Z5731 u127 127),Z1372,Z1372⟩,⟨(R u104 Z2482 104),Z6646,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3591⟩,⟨⟨Z491,Z5197,Z491,Z491⟩,⟨Z1724,(R Z5827 u127 127),Z1724,Z1724⟩,⟨(R (R Z2716 u84 84) u100 100),Z6859,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3841⟩,⟨⟨(R u7 Z710 7),Z5375,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1954 104),Z6040,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2958 121),Z7067,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4490 u100 100)⟩,⟨⟨Z1044,(R Z5530 u100 100),Z1044,Z1044⟩,⟨Z2241,Z6352,Z2241,Z2241⟩,⟨Z3322,(R Z7472 u80 80),Z3322,Z3322⟩,(R Z4967 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5022,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),(R Z5583 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2284 76),Z6428,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3390,(R Z7665 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z5135 u20 20) u84 84) u100 100),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u76 Z1430 76),Z5759,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2576,(R Z6733 u80 80),Z2576,Z2576⟩,Z3666⟩,⟨⟨(R u76 Z588 76),(R Z5267 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1790,Z5850,Z1790,Z1790⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4116⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5406,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z6136,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R u57 Z3033 57),Z7150,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4650⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5056 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1265 121),(R Z5683 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),(R Z6486 u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,Z7765,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5163 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,Z5784,Z1566,Z1566⟩,⟨Z2623,Z6760,Z2623,Z2623⟩,Z3727⟩,⟨⟨Z623,(R Z5297 u127 127),Z623,Z623⟩,⟨Z1838,Z5958,Z1838,Z1838⟩,⟨(R Z2874 u103 103),(R Z6937 u80 80),(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨Z897,Z5457,Z897,Z897⟩,⟨(R (R Z2161 u46 46) u58 58),Z6208,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3119 u128 128),(R Z7194 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5082 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1328,(R (R Z5704 u100 100) u127 127),Z1328,Z1328⟩,⟨Z2425,Z6602,Z2425,Z2425⟩,⟨Z3563,Z7851,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1692 65),(R Z5806 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z6821 u85 85),Z2668,Z2668⟩,Z3789⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5352 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1920 u103 103),Z6002,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u57 Z2946 57),Z7013,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4364⟩,⟨⟨Z943,Z5492,Z943,Z943⟩,⟨Z2210,(R Z6296 u80 80),Z2210,Z2210⟩,⟨(R Z3237 u61 61),Z7324,(R Z3237 u61 61),(R Z3237 u61 61)⟩,Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1386,Z5736,Z1386,Z1386⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,Z3608⟩,⟨⟨(R Z515 u12 12),Z5203,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1746,Z5832,Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z6863,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3861⟩,⟨⟨(R u7 Z720 7),Z5380,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1962 104),Z6064,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2962 121),(R Z7075 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4554⟩,⟨⟨Z1076,Z5538,Z1076,Z1076⟩,⟨Z2245,Z6368,Z2245,Z2245⟩,⟨Z3326,Z7543,Z3326,Z3326⟩,Z4977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4998 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1114 88),Z5557,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2254,Z6380,Z2254,Z2254⟩,⟨Z3355,Z7563,Z3355,Z3355⟩⟩,⟨⟨Z259,(R (R Z5112 u20 20) u84 84),Z259,Z259⟩,⟨Z1392,(R Z5742 u127 127),Z1392,Z1392⟩,⟨(R u121 Z2535 121),Z6710,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u76 Z526 76),(R Z5221 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1760 u100 100),(R Z5837 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2769 u85 85),Z6872,(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z3881⟩,⟨⟨(R u71 Z745 71),Z5390,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7099,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5036,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),(R Z5661 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6444,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z7741,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5145 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,Z5766,Z1447,Z1447⟩,⟨Z2598,Z6740,Z2598,Z2598⟩,Z3677⟩,⟨⟨(R u76 Z596 76),Z5279,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5860,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2827,Z6910,Z2827,Z2827⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5416 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2112 121),Z6160,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z7156,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5068 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),(R Z5691 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),Z6548,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z7800,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5170 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1581 96),Z5789,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2645,(R Z6767 u85 85),Z2645,Z2645⟩,Z3739⟩,⟨⟨Z646,(R Z5306 u127 127),Z646,Z646⟩,⟨Z1876,(R Z5972 u80 80),Z1876,Z1876⟩,⟨(R u104 Z2910 104),Z6963,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z911 u84 84),Z5471,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2177,(R Z6234 u80 80),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7270,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5088 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,Z5715,Z1341,Z1341⟩,⟨(R (R Z2448 u103 103) u127 127),Z6622,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3570⟩,⟨⟨(R u76 Z479 76),(R (R Z5187 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1701 65),(R Z5815 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6844,Z2680,Z2680⟩,Z3809⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5362 u100 100) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R u121 Z2951 121),Z7051,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4406⟩,⟨⟨(R Z967 u84 84),(R Z5505 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2223,(R Z6318 u80 80),Z2223,Z2223⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7416 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5005,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5563,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2269,Z6400,Z2269,Z2269⟩,⟨Z3375,Z7609,Z3375,Z3375⟩⟩,⟨⟨Z270,(R (R (R Z5128 u20 20) u84 84) u100 100),Z270,Z270⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z5749 u127 127),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u121 Z2544 121),Z6715,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3647⟩,⟨⟨(R u76 Z574 76),(R Z5253 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1764 u100 100),Z5841,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2803 126),Z6883,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4056⟩,⟨⟨(R u71 Z751 71),Z5397,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1995 7),Z6100,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7116 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5045,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5668 u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2330,(R Z6462 u85 85),Z2330,Z2330⟩,⟨Z3443,Z7747,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5150 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5770,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2608,Z6745,Z2608,Z2608⟩,Z3710⟩,⟨⟨Z605,Z5287,Z605,Z605⟩,⟨Z1822,Z5866,Z1822,Z1822⟩,⟨Z2839,Z6922,Z2839,Z2839⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z5427,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2121 121),Z6180,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3077 64),Z7167,(R u64 Z3077 64),(R u64 Z3077 64)⟩,Z4722⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5073 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1296,(R (R Z5697 u100 100) u127 127),Z1296,Z1296⟩,⟨Z2396,Z6568,Z2396,Z2396⟩,⟨Z3519,Z7813,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5174 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z5795 u127 127),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2661,(R Z6786 u80 80),Z2661,Z2661⟩,Z3775⟩,⟨⟨Z651,(R Z5311 u127 127),Z651,Z651⟩,⟨Z1893,(R Z5982 u85 85),Z1893,Z1893⟩,⟨(R u88 Z2917 88),(R Z6974 u85 85),(R u88 Z2917 88),(R u88 Z2917 88)⟩,Z4313⟩,⟨⟨Z915,Z5479,Z915,Z915⟩,⟨Z2186,Z6256,Z2186,Z2186⟩,⟨(R u126 Z3205 126),(R Z7294 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5094 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1358,(R Z5724 u127 127),Z1358,Z1358⟩,⟨Z2454,Z6638,Z2454,Z2454⟩,Z3583⟩,⟨⟨Z483,(R (R (R Z5191 u20 20) u84 84) u127 127),Z483,Z483⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,⟨Z2697,Z6849,Z2697,Z2697⟩,Z3833⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5368,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6032,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4474 u100 100)⟩,⟨⟨Z1027,(R Z5524 u100 100),Z1027,Z1027⟩,⟨Z2238,(R Z6328 u80 80),Z2238,Z2238⟩,⟨Z3319,(R Z7461 u80 80),Z3319,Z3319⟩,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5014,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),Z5577,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2275 76),Z6418,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3385,Z7628,Z3385,Z3385⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1424,Z5753,Z1424,Z1424⟩,⟨(R u121 Z2551 121),Z6724,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩,⟨⟨(R u76 Z581 76),Z5261,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1787,Z5847,Z1787,Z1787⟩,⟨(R u126 Z2812 126),Z6894,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4102⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5401,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6112 u80 80),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3030 57),Z7146,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4636⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5053 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),(R Z5676 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,(R Z6472 u85 85),Z2345,Z2345⟩,⟨Z3456,Z7753,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5777,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2613,Z6754,Z2613,Z2613⟩,Z3716⟩,⟨⟨Z618,Z5294,Z618,Z618⟩,⟨Z1832,(R Z5871 u127 127),Z1832,Z1832⟩,⟨Z2858,(R Z6933 u80 80),Z2858,Z2858⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R Z5443 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2136,Z6202,Z2136,Z2136⟩,⟨Z3105,(R Z7173 u80 80),Z3105,Z3105⟩,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5079 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5701 u100 100) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2407,Z6588,Z2407,Z2407⟩,⟨Z3530,Z7828,Z3530,Z3530⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5178 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1666 1),Z5799,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6815,Z2665,Z2665⟩,Z3782⟩,⟨⟨Z657,Z5325,Z657,Z657⟩,⟨Z1903,Z5996,Z1903,Z1903⟩,⟨(R u57 Z2940 57),Z7007,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4344⟩,⟨⟨(R Z940 u20 20),Z5488,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2196,Z6272,Z2196,Z2196⟩,⟨(R u64 Z3220 64),(R Z7300 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4933⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5099 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1378,Z5732,Z1378,Z1378⟩,⟨(R u104 Z2485 104),Z6648,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3593⟩,⟨⟨Z493,Z5198,Z493,Z493⟩,⟨Z1726,Z5828,Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u100 100),Z6860,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3854⟩,⟨⟨(R u7 Z714 7),Z5376,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1957,(R Z6044 u80 80),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R (R Z7070 u80 80) u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z1046,(R (R Z5531 u100 100) u127 127),Z1046,Z1046⟩,⟨Z2242,(R Z6356 u85 85),Z2242,Z2242⟩,⟨Z3323,(R Z7484 u80 80),Z3323,Z3323⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5027,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5584,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u76 Z2287 76),Z6436,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3413,(R Z7671 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z298,(R (R (R Z5136 u20 20) u84 84) u100 100),Z298,Z298⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5760 u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6734,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3668⟩,⟨⟨(R u76 Z592 76),Z5270,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1791,(R Z5851 u127 127),Z1791,Z1791⟩,⟨(R u126 Z2818 126),Z6901,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4120 u127 127)⟩,⟨⟨Z811,(R Z5407 u127 127),Z811,Z811⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z7151,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4654⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1268 121),(R Z5684 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2382 126),(R Z6492 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,Z7768,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u32 32),(R Z5785 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2632,Z6762,Z2632,Z2632⟩,Z3733⟩,⟨⟨Z625,Z5298,Z625,Z625⟩,⟨(R Z1839 u40 40),Z5960,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z6939 u80 80),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨Z899,Z5458,Z899,Z899⟩,⟨(R (R Z2162 u46 46) u58 58),Z6212,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7195 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5083 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1336 u94 94),(R Z5705 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2427,Z6604,Z2427,Z2427⟩,Z3564⟩,⟨⟨Z472,(R (R Z5183 u20 20) u84 84),Z472,Z472⟩,⟨(R u65 Z1694 65),(R Z5810 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z6822 u85 85),Z2669,Z2669⟩,Z3801⟩,⟨⟨Z683,(R Z5353 u100 100),Z683,Z683⟩,⟨(R Z1921 u103 103),Z6004,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u57 Z2947 57),Z7014,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4366 u127 127)⟩,⟨⟨Z958,(R Z5493 u127 127),Z958,Z958⟩,⟨Z2213,(R Z6300 u80 80),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7325,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4945⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5106 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1388,(R Z5737 u127 127),Z1388,Z1388⟩,⟨(R u57 Z2509 57),Z6672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩,⟨⟨(R Z517 u12 12),Z5206,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1755,Z5833,Z1755,Z1755⟩,⟨(R (R Z2744 u54 54) u61 61),Z6865,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3864⟩,⟨⟨(R u7 Z722 7),(R Z5381 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1963 104),Z6068,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2963 121),(R Z7079 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4566⟩,⟨⟨Z1082,(R Z5541 u127 127),Z1082,Z1082⟩,⟨Z2247,Z6370,Z2247,Z2247⟩,⟨Z3341,Z7544,Z3341,Z3341⟩,(R Z4978 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26482 ok26482)
