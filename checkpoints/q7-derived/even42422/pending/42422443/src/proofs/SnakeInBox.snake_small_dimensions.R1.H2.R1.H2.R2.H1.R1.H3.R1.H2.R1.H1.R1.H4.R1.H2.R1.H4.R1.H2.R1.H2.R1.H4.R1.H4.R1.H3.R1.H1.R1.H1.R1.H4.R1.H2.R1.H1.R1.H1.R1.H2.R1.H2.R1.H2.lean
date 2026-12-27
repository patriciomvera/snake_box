import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s20596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080987068756918336) (lf 57349) (lf 57349)) (node (lf 15906250925) (lf 720654011073822734) (lf 15906250925) (lf 15906250925)) (lf 1117015867118911640) (lf 70927023841377)) (node (node (lf 9887652997285959254020) (lf 1112511163147206668) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93696104730989123072213014) (lf 8191147086930162090010) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010313249) (lf 3359031)) (node (node (lf 12416458905) (lf 120958292295760) (lf 12416458905) (lf 12416458905)) (node (lf 4228243487) (lf 1153052355081388112) (lf 4228243487) (lf 4228243487)) (lf 1639370194860933164) (lf 3187075)) (node (node (lf 53330676293663) (lf 8781650052977196253192) (lf 53330676293663) (lf 53330676293663)) (lf 1810637) (lf 16443416757) (lf 8486258962213521129496))) (node (node (node (lf 1335429) (lf 1117024664419237990) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 990869989521752078) (lf 16040468655) (lf 16040468655)) (lf 9224371956933029675162) (lf 141303956250849)) (node (node (lf 113811198713999) (lf 1112518859862933518) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362543157) (lf 87966299504672) (lf 4362543157) (lf 4362543157)) (lf 15369789603) (lf 3195211)) (node (node (lf 981886983952629915) (lf 630578719320277000) (lf 981886983952629915) (lf 981886983952629915)) (lf 70922862469153) (lf 140203907735759) (lf 16107307075)) (node (node (lf 8265006124671624773776) (lf 9395896332) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7449731087) (lf 8523849851) (lf 8486529180390187106332))) (node (node (node (lf 2617368583) (lf 806241099449761800) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622121) (lf 10738073632) (lf 35737416622121) (lf 35737416622121)) (lf 9298167940976811278492) (lf 3244301)) (node (node (lf 97317584773257) (lf 15972810803) (lf 97317584773257) (lf 97317584773257)) (node (lf 1531963) (lf 990888681219342384) (lf 1531963) (lf 1531963)) (lf 135255434215590) (lf 3195229)) (node (node (lf 14832378013) (lf 87970057289736) (lf 14832378013) (lf 14832378013)) (lf 581699) (lf 140753663541424) (lf 1008892088102420508)) (node (node (lf 15503515783) (lf 8707655913298387664908) (lf 15503515783) (lf 15503515783)) (lf 1744981) (lf 68727329366109) (lf 1080966176425066536))) (node (node (node (lf 9740205152083657170950) (lf 806229005090111500) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8855301943827497320616) (lf 15972810822) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 140202699514015) (lf 3359007)) (node (node (lf 10671546515) (lf 1062947929088426016) (lf 10671546515) (lf 10671546515)) (node (lf 16980123829) (lf 1062970465587003462) (lf 16980123829) (lf 16980123829)) (lf 1925227) (lf 3195245)) (node (node (lf 105014166282383) (lf 8781370829800298774536) (lf 105014166282383) (lf 105014166282383)) (lf 44535120453641) (lf 1859763) (lf 837765197866680366)) (node (node (lf 828759099802173576) (lf 9445723834631716569100) (lf 828759099802173576) (lf 828759099802173576)) (lf 15101255881) (lf 69827243663455) (lf 9371954888128416448552)))) (node (node (node (node (lf 548869) (lf 8486511190180933402696) (lf 548869) (lf 548869)) (node (lf 11879686285) (lf 9445453619753585475598) (lf 11879686285) (lf 11879686285)) (lf 8255152219) (lf 70927023611969)) (node (node (lf 918828892453732493) (lf 1071933685114978316) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515671) (lf 999883785980395546) (lf 1515671) (lf 1515671)) (lf 141302345490653) (lf 3391803)) (node (node (lf 32437673631771) (lf 130853897093200) (lf 32437673631771) (lf 32437673631771)) (lf 12953575599) (lf 132507057823917) (lf 3416479)) (node (node (lf 53330676293657) (lf 78074720927756) (lf 53330676293657) (lf 53330676293657)) (lf 14832738445) (lf 974935) (lf 1080973871932833816))) (node (node (node (lf 89070240841860) (lf 135799081689100) (lf 89070240841860) (lf 89070240841860)) (node (lf 131404458762415) (lf 8781641049076476379150) (lf 131404458762415) (lf 131404458762415)) (lf 53332555767837) (lf 9482770506746634698944)) (node (node (lf 927837190414786694) (lf 16577151002) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4362543129) (lf 1071944679626948640) (lf 4362543129) (lf 4362543129)) (lf 7852630117) (lf 3178833)) (node (node (lf 18143888236557) (lf 8707493781512778776584) (lf 18143888236557) (lf 18143888236557)) (lf 12953575585) (lf 9372026984762366017710) (lf 864774701003046936)) (node (node (lf 1368227) (lf 140746884644876) (lf 1368227) (lf 1368227)) (lf 130856783569038) (lf 17114833147) (lf 1135039057962696732))) (node (node (node (lf 9597689991) (lf 135798813409288) (lf 9597689991) (lf 9597689991)) (node (lf 97318524526761) (lf 130852622024736) (lf 97318524526761) (lf 97318524526761)) (lf 69825498701911) (lf 3162383)) (node (node (lf 792721505079378056) (lf 84667093377050) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12819325083) (lf 990888681219424304) (lf 12819325083) (lf 12819325083)) (lf 6913040425) (lf 3162463)) (node (node (lf 18144022454287) (lf 120955406614536) (lf 18144022454287) (lf 18144022454287)) (lf 125358554317000) (lf 679987) (lf 1134992877669023772)) (node (node (lf 3288670217) (lf 999876089399001100) (lf 3288670217) (lf 3288670217)) (lf 1810645) (lf 139105067180253) (lf 9298023796645367906344))) (node (node (node (lf 7379382255801213173892) (lf 792710508217499660) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 434227) (lf 15838576720) (lf 434227) (lf 434227)) (lf 9371954918371161129118) (lf 3195173)) (node (node (lf 14429642887) (lf 98418102501424) (lf 14429642887) (lf 14429642887)) (node (lf 16979959965) (lf 1153043558988234822) (lf 16979959965) (lf 16979959965)) (lf 16040960235) (lf 3162479)) (node (node (lf 122606218043535) (lf 74772159971336) (lf 122606218043535) (lf 122606218043535)) (lf 745551) (lf 8121131109) (lf 900825488254632000)) (node (node (lf 102266259734690) (lf 9445804899425009385484) (lf 102266259734690) (lf 102266259734690)) (lf 16711868569) (lf 141304358985951) (lf 1135039058768003112)))) (node (node (node (node (lf 548871) (lf 1080990367828721736) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 8707655914397899292686) (lf 1433647) (lf 1433647)) (lf 14832853203) (lf 70926620958785)) (node (node (lf 9961593097067773902854) (lf 12013649934) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466519) (lf 999883785980477466) (lf 1466519) (lf 1466519)) (lf 141302345490593) (lf 3440961)) (node (node (lf 85232590957989897410068490) (lf 1112519964609069148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12819325087) (lf 9298240007368015970476) (lf 3441023)) (node (node (lf 106113677910173) (lf 8117206980551277395980) (lf 106113677910173) (lf 106113677910173)) (lf 6376005711) (lf 2023639) (lf 8412471988117571960860))) (node (node (node (lf 106501) (lf 806222407751811080) (lf 106501) (lf 106501)) (node (lf 12819226767) (lf 10335420442) (lf 12819226767) (lf 12819226767)) (lf 12839492372788973043740) (lf 3383707)) (node (node (lf 88520417992845) (lf 1466438) (lf 88520417992845) (lf 88520417992845)) (node (lf 12416622745) (lf 1062937480238071840) (lf 12416622745) (lf 12416622745)) (lf 134156258156770) (lf 3293521)) (node (node (lf 88521223397517) (lf 5682236760618164142088) (lf 88521223397517) (lf 88521223397517)) (lf 12953526433) (lf 9372022478413690945710) (lf 756690508969213980)) (node (node (lf 10773348927599370633220) (lf 8117261023746805940236) (lf 10773348927599370633220) (lf 10773348927599370633220)) (lf 184724396580942) (lf 17114816731) (lf 1080956280149180446))) (node (node (node (lf 11208351879) (lf 1112510063367127048) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 120958090969136) (lf 132504104607919) (lf 132504104607919)) (lf 69825364451359) (lf 3293455)) (node (node (lf 10403111059) (lf 135800021450778) (lf 10403111059) (lf 10403111059)) (node (lf 12819325083) (lf 8707854091473201627184) (lf 12819325083) (lf 12819325083)) (lf 8121000009) (lf 3342687)) (node (node (lf 52229017165839) (lf 140746616209416) (lf 52229017165839) (lf 52229017165839)) (lf 125358554316932) (lf 2007251) (lf 864777999537930270)) (node (node (lf 335881) (lf 990868890010124300) (lf 335881) (lf 335881)) (lf 52232641470535) (lf 141304224653533) (lf 9150485872852442087464))) (node (node (node (lf 7379454317793767399556) (lf 135799081844748) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1482931) (lf 129757136912476) (lf 1482931) (lf 1482931)) (lf 53332690051153) (lf 3440943)) (node (node (lf 1261038683667218440) (lf 16576544838) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1135012671697289372) (lf 999920069864292432) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 16040943843) (lf 3424627)) (node (node (lf 8191210140627843104918) (lf 990866690986868744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12175328519692063621130) (lf 16980582645) (lf 1035937875122503752)) (node (node (lf 128655344124066) (lf 9530032142) (lf 128655344124066) (lf 128655344124066)) (lf 16711852185) (lf 140204578824415) (lf 9372080988917983051816)))) (node (node (node (node (lf 548899) (lf 1135039062526099552) (lf 548899) (lf 548899)) (node (lf 11142328850567662002214) (lf 999877188910628878) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16846151899) (lf 141304358904001)) (node (node (lf 87420906365063) (lf 98415820718094) (lf 87420906365063) (lf 87420906365063)) (node (lf 1368215) (lf 8781713113267584204826) (lf 1368215) (lf 1368215)) (lf 17248821409) (lf 3227975)) (node (node (lf 102815008776339) (lf 76974940848136) (lf 102815008776339) (lf 102815008776339)) (lf 17114325151) (lf 13503584176538450182222) (lf 85771571191836)) (node (node (lf 123705863938193) (lf 84671790792716) (lf 123705863938193) (lf 123705863938193)) (lf 7449731143) (lf 13872528070710259515448) (lf 1080959578549895196))) (node (node (node (lf 1105927) (lf 806229004821676040) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 130852219371546) (lf 131404458745999) (lf 131404458745999)) (lf 139103053652125) (lf 3293449)) (node (node (lf 97317584773263) (lf 14765416540) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711688377) (lf 8781641058972081029152) (lf 16711688377) (lf 16711688377)) (lf 7449927751) (lf 3424599)) (node (node (lf 121506572230797) (lf 8117206978352254140424) (lf 121506572230797) (lf 121506572230797)) (lf 106115288670369) (lf 141303419347121) (lf 837755302262030364)) (node (node (lf 11342766215) (lf 792710504929165324) (lf 11342766215) (lf 11342766215)) (lf 14430150867) (lf 9372081034554964132026) (lf 8412490009113151242280))) (node (node (node (lf 9740061028098481635332) (lf 1112467182681440268) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030833297) (lf 655430) (lf 132503030833297) (lf 132503030833297)) (lf 140202833862863) (lf 3162395)) (node (node (lf 5838675991) (lf 87965628260384) (lf 5838675991) (lf 5838675991)) (node (lf 16980074677) (lf 129749620490310) (lf 16980074677) (lf 16980074677)) (lf 1621361843396968520) (lf 3309929)) (node (node (lf 105014166282395) (lf 8781343808202534502408) (lf 105014166282395) (lf 105014166282395)) (lf 98531217785703672605851654) (lf 2023603) (lf 131952670801960)) (node (node (lf 828759099802173576) (lf 1152998479011381260) (lf 828759099802173576) (lf 828759099802173576)) (lf 1108007568553951382) (lf 16980484317) (lf 8486511172588747358248))) (node (node (node (lf 1155085) (lf 990890333708189708) (lf 1155085) (lf 1155085)) (node (lf 1387172460663054386) (lf 130857722298476) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 53332689952801) (lf 3309873)) (node (node (lf 10805780631) (lf 135805524607046) (lf 10805780631) (lf 10805780631)) (node (lf 4362592303) (lf 1062971565098647632) (lf 4362592303) (lf 4362592303)) (lf 2056427) (lf 3375481)) (node (node (lf 1318945) (lf 1152996279988125704) (lf 1318945) (lf 1318945)) (lf 1794255) (lf 16980549845) (lf 136355549151352)) (node (node (lf 59926672416781) (lf 130851414065166) (lf 59926672416781) (lf 59926672416781)) (lf 1117015867253227720) (lf 9445881518900173848766) (lf 8486403088396713525292))))) (node (node (node (node (node (lf 90117) (lf 1117024661869101120) (lf 90117) (lf 90117)) (node (lf 1417357) (lf 8117288046444081840142) (lf 1417357) (lf 1417357)) (lf 1794139) (lf 70927023841345)) (node (node (lf 95118293082253) (lf 1062947927746248716) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515699) (lf 8781442897289941483546) (lf 1515699) (lf 1515699)) (lf 70925010214945) (lf 3424567)) (node (node (lf 12416393353) (lf 135804450734160) (lf 12416393353) (lf 12416393353)) (node (lf 8523341871) (lf 9445732885811436437596) (lf 8523341871) (lf 8523341871)) (lf 1639378441399517228) (lf 3219847)) (node (node (lf 35736342732825) (lf 8781713103371979554824) (lf 35736342732825) (lf 35736342732825)) (lf 1941709) (lf 991351) (lf 1080956279746527256))) (node (node (node (lf 1204359) (lf 1135043461646352504) (lf 1204359) (lf 1204359)) (node (lf 97318524477583) (lf 1062927584633421838) (lf 97318524477583) (lf 97318524477583)) (lf 1810525) (lf 141303956250817)) (node (node (lf 113811198828687) (lf 1071955127135223822) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 990879885126320160) (lf 3825639449) (lf 3825639449)) (lf 15504007331) (lf 3244363)) (node (node (lf 981886983818403986) (lf 630578719991365640) (lf 981886983818403986) (lf 981886983818403986)) (lf 11806492703664705568816) (lf 140203907735727) (lf 131952670171176)) (node (node (lf 8265006124671624741008) (lf 120955675049996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16040845519) (lf 8389615723) (lf 9150611967044938924060))) (node (node (node (lf 4764852231) (lf 792708309194244104) (lf 4764852231) (lf 4764852231)) (node (lf 1369121227842879528) (lf 120957017227296) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9298154428528259072156) (lf 3260685)) (node (node (lf 720655664502898824) (lf 15973376110) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1414164371814629402) (lf 999895880608301104) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 135255904018598) (lf 3277149)) (node (node (lf 14832345229) (lf 96766150443016) (lf 14832345229) (lf 14832345229)) (lf 15369609417) (lf 140753663525040) (lf 1026906486611935260)) (node (node (lf 8486285992611741450374) (lf 8781442889593360089100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 186924762046546) (lf 14020102025499227619420) (lf 7379562412976084877352))) (node (node (node (lf 9740205152083657170948) (lf 806232303625043980) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8855234388183685070992) (lf 17180917830) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9371954918371161194702) (lf 3178785)) (node (node (lf 14429642899) (lf 1071955128343183392) (lf 14429642899) (lf 14429642899)) (node (lf 12953428125) (lf 1071977664975962182) (lf 12953428125) (lf 12953428125)) (lf 7449976939) (lf 3244397)) (node (node (lf 122606352326799) (lf 792708305905909768) (lf 122606352326799) (lf 122606352326799)) (lf 4899528713) (lf 1728691) (lf 131953073455150)) (node (node (lf 101166882300040) (lf 8707863078881247084556) (lf 101166882300040) (lf 101166882300040)) (lf 16711950551) (lf 115457138711704186634747966) (lf 1080989266169593896)))) (node (node (node (node (lf 90119) (lf 1080987069293789256) (lf 90119) (lf 90119)) (node (lf 15906250925) (lf 792711604440793102) (lf 15906250925) (lf 15906250925)) (lf 6241869851) (lf 70926889590881)) (node (node (lf 918828892453707908) (lf 1112519959240359948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2023609) (lf 1062934181703106586) (lf 2023609) (lf 2023609)) (lf 123710025212065) (lf 3522875)) (node (node (lf 85232590831888008332066826) (lf 135805658841168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575583) (lf 139104127590573) (lf 3441021)) (node (node (lf 10625756950164884652056) (lf 6493893502061884063756) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15906480269) (lf 2040055) (lf 9298059816646293913624))) (node (node (node (lf 1089541) (lf 630578718045208584) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 87971265249306) (lf 131403519221903) (lf 131403519221903)) (lf 12839492374438441861204) (lf 9482770504547611443392)) (node (node (lf 927837191354318991) (lf 12013797408) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120705081) (lf 1153009474127577120) (lf 8120705081) (lf 8120705081)) (lf 893029) (lf 3211601)) (node (node (lf 51129505521691) (lf 8781280757807751200776) (lf 51129505521691) (lf 51129505521691)) (lf 106115691323553) (lf 8855513644349823500462) (lf 900803498022076440)) (node (node (lf 1859747) (lf 6493947545257412608012) (lf 1859747) (lf 1859747)) (lf 1513262256791076936) (lf 16980599019) (lf 1144046257217454108))) (node (node (node (lf 10134560903) (lf 98415418146824) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 140748226822176) (lf 132503030849709) (lf 132503030849709)) (lf 53332690001951) (lf 3211535)) (node (node (lf 792721505079361672) (lf 98416626024474) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1532059) (lf 999895880608383024) (lf 1532059) (lf 1532059)) (lf 8121016393) (lf 3211615)) (node (node (lf 52229017165851) (lf 122054918258696) (lf 52229017165851) (lf 52229017165851)) (lf 116561924391044) (lf 111830139851395718072385586) (lf 1144000076923781148)) (node (node (lf 401449) (lf 1062926485121712140) (lf 401449) (lf 401449)) (lf 16443482325) (lf 16980599021) (lf 9371810772940340330536))) (node (node (node (lf 7379454313395251101828) (lf 1112485874379390988) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 483379) (lf 15972810832) (lf 483379) (lf 483379)) (lf 9371954918370892693662) (lf 3227941)) (node (node (lf 7895918115861830975622) (lf 1112510066051481648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864793395117523100) (lf 1071986461069115462) (lf 864793395117523100) (lf 864793395117523100)) (lf 15906726115) (lf 3285391)) (node (node (lf 122608365592719) (lf 990866690986786824) (lf 122608365592719) (lf 122608365592719)) (lf 876623) (lf 8121131093) (lf 131954281414720)) (node (node (lf 128654538801314) (lf 84671925010446) (lf 128654538801314) (lf 128654538801314)) (lf 16711950549) (lf 141304358887647) (lf 1144046258022760488)))) (node (node (node (node (lf 286731) (lf 1117024662405972040) (lf 286731) (lf 286731)) (node (lf 34637904994319) (lf 8781442890692871716878) (lf 34637904994319) (lf 34637904994319)) (lf 16846135515) (lf 141304359002361)) (node (node (lf 9961593105863866925062) (lf 806229005224329230) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564839) (lf 1062934181703188506) (lf 1564839) (lf 1564839)) (lf 17248821469) (lf 3547567)) (node (node (lf 87421711769747) (lf 1071986465699643500) (lf 87421711769747) (lf 87421711769747)) (lf 17114325179) (lf 9298226494919463764140) (lf 3473791)) (node (node (lf 106113677910161) (lf 8190993956846249820172) (lf 106113677910161) (lf 106113677910161)) (lf 7449747535) (lf 2039929) (lf 8486258964412544385052))) (node (node (node (lf 9463472261) (lf 1112467182413004808) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 120956614574106) (lf 16040583343) (lf 16040583343)) (lf 12839492374438441811996) (lf 3178761)) (node (node (lf 97316511015053) (lf 2023494) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622837) (lf 1071944679627030560) (lf 16711622837) (lf 16711622837)) (lf 1892455) (lf 3342673)) (node (node (lf 10805813403) (lf 5903597689503081414664) (lf 10805813403) (lf 10805813403)) (lf 12953460897) (lf 141303419363565) (lf 774704907478728732)) (node (node (lf 6912598055) (lf 8191048000041778364428) (lf 6912598055) (lf 6912598055)) (lf 184724396580936) (lf 17114816699) (lf 9150341752166807830558))) (node (node (node (lf 747680011046158471) (lf 999897532694511624) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 132503030849681) (lf 129754184122416) (lf 132503030849681) (lf 132503030849681)) (lf 105784551419033653416149022) (lf 3326223)) (node (node (lf 14161240211) (lf 990890334647713818) (lf 14161240211) (lf 14161240211)) (node (lf 16845856923) (lf 8781713125362212110384) (lf 16845856923) (lf 16845856923)) (lf 8120999977) (lf 3375457)) (node (node (lf 52228882915343) (lf 6493947543058389352456) (lf 52228882915343) (lf 52228882915343)) (lf 56630687899719) (lf 2007219) (lf 864783497096069160)) (node (node (lf 3288670217) (lf 999876089399083020) (lf 3288670217) (lf 3288670217)) (lf 12618104422856248672278) (lf 17249050861) (lf 9298059825442386935848))) (node (node (node (lf 106507) (lf 98415686582284) (lf 106507) (lf 106507)) (node (lf 1532083) (lf 130856648556636) (lf 1532083) (lf 1532083)) (lf 70925010329693) (lf 3457327)) (node (node (lf 10330428900450345598984) (lf 135804450734150) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1135012671294636188) (lf 1062970465587003472) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 16846282987) (lf 3473779)) (node (node (lf 8191210140627843104910) (lf 999873890375827464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1695949) (lf 16712114405) (lf 131954818285640)) (node (node (lf 1417261) (lf 9530114062) (lf 1417261) (lf 1417261)) (lf 16711950537) (lf 9445881521099734106334) (lf 8486313016404165951532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144046261780856928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702695) (lf 1062927584633339918) (lf 11879702695) (lf 11879702695)) (lf 14967070875) (lf 141304224751857)) (node (node (lf 96216999387271) (lf 135799216062478) (lf 96216999387271) (lf 96216999387271)) (node (lf 2023575) (lf 792721500045443104) (lf 2023575) (lf 2023575)) (lf 1153045214564941984) (lf 3260743)) (node (node (lf 120409073901723) (lf 5682227753418909384712) (lf 120409073901723) (lf 120409073901723)) (lf 1581121) (lf 13503516619794991923246) (lf 94567664214060)) (node (node (lf 123708011454609) (lf 87970325725196) (lf 123708011454609) (lf 123708011454609)) (lf 5302181903) (lf 16712114361) (lf 1080969474154692636))) (node (node (node (lf 1006706695) (lf 806232303356608520) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 140747824168986) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9298167940976811344076) (lf 3326217)) (node (node (lf 88520417976457) (lf 14899634270) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416524441) (lf 9445723845626832846880) (lf 12416524441) (lf 12416524441)) (lf 6912794663) (lf 3473751)) (node (node (lf 14832345243) (lf 8707502788712033533960) (lf 14832345243) (lf 14832345243)) (lf 141300197695649) (lf 140753663541484) (lf 864776900026302492)) (node (node (lf 15503532199) (lf 792710505600253964) (lf 15503532199) (lf 15503532199)) (lf 14698586323) (lf 2072701) (lf 8486276985408123666472))) (node (node (node (lf 9740205143286557491204) (lf 12013633548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132504104607913) (lf 14764703814) (lf 132504104607913) (lf 132504104607913)) (lf 140202833862815) (lf 3195163)) (node (node (lf 5838725143) (lf 98417028677664) (lf 5838725143) (lf 5838725143)) (node (lf 12550774941) (lf 130849266335814) (lf 12550774941) (lf 12550774941)) (lf 1621361843396968488) (lf 3391851)) (node (node (lf 122606352326811) (lf 720650711867850760) (lf 122606352326811) (lf 122606352326811)) (lf 98531217821735768159698950) (lf 2056419) (lf 1008900884195442732)) (node (node (lf 101166882300070) (lf 8191345237617185357836) (lf 101166882300070) (lf 101166882300070)) (lf 14430150857) (lf 9445872513900345131228) (lf 1080987067146305576))) (node (node (node (lf 1206980094170578948) (lf 990868891822161932) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134152768102578) (lf 792718201510559770) (lf 134152768102578) (lf 134152768102578)) (lf 70925010329633) (lf 3326257)) (node (node (lf 10268893321) (lf 130853897093190) (lf 10268893321) (lf 10268893321)) (node (lf 4362592287) (lf 1071978764487606352) (lf 4362592287) (lf 4362592287)) (lf 1941613) (lf 3408249)) (node (node (lf 18144022470681) (lf 8707854069482969071624) (lf 18144022470681) (lf 18144022470681)) (lf 1925327) (lf 16980549813) (lf 138554572406908)) (node (node (lf 7315234829) (lf 6493947546356924235790) (lf 7315234829) (lf 7315234829)) (lf 1008923978503880856) (lf 9408965512754617893054) (lf 1080973873275011116))))) (node (node (node (node (node (lf 155653) (lf 1135039060378615872) (lf 155653) (lf 155653)) (node (lf 1941677) (lf 8707583856803861233678) (lf 1941677) (lf 1941677)) (lf 6376104027) (lf 70927023808609)) (node (node (lf 918820095555379332) (lf 1071933684510515212) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564857) (lf 84667764621338) (lf 1564857) (lf 1564857)) (lf 12987084341976450596896) (lf 3522871)) (node (node (lf 828750302635278472) (lf 135804584968272) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341855) (lf 8781713149551467921500) (lf 8523341855) (lf 8523341855)) (lf 1639378441399468076) (lf 3375485)) (node (node (lf 53328528777241) (lf 9445795890026731372552) (lf 53328528777241) (lf 53328528777241)) (lf 1679501) (lf 1040503) (lf 9150341748868272947224))) (node (node (node (lf 1335431) (lf 1144050660901109880) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 1071934784022380558) (lf 131403519221927) (lf 131403519221927)) (lf 68725987057755) (lf 9482770506747171700960)) (node (node (lf 783713206245908614) (lf 12013748250) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8120639541) (lf 999887084515278880) (lf 8120639541) (lf 8120639541)) (lf 1053968771944571042) (lf 3293515)) (node (node (lf 981886983952621714) (lf 8117197971152999383048) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806492703664705568800) (lf 132507191861423) (lf 131956831207435)) (node (node (lf 8265006124671490523280) (lf 129751768203276) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14966972559) (lf 8523833435) (lf 9150620974244193681436))) (node (node (node (lf 4764917767) (lf 1112485874110955528) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381430828) (lf 122056528871456) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9298167940976408625308) (lf 3293453)) (node (node (lf 792713258540826760) (lf 16577839214) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1414197357364863026) (lf 1062946276331012144) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 8121016421) (lf 3293533)) (node (node (lf 990879889489084556) (lf 9127378952) (lf 990879889489084556) (lf 990879889489084556)) (lf 15369674953) (lf 1007733) (lf 131951865495580)) (node (node (lf 1384489) (lf 76971183226892) (lf 1384489) (lf 1384489)) (lf 14832804051) (lf 141304224768237) (lf 8265006128515753967656))) (node (node (node (lf 92918464454791) (lf 1112477078286237708) (lf 92918464454791) (lf 92918464454791)) (node (lf 8855301943827497320592) (lf 14764703824) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8265145767599913156766) (lf 3211553)) (node (node (lf 10671546503) (lf 98418102419504) (lf 10671546503) (lf 10671546503)) (node (lf 16980123805) (lf 1062971565098647622) (lf 16980123805) (lf 16980123805)) (lf 8255283307) (lf 3309933)) (node (node (lf 122608365609119) (lf 792708306576998408) (lf 122608365609119) (lf 122608365609119)) (lf 5436416009) (lf 9224480056518695862450) (lf 900818891184865332)) (node (node (lf 12550791341) (lf 8781650055176219508748) (lf 12550791341) (lf 12550791341)) (lf 16711868617) (lf 115457138711704186634616894) (lf 1080990365681238056)))) (node (node (node (node (lf 155655) (lf 8486529204579442917448) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 792711605111881742) (lf 130304007577741) (lf 130304007577741)) (lf 6376087579) (lf 70926889590849)) (node (node (lf 1171471) (lf 1153019920293822476) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 1071941381092065306) (lf 1564851) (lf 1564851)) (lf 17248821471) (lf 3350935)) (node (node (lf 85232590957989897477251082) (lf 999920075568562268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 17114341567) (lf 9298240007368016167116) (lf 3359103)) (node (node (lf 10625756967207516225564) (lf 639588117598289932) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1695823) (lf 2089207) (lf 1080987066072563736))) (node (node (node (lf 872488965) (lf 806221308240166920) (lf 872488965) (lf 872488965)) (node (lf 11745419407) (lf 96767358402586) (lf 11745419407) (lf 11745419407)) (lf 12839366271999406669852) (lf 3162371)) (node (node (lf 927837191354310790) (lf 16577200160) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639513) (lf 990879885126402080) (lf 8120639513) (lf 8120639513)) (lf 15906676963) (lf 3244369)) (node (node (lf 51129237069837) (lf 9445363544462503018504) (lf 51129237069837) (lf 51129237069837)) (lf 141300197744817) (lf 9372026984762365821102) (lf 1008889889079164952)) (node (node (lf 10773348927599370633250) (lf 693631313126834188) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1513262256791076936) (lf 16980599003) (lf 7379454321087469649950))) (node (node (node (lf 11208302727) (lf 135798813491208) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849705) (lf 11811733552) (lf 132503030849705) (lf 132503030849705)) (lf 69825498701855) (lf 3244303)) (node (node (lf 1204243) (lf 135800021368858) (lf 1204243) (lf 1204243)) (node (lf 2056379) (lf 1062946276331094064) (lf 2056379) (lf 2056379)) (lf 8121016361) (lf 3277151)) (node (node (lf 18144022421519) (lf 129751499767816) (lf 18144022421519) (lf 18144022421519)) (lf 125358017413252) (lf 2023669) (lf 756691608480841758)) (node (node (lf 3825541129) (lf 1071933684510670860) (lf 3825541129) (lf 3825541129)) (lf 2007253) (lf 16980599005) (lf 8265042157312772997160))) (node (node (node (lf 7379454317793297612932) (lf 76970511982604) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417827) (lf 17180917840) (lf 417827) (lf 417827)) (lf 9371950412022486253726) (lf 3309861)) (node (node (lf 1253401) (lf 1071953476324278320) (lf 1253401) (lf 1253401)) (node (lf 1135012671697354924) (lf 1153051255569743942) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 16846266603) (lf 3309935)) (node (node (lf 7010483411371519295630) (lf 999873890375745544) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 876611) (lf 8121131061) (lf 963880281084444744)) (node (node (lf 128655344124076) (lf 87970459942926) (lf 128655344124076) (lf 128655344124076)) (lf 15101239449) (lf 141304358887615) (lf 9298275998224501112872)))) (node (node (node (node (lf 286739) (lf 1144046260170244168) (lf 286739) (lf 286739)) (node (lf 61026184060943) (lf 78070694854670) (lf 61026184060943) (lf 61026184060943)) (lf 14832853147) (lf 141304358969585)) (node (node (lf 9961593105864873598986) (lf 806232303759261710) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564823) (lf 1071941381092147226) (lf 1564823) (lf 1564823)) (lf 15101304993) (lf 3162439)) (node (node (lf 102815008792731) (lf 1112519965682810988) (lf 102815008792731) (lf 102815008792731)) (lf 12819226783) (lf 1957999) (lf 3539327)) (node (node (lf 123705863954577) (lf 8781289767206029213708) (lf 123705863954577) (lf 123705863954577)) (lf 5436465167) (lf 8121131065) (lf 1080956280014962716))) (node (node (node (lf 1122437) (lf 12013600776) (lf 1122437) (lf 1122437)) (node (lf 16040452239) (lf 122056126218266) (lf 16040452239) (lf 16040452239)) (lf 139103053766813) (lf 3211529)) (node (node (lf 88520417992841) (lf 1466448) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526441) (lf 1153009474127659040) (lf 12953526441) (lf 12953526441)) (lf 7449927779) (lf 3391829)) (node (node (lf 121506840682651) (lf 6493893499862860808200) (lf 121506840682651) (lf 121506840682651)) (lf 17248559281) (lf 132507192107185) (lf 783712106733486108)) (node (node (lf 11342766243) (lf 8781343810401557757964) (lf 11342766243) (lf 11342766243)) (lf 5839167571) (lf 16846250171) (lf 1080958479172468766))) (node (node (node (lf 1122313) (lf 1071955126732570632) (lf 1122313) (lf 1122313)) (node (lf 132503030833321) (lf 130853695766576) (lf 132503030833321) (lf 132503030833321)) (lf 105785658228184424664121374) (lf 3375385)) (node (node (lf 945853788618670227) (lf 1062947928685772826) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953542829) (lf 120952453726278) (lf 12953542829) (lf 12953542829)) (lf 6778593321) (lf 3440993)) (node (node (lf 86441664369572614550765582) (lf 693629114774667272) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 98531217821735768226848834) (lf 2056439) (lf 1008898685172187176)) (node (node (lf 97318121824393) (lf 1062926485121794060) (lf 97318121824393) (lf 97318121824393)) (lf 14967038163) (lf 17249050845) (lf 1080980470076440616))) (node (node (node (lf 122891) (lf 135799081926668) (lf 122891) (lf 122891)) (node (lf 1466531) (lf 140752253354076) (lf 1466531) (lf 1466531)) (lf 53332690051105) (lf 3178801)) (node (node (lf 1261038684137005064) (lf 122057803939910) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1564735) (lf 1071977664975962192) (lf 1564735) (lf 1564735)) (lf 1958123) (lf 3539315)) (node (node (lf 8191210140627843072142) (lf 1062924286098538504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1794253) (lf 16712114357) (lf 131956428898400)) (node (node (lf 3288702989) (lf 120955809267726) (lf 3288702989) (lf 3288702989)) (lf 15101141145) (lf 9445881521099734106302) (lf 8486340038001930223660)))) (node (node (node (node (lf 1106053) (lf 1080990369707769956) (lf 1106053) (lf 1106053)) (node (lf 12819243183) (lf 1071934784022298638) (lf 12819243183) (lf 12819243183)) (lf 14698569883) (lf 141304224751809)) (node (node (lf 96217938927759) (lf 990890333842407438) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361316282518) (lf 792721500716531744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15504023779) (lf 3293511)) (node (node (lf 837756402579759250) (lf 5903588682303826657288) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356162593) (lf 13503584176538449985582) (lf 123154966773827)) (node (node (lf 7084274890716363292816) (lf 96766418878476) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7449862223) (lf 17249018041) (lf 8412724189696705167388))) (node (node (node (lf 4764803079) (lf 1112477078017802248) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 96767761055776) (lf 1450033) (lf 1450033)) (lf 8265136760400524181660) (lf 3178765)) (node (node (lf 97316510998665) (lf 15839158380) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622825) (lf 9445732852826087604256) (lf 16711622825) (lf 16711622825)) (lf 135255904018658) (lf 3539287)) (node (node (lf 10805813389) (lf 8781289765007005958152) (lf 10805813389) (lf 10805813389)) (lf 141300197630113) (lf 1153054011731837104) (lf 900805697045331996)) (node (node (lf 15503515811) (lf 8117360102938608271372) (lf 15503515811) (lf 15503515811)) (lf 14295916691) (lf 68727732019293) (lf 1080958479843557416))) (node (node (node (lf 9740205152082650513412) (lf 16577036300) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030800529) (lf 14898937926) (lf 132503030800529) (lf 132503030800529)) (lf 140202699612319) (lf 3277083)) (node (node (lf 10671562903) (lf 135800424022048) (lf 10671562903) (lf 10671562903)) (node (lf 16980074669) (lf 140746078945350) (lf 16980074669) (lf 16980074669)) (lf 1621351947657871400) (lf 3441003)) (node (node (lf 88521357582479) (lf 720650712538939400) (lf 88521357582479) (lf 88521357582479)) (lf 1646665) (lf 2056371) (lf 1026915282704957484)) (node (node (lf 96768366002312) (lf 8707854071681992327180) (lf 96768366002312) (lf 96768366002312)) (lf 16711868629) (lf 2089087) (lf 9150593959243499175976))) (node (node (node (lf 1206988890263601156) (lf 1112510063635562508) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 516153) (lf 792718202181648410) (lf 516153) (lf 516153)) (lf 70925010313297) (lf 3375413)) (node (node (lf 101715631349897) (lf 140749501890630) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523358271) (lf 1071986461069115472) (lf 8523358271) (lf 8523358271)) (lf 68726792478765) (lf 3424633)) (node (node (lf 35736342749209) (lf 8781641045777941495816) (lf 35736342749209) (lf 35736342749209)) (lf 1925339) (lf 16443547861) (lf 139654084034686)) (node (node (lf 1450157) (lf 693632413309550606) (lf 1450157) (lf 1450157)) (lf 1117015867253227672) (lf 2105473) (lf 1080990365949673516))))) (node (node (node (node (node (lf 286725) (lf 1144046259633373248) (lf 286725) (lf 286725)) (node (lf 15906218125) (lf 8781370833098833657870) (lf 15906218125) (lf 15906218125)) (lf 6241869907) (lf 70927023808577)) (node (node (lf 918828891648401540) (lf 1071955127001006092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515687) (lf 990876586591436826) (lf 1515687) (lf 1515687)) (lf 15101321437) (lf 3359035)) (node (node (lf 1269787) (lf 135805524607056) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 8781713150650979549278) (lf 12953575611) (lf 12953575611)) (lf 139104396091621) (lf 3391869)) (node (node (lf 53330676293661) (lf 9445804897225986129928) (lf 53330676293661) (lf 53330676293661)) (lf 15906611405) (lf 974951) (lf 7379562404179991855128))) (node (node (node (lf 1335443) (lf 1144052859924365436) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 1152999578523009038) (lf 105015240155279) (lf 105015240155279)) (lf 68725987057749) (lf 9482770506747171569856)) (node (node (lf 927828394321764486) (lf 10335739930) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362543145) (lf 1062937480237989920) (lf 4362543145) (lf 4362543145)) (lf 1876069) (lf 3342667)) (node (node (lf 1286173) (lf 8190984947447971807240) (lf 1286173) (lf 1286173)) (lf 96718788228421268019740704) (lf 9372026984762366017742) (lf 702645114417414168)) (node (node (lf 1335331) (lf 130851279847436) (lf 1335331) (lf 1335331)) (lf 16040714383) (lf 8523833403) (lf 1117024659453181980))) (node (node (node (lf 4765048839) (lf 98415418064904) (lf 4765048839) (lf 4765048839)) (node (lf 1369129474381414440) (lf 129753110380576) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1826911) (lf 3326221)) (node (node (lf 792721505079378060) (lf 17181335680) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564859) (lf 1071953475719970864) (lf 1564859) (lf 1564859)) (lf 6913040457) (lf 3342685)) (node (node (lf 1302559) (lf 9127460872) (lf 1302559) (lf 1302559)) (lf 15369674957) (lf 1007699) (lf 1116978479159509020)) (node (node (lf 335911) (lf 990868890010042380) (lf 335911) (lf 335911)) (lf 1745107) (lf 17249050875) (lf 1080969474959999016))) (node (node (node (lf 6198790635083801870468) (lf 792710503654096908) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8855301943827497287824) (lf 14898937936) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 9371954918371161194654) (lf 3277089)) (node (node (lf 14429708439) (lf 135801497763888) (lf 14429708439) (lf 14429708439)) (node (lf 16980025517) (lf 1071978764487606342) (lf 16980025517) (lf 16980025517)) (lf 13355992209000642732130) (lf 3342701)) (node (node (lf 122606218076303) (lf 8707655911099364409352) (lf 122606218076303) (lf 122606218076303)) (lf 1646729) (lf 8389599349) (lf 131953878761530)) (node (node (lf 15772016813) (lf 9445732841830971326476) (lf 15772016813) (lf 15772016813)) (lf 14430052505) (lf 141304358985967) (lf 1117024660258488360)))) (node (node (node (node (lf 286727) (lf 1080989268317077576) (lf 286727) (lf 286727)) (node (lf 15906218125) (lf 8117360104038119899150) (lf 15906218125) (lf 15906218125)) (lf 14967087323) (lf 70926889394241)) (node (node (lf 9961448981879698046982) (lf 1153057303689166860) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466535) (lf 990876586591518746) (lf 1466535) (lf 1466535)) (lf 15101321377) (lf 3408193)) (node (node (lf 85232590957988797898440714) (lf 1071977669606621276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12819325103) (lf 8855504637150434525356) (lf 3383707)) (node (node (lf 88521357631633) (lf 639588118269378572) (lf 88521357631633) (lf 88521357631633)) (lf 5436465223) (lf 2023655) (lf 7084306414808068325404))) (node (node (node (lf 73733) (lf 1112466082901360648) (lf 73733) (lf 73733)) (node (lf 16040452263) (lf 10335338522) (lf 16040452263) (lf 16040452263)) (lf 12839492374438441861148) (lf 3318163)) (node (node (lf 79724190736521) (lf 12013928496) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 999887084515360800) (lf 12416622761) (lf 12416622761)) (lf 16443613413) (lf 3260753)) (node (node (lf 51129505521677) (lf 78074452492296) (lf 51129505521677) (lf 51129505521677)) (lf 141300197744801) (lf 9372026984762097385646) (lf 711654512695427100)) (node (node (lf 10773348923201055637508) (lf 693631313797922828) (lf 10773348923201055637508) (lf 10773348923201055637508)) (lf 184723389923400) (lf 17114816747) (lf 8486258965512056012830))) (node (node (node (lf 10134610055) (lf 990890333439754248) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783057) (lf 11811815472) (lf 106114751783057) (lf 106114751783057)) (lf 69825364451415) (lf 3260687)) (node (node (lf 1812127763) (lf 98416626106394) (lf 1812127763) (lf 1812127763)) (node (lf 16845856923) (lf 1071953475720052784) (lf 16845856923) (lf 16845856923)) (lf 6912811049) (lf 3318163)) (node (node (lf 34636831121423) (lf 130851011411976) (lf 34636831121423) (lf 34636831121423)) (lf 125358554284164) (lf 2056437) (lf 774706006990356510)) (node (node (lf 466985) (lf 1152998479011299340) (lf 466985) (lf 466985)) (lf 1761367) (lf 17249050869) (lf 1080973873006575656))) (node (node (node (lf 7379454317793767399558) (lf 98415686500364) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 417811) (lf 122060555403356) (lf 417811) (lf 417811)) (lf 1843297) (lf 3408175)) (node (node (lf 1261025489527685128) (lf 12013142086) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1135012671697354908) (lf 1153052355081388102) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 1941739) (lf 3482023)) (node (node (lf 8191075032088930599054) (lf 1152996279988043784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 876635) (lf 8389566517) (lf 1008916277358231624)) (node (node (lf 128655344107682) (lf 96766553096206) (lf 128655344107682) (lf 128655344107682)) (lf 16711852233) (lf 141304358756543) (lf 9372062974519473537064)))) (node (node (node (node (lf 548883) (lf 1117024664016584800) (lf 548883) (lf 548883)) (node (lf 11142112670088899641358) (lf 990869989521670158) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14967070931) (lf 141304358904033)) (node (node (lf 81605370723245044522893318) (lf 806241099852414990) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 2023615) (lf 1153006175592775706) (lf 2023615) (lf 2023615)) (lf 141302345474209) (lf 3211591)) (node (node (lf 120409073885339) (lf 5239505895649074839560) (lf 120409073885339) (lf 120409073885339)) (lf 17114325167) (lf 69826438324271) (lf 85771570872331)) (node (node (lf 106113677893777) (lf 9445372553860781031436) (lf 106113677893777) (lf 106113677893777)) (lf 6375989319) (lf 8658034745) (lf 9150341751067296202780))) (node (node (node (lf 1155205) (lf 16577003528) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 129752707727386) (lf 131403384938639) (lf 131403384938639)) (lf 139103322218653) (lf 3227913)) (node (node (lf 97316511015049) (lf 2023504) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953526425) (lf 8191345248612301635616) (lf 12953526425) (lf 12953526425)) (lf 6913024071) (lf 3359063)) (node (node (lf 10537361549) (lf 639585919246123016) (lf 10537361549) (lf 10537361549)) (lf 17248559265) (lf 141303419363505) (lf 810733704497758236)) (node (node (lf 11745435815) (lf 720652911562194956) (lf 11745435815) (lf 11745435815)) (lf 6107619411) (lf 16846119099) (lf 1080973872335487006))) (node (node (node (lf 40134926082057) (lf 806222408020246540) (lf 40134926082057) (lf 40134926082057)) (node (lf 132504104607917) (lf 140749300564016) (lf 132504104607917) (lf 132504104607917)) (lf 140202833862875) (lf 3424537)) (node (node (lf 2080579607) (lf 1071955127940530202) (lf 2080579607) (lf 2080579607)) (node (lf 12953542813) (lf 122052099571782) (lf 12953542813) (lf 12953542813)) (lf 8120770601) (lf 3228009)) (node (node (lf 88521357615247) (lf 8707556831907562078216) (lf 88521357615247) (lf 88521357615247)) (lf 98530627489893313900199942) (lf 2023651) (lf 1026913083681701928)) (node (node (lf 101716705222793) (lf 1071933684510752780) (lf 101716705222793) (lf 101716705222793)) (lf 14967038103) (lf 16980549853) (lf 1080981569588084776))) (node (node (node (lf 221195) (lf 990868890009886732) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 129757271130206) (lf 1466515) (lf 1466515)) (lf 70925010329681) (lf 3211569)) (node (node (lf 88520954929289) (lf 135804584968262) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592315) (lf 1153042459476590672) (lf 4362592315) (lf 4362592315)) (lf 1925347) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 1071931485487497224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1925325) (lf 16980549861) (lf 131956831551590)) (node (node (lf 7315267629) (lf 129751902421006) (lf 7315267629) (lf 7315267629)) (lf 16711950489) (lf 9445881521099733975230) (lf 8486367059599694495788)))) (node (node (node (node (lf 1204357) (lf 1117024664285020260) (lf 1204357) (lf 1204357)) (node (lf 11879702671) (lf 1152999578522927118) (lf 11879702671) (lf 11879702671)) (lf 16846119067) (lf 141304224686305)) (node (node (lf 113810124972175) (lf 1062947927880466446) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 8707655924293503942688) (lf 1515577) (lf 1515577)) (lf 15772459235) (lf 3162443)) (node (node (lf 981871590655615122) (lf 6493884492663606050824) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953509409) (lf 140203907735787) (lf 16107307019)) (node (node (lf 8265006124671624773784) (lf 9395814412) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6375989263) (lf 1153058410315284664) (lf 1080987066340999196))) (node (node (node (lf 1543626759) (lf 792708304630841352) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 10737991712) (lf 35737416622125) (lf 35737416622125)) (lf 9298167940976811344028) (lf 3195149)) (node (node (lf 97317584773261) (lf 16577822828) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711622809) (lf 96762392526896) (lf 16711622809) (lf 16711622809)) (lf 1108016365720846502) (lf 3178845)) (node (node (lf 121506840682637) (lf 84671522357256) (lf 121506840682637) (lf 121506840682637)) (lf 9445602264933327044768) (lf 132507124990128) (lf 954848892573876252)) (node (node (lf 15503581351) (lf 8191147079233580695564) (lf 15503581351) (lf 15503581351)) (lf 981902380739747986) (lf 70926889492573) (lf 7379508369780556333096))) (node (node (node (lf 79791760605869319544422404) (lf 693631311851765772) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7084346957107568115856) (lf 15838576710) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 140202699579551) (lf 3326235)) (node (node (lf 10268893319) (lf 135800424103968) (lf 10268893319) (lf 10268893319)) (node (lf 16980074653) (lf 999920069864292422) (lf 16980074653) (lf 16980074653)) (lf 1621361843262521384) (lf 3178861)) (node (node (lf 122606352326807) (lf 8707583853505326350344) (lf 122606352326807) (lf 122606352326807)) (lf 5436416071) (lf 1859795) (lf 131952939237420)) (node (node (lf 101166412513416) (lf 8781641047976964751372) (lf 101166412513416) (lf 101166412513416)) (lf 14430150809) (lf 70927023726687) (lf 9298167911833444024360))) (node (node (node (lf 1206988891270258698) (lf 999897532962947084) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 466967) (lf 8117360110635189665818) (lf 466967) (lf 466967)) (lf 53332555735073) (lf 3391797)) (node (node (lf 10805780617) (lf 140754065293382) (lf 10805780617) (lf 10805780617)) (node (lf 8523341883) (lf 1153051255569743952) (lf 8523341883) (lf 8523341883)) (lf 1639378441399517284) (lf 3449251)) (node (node (lf 53328528793625) (lf 8707863076682223829000) (lf 53328528793625) (lf 53328528793625)) (lf 128657491869900) (lf 16443547829) (lf 7379454317788934766616)) (node (node (lf 11879686285) (lf 720654010402734094) (lf 11879686285) (lf 11879686285)) (lf 1117015867253129368) (lf 70927023841401) (lf 9150620983040286703660))))))
set_option maxRecDepth 524288 in
private def p20596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c422ccc5830b3117962c285e48bc716142f1435b86820d6a088c0770221043e03b810e821b01dc086435586820d521acc34106b11ba62628b08821701dc085409580ea0252047c075011d025e03a8096812301d4048435786820d5a03dc07300f501fe039807e810301cc04046938d262f5a352c3a717c91a4e1c78bd489130e8c244468b8d261a2a346c6ff0d490a0637f82808cbf1a3432f46538d1a194a34fc7030d3d19a638186688d431c2435046dd8e121c1a344c7090d11198638786608daf1bdc36b46998dee1a62316c7010c59006e380801a8db71c0437446c98e021b222a5c6f50a951a96378854a8d471bcc2a544e78dba139a350c6db09cd0dc635183708d3f1a841b846838d4a0dc2316c69f06e10a063418280803718b400d4b25873601d45924b53806a0d32375c58d16a5078e2c781e28be716342f945fb8b1a17ea2fac58d0be917e62c685f881ab09dc06a44c18b1e130225ec58f097912fe2c784be8987163c26143d98b220f6211bc3a7046d15662ac8ba68d9b1bac3664c25892a2f1a605c41318152f1e1c08bc68ddb128401446cf8d9e1bb2611c3c906a130861d3822b0a552e8e1d38ba2983f00d41c083c9183b0d9c1a54c1b8672305e0258c16983307fc04440858176021260bc04d0539136625c84d8982b0a0434186ff0ce20862609c3a3081e122c2324085871204fc01980848c771a3431d4b4d87022d32608c35f075d01c61b083ae80df01bc00e8070981f13d411081ea981b00f45cf423780a208dc05443bb87761082605c4110ac92f5e5eb839707322bea342c2810d261a1232dc7030cb52f4627b8bd098130a74028822d0159301e31a863f8e0618fa602c63f0e0618d4601c02d17e5300601180a697ff16c42fb4b43805a074c03e8b43048d196601686588fdb1fb43ef86050fe12ff6118829c8bdb17b411c852c8ab708d458644f38ab613cc260853097f712042174bf9846a13d40f54bf789f215925fac4f503d919ee346867a87730ee42b24bf383a62d025efc23509ea2f7a5f8cbed0ac92fbe21686e18d821aaa031c6e10e061aaa030c0630002018235cc6ff0d712fb627b837e97d713e427b856497d300940f44be7809202bc0544be5846a2f0a5dfc5eb177d2f8e0248033015e01aa5f0c4f309e215925efc1f1004a02b25eec1d312d12f6e01a836706992f66122818d0422051c0564bd797aa2b6c1ce8ad697ab0e4c1c88ae697a7106c0904bd1835607c25ccc49117312f3e2f5852c979b007c0914bcb86fa07c25e4c41b0249191e3468646978f0f2421e4bc5804a02a2333c6eb0ccd1b0638186c0978713d42964bb381622ecc00e80a6978313d41bf4bbf891a11a25dec0490195122620785eb091211a25ddc36507652ee602480b5014d2ede1608bb589ea07c25d9c389016204fc0424bb1805a01f25d7c36b0d892eb62c8858d08d92eae2c8858d08c52ea60b5831701592e9e1478561097d196603d863d0c7e1c0438186590c6a042c006805c974b02e45d1c22b01512e860e4805c973f00b402e4b9d8596048232ec6eb0cb92e6e29b852c973317ac23445cf806a01b22e3c5c70b9e15925cbc1cb16912e560fc86c5972201f219dc6e50d890cbe197833b05392e4e13b827500512e4658c8502968f00b40e98b46971f08d40544b8d8b3a0ff233cc6cf0cf1047e0ab811e97170e2c0454b8982ba058414e4b8788fe0eca372c6cf0dc911ae1c2808a88cf11ac1bc84668a430dec1be84648a3f148428f837e8d03163418986808bef16342fb4b85806a0d9c1a746498c921c0431946a78d4e0dc25c1c07d17030eb45bfc6470d1a1aca5bec64100ba18de37b863696f71c0c3704619861a186419f470d8e1e1c322cfc58b057a167a5bcc40d02a6042a5bbc295067d2dd634a86de96e72c7431e4b718d321bdc3264b6f8d921c0435446878e1e1a1a5b6c58b0b3d2dae07f806896d303fc0cf4b6786160cfa5b2c3170a5509e6134827896c716342d485f28d6b1c2435a4b5d8b1e2d7237ec6910cff1bfc37e41738cfe1bea0b7c16f052a05ca5adcb5b01e5195e37f865696c3162c2b98b5d050e167a5afc58b0aea0acc2cf4b5d893a130233fc7090cfd1a062d985f68c6318c4340828096b7195c37f869096b304bc515457f8afe09ea5abc12d0252290a5aac2730b1a16cc2b2427b84e209ea35bc70f0d6d2d4e2d485f496a3156c2584b4f850a0a4c0ef48259006208c3018824969b04fc36cc037010918be31786d8961700dc5854b4b850219c437f86828e2700dc1c280868ddf1c4c339c6ef0ce5078e0dd84c283bb077414381e2969300c40fa8b4780fa2d161218b438c7e1c0c33b4b4186c62cb259fc2210a552cf632186c38dd61b0a59dc4ab03a206ba59cc02f03a2017259bc4e906fd2cd6103850e8cdb1b3c3364b33882e1592164c2c902b20472598c21501252cbe20d837e962f00c458b807d80e601f2596c03d00b9024e03a80929657087c0544b298576076a34ac7010d292c9e33487030c6919f6140867d0e1e1a02592c04301251fe625c87f8964718f4590c7010c912c7e07b829c963b1c0432c4b1b8cb61c0c3254b198dca1b3c3224b17835e1904335c6f70cd52c56255850096270bdc162c26b05892c461da83d2961f163c0dd829c961b0e9c0564b0b870a0d32584c4c71025) (ReplayFast.packedGroup 6 0x361c6c14d93871e0eba6c8c37d06f2363e2c7858d0a4d36360178d8b807601726c4c37d06ea022c01081ee99430d9401d8d5080a70a440298b9296373284161cb1b0585361e6c387e709aa207a6c3c4d709a21f8a6c2cc1700d9360e3e7880f09a6204a075c01f003a03aa6c0c4e3072618b262bc03b18ae18f26bfc3b30a020d74253834e973717ac5cd4d7d826635926bdc1f90a0535e60a384649aef0cdc0cf4b3d967a10b26bac40507221a7a222c04306b110fe21f8375088935ce09481f900fd046e1be811b03e135c6034806b036e2ca2673c03319cd35be2ef84549833050c60c4b91972202026b6c04306ad35ae1038d6989de07ba6b3cb7f076135961bb83750596358e0918d61804e07ba6afc03d06ad3576034806b01ba1c026adc2cb0245339e1c58ce697cf0e9c5f345ad836e076a2d5c5ab0b5a0dfa6acc23902c202aa6abc38106fd341e01884ab1a0d35562d085e29aa70bec192451f8a3e17d237ec60d0556166437e83249aa30e541d786b30125353e27485109a9b16a42fb4d4b817e02226a4c40f07460dfa2e4cc0b0b9210ea682c0311a09351e01881fb00f9351629a83a70a55350e1c983ae9a8312ac58b437186820dc269fc6b3164934f623883aa9a7300f469c8c109a771374317869c9a731a5435480709a6f04bc6848d109a17124c6854d3589c216ec2884d33887a111420185bb0c5a1b7c2814d3186f6148423183190be934be05c8163034534b62a483d29a570df42874d29882a10f2693c3c5079613aa692cd2316fe3442691c02d1a4304bc03d4d1f820203e414e4c598746316268ecc570c65346e096840b0859346601c8d17874a058c05346b38ca61aca68ac6a916422f5a689c1490121344623f83ac86e3304427183709a1f00bc686ccaf0dea18ee31d86b29a17174421d46998d321ab264ac4e90a6a08ac1d38237192a143a684cb7f00f5341e2808b1900f9341637a8d0396fe01f2680c40b0d3d19d61218095164219d267fcb2119e133f6011806c99f7106c0ba4c9989ea3262593c1d1164d33e60d7800f00b92c9e01784ab195e2c9c0d74c79871631e267bc0b303fe087c04380a906ee33d601281ea99b7106466d4cf38832105c67046838dca1a0a678c043073602421b8c69906e11a1e34382c499df085404a4cd180663342598c3a1166133b610a8b250c9a1a646084ceb8b7e12042194ce98b660c4c2fa4ce7817a08340434ce589f2318a671c41f083a338625684af0ac92e9e0598ba699bf18cc34a8c1099bb2c7c65a86530d8d336e27c837e99b30e6c66bc14917ad33560ff808a99a700dc1c28cd1817a07fc0434ccf890e10ea666c4030859332e2538b169993138c2804cbf809232fa660c03507062d4c1a584ad193633046314103820603ec14e4c3b881632ec23a8b1d1875331e2bb84b0873b0e743164cc5890e10f25fec22d17f9330e0b4816b05392c7e23a8b1e9983107c1bf4cbf816e2caa65ec6350c7e2f7a030c1d100c132ee0a5840d021532e6027805105391af6275837e8d0b1a1435e83d30de2101c2164cb78816052432e810a996b0e7c0a8809099670f541df4cb180860e6c0a4812916470244591807a965f13a45974caf83a22d0202dc03b00b532b627a8b2e995707ac0f781b7061e08ea654c38b040e022a653c1f500f9043e205812d021d32960d584a499470ad40ed421b843607aa650c39f02a602525dcc163074a2ee264fc0b500922e3e1d38b8e974b0e9c5d24355873212e41aa44eb89da13ac2b24c9d86b20844259852a993713b42758c62993308d40f84c9787060dfa64acb5d0a55324e20f82d302453246100850e98fb0e7c63e4b7186b22dc45924c8f83ea0724646cbb1180e2e7a645c4ef040207aa644c1570159321e0fa8bb0990b10742b24c8383ea32066018c07176131fe31f8bb098fb054c0484c7b871600cc05d8c79840e021a63bc2bd03b531d6325863f00fd31ce05f820d0e2531c600e834c98df18f40404c6d8152063c0564c6b862616cc2fd4c1187323042634c37306f6143a633c0a7009e0a72632c4e90a6a143a61ac3a118693016602807a98c70f1c1e68564963f101421640fd81fa2c7a630c64700f5317e1c184af0a2615e41a84c5d8d2a18ca62dc3bd01a931662f5846298af2c84048465d8cba193c0484c558526076a629c5bf0a0931460118068989f07fc6074c4d835e19ac3718500989712ac26e4b2f87462cba624c093188f194433c8242988b0d2c621c57d0961310625383c106a130fe2df8502987b03fc03741a18932068261dc6bf085930e605f8c368db30e1436c4c3783fe1c4a61ac03b166130ce060833d033930c619e80c103451a3e24784648d131a24347435b8a62119c25983cf06b530be205810c8e2b1a2c38a4c2d804207aa615c41b0de530a600a81ae984f17ac31440f781ee1c0260dcb1d0816042c00b862c982312e41ac4be58656306a5efc02d00f52f5e01d809097ab07e45d84ba7845602aa5ccc0b904560e9c0554b798076024a588c37b03d52c2603e800101251c3e10a8b248e13054c1618707801a0242381c4e3042a1472380c1d503ae0a7237fc03b0def18f459080928aab0e9c5ef44f38aaa13ca37ac38f182101c61c780708bdb0e9c2f646f387462e62161c07716f109ae13582c287a716241e946f18b12)) (q (ReplayFast.packedGroup 6 0x50c21e466b81a20492009c66b002606ba5e6ce89048d022e10182cb026e35946c48bcd011530a66148d789d132dec33b4e8785960bc2742c2cb02e13a0e188811902e13a06190824696b30f2c21e85d718150f2e22083cb087d2d5e5ab8b59146539fe4b7847712d939f60ab812082c302e41138161014939ee1c7839112d9039605c822b18ce356427483a70a6a14b407282650aba0cf42fb4d039a060eba648c4ef192139e61c9838f155139de22d845f07f92af6238847d157939d61058e1e9ce704bc58f4e71870e14341be843a9cdf0e4c1d54e6d8732357a735c393071e2b8a734c40b080a2a42733c4ef043e07b2732c4ef043e35b2731c27704e6048a581c47909062c0a642c41f190937ae23c8dea9cbb18fc72e4e4b89de392a730c0270239397e1ba837d0a2539763558dec9cb711e41c88d669cb317642214d459ace01ea633c3a502c602aa5d1c3a501592e261b9837b0a252c3e5c48c6681cb08ac1d384e91a8a2e8c296826304ca02ac0728319056a2c3a72bc59101ce0a7272ac5d31a99394e15a81de9c7f38d43544e2996fe383a28bc36b0a2d03de06080f6831b02d40c64cb7825632da60dc07718352d6e5b18e2896130e54584417d82fa2d6a5b9c12d16e537961cf8de49baf375c0b74d3986ca34e2683c1fb1a0d30ee0958c3a99bf04ac66f4e1d89223872029c28f00a536d624b8db49bab0af42d64d458456351265ec2051c7d11161cd844485ff0bfc65e4d9b892e366a60cc389183135661d38d589967105c6594ba7874e2e9a615c15b18552ea61d28ba89b9f00dc6ea4da1870a373a652c4f719490ac61588da09c3f0e1c70f4e51861208ea727c3870bb23936277851088a710142294e4b8596358408e4517880a11c428b8ded16df2dbc22a4e4988e635ba723c2211ad92d965b285268917103c245843c88d700dc235441388263382722c38f06c23782667c40f199d390e20a813b08850b2609982c881ef390c03480f700d5390e026804b01fa1c040374e4183fa0b1c10e81e89c7f13bc16381ec99db010c6764e3d83f238ee7078b7f1c2d2dae02480b516d534f61c88d3c9c7300ec65a4df7805e07246fb4e378d822dec216836f0a0133961bf8bed19c9300e0168c03180e377271ac341080a0e5c3164e3386c60dc209ac415026a3092718c4790765373621683910d863732717c4ef03d537ee0e88dfa9a2b0e5468a8d109a530e246944e2d806e0f246ea4e2b872a34421cec40507391c561af8c108bc70d8c60845a7809202dc5d1452f83ea0202162c2ff0b4e0b1438a85e28a5314bc1bd85289c5317e4340830d05e1354e1568dba82ef039c0bb4b5b81ae0aa45ad8d528adf15bc13c4dd98ada3762713c3170bf138962d085e49be30e5462bcc5717bd1b762cc85c30dba1bea37ec5670df92dce2058df116e601fa711c5d5088132f62d385e4850300b401d8cbd00b90106157857e807f00fc0208280985b0e6c6164e218a72174c2884e1f8bb2144270ec5ef02ca11a22cfc5730b3d1b4632986d09c3706ec0ed4e1985760a7267bc6f519ee1aa26cac63f1b29385e097807e97cf08d45f34d3f9a7e1bd2153c243054e091270ac2031b6d329e0188ca69beb0e5401d81d31be9356e20a8d5a9c27175c2b24b9d882a04ec5ce4e11853a2ff416381e8988f30d410a8c469b7f0e7c6df4dfb805e37ea707c47f076137de01e83611bee01c25d9c3a502c62eca706c4f50a6130f60608c3c9c17010c60846e18dc210ba704c21f0149381e0ff8b109c0b00fc0a68090995f00bc6574e0387323782700c49d0979017e62e805e9bff07a46fec027024537ee1b28df9872a00ec1d78df78c7601726fac365075e18ec5cf4df386c201c431d8c0c99bf102c0a4810c9683049401381e88ccb00f41b18cdf1681063602481d703aa2e24052408f8292063433286630cb62c8404a808f06d2042e006810a977f0e8c5df4df1825a042a6f7c0ad032a02a26f6c4711bd70e441d84de9866e0ccc2a04d2b86ea34aa6f3c035069d37960a88d1c9bc70e4c1d84d6d859607b267bc39b1ad9327627483871a922ffc1bf47118e221792616c04316421a5464e8092962302cc10f8c2d010e00740108b11015130b610f837306ee30b467b4d79881604ac0854c1d80660e1460e4d6d8d2a2c840218d6d01220f3c6bc4de1807a0d626efc5bb09fd37760fc807c9bb70dac0fd8500975f07e45d74c05805a04bc6024d0b814e068c0278051065d3186097842f18c21b1a59ecb7300f509fe59e807e81eb0e1c68540ef81ea09fc0774dd9854a16626ebc02701a236740ba4dd5870a0d2a694c1391a51374e0b381249ba30e3c6d44dcf806e0d421abc39906ad373635783ac94ef0e4453b4dcb8c7e1aac1d94dc98c6e1ab41d94dc787020d426e2c03506a1370e1cd8d6c9b830e541d64dbf82a62f5a6dec381069136ee2b585989b730c642fc4db78712050c0454d1d8076347402e4db58792366a6d9c395012536c66a888309b5f08bc119829c9b3705046cd4dad84e209cc0a083370baa0bba6d5c1cb0fc51c2658e8b21073e1c226d4c63f0d560eba6d3c5331a9d369607180289b4709d40d58c0a9b43160413d4d9f8076023a6cec31506222ed21e5c3cb1815366e2ea843e9b331c343694d97872a02526cac6ab0de9361e1ca83ae9b07) (q (ReplayFast.packedGroup 6 0x2f7a5d3c06710aa057442348c3974e230c0ae88b09e2f22bc0338f1711723c9469e86ab0c7e3ca4703885a9e63019c41a4f2f84560e9c27485350a553cb6437815d110e3cae1158bb49e53348c41a4f2580ce3c7278bc0671ce2049c09c8f171e3b0d9441a4f1788f20e445c0c83510b62e045ef4f0d827239c25dbc41b176d3bce09d8e71882a398a005c00b00223602331c663031539961ce863c97230574033894502ba39945c8899e9c5302dc7844b9187262f1c73884e31722296a5e3ce291a452e460168381081e0f242438ccf178e16ec09381fb172130461c083c91822333a738ca5d1bd61aac6dec63f1a8d30466088dbc9ccb2684719c4e31a0d02de10f81fd016d380e0168ed29bbf07ec769469d9e1a1a7202cc18900b136261bc84429aeb1b94779415d9c0e057269dc167015934ce2dd84329a4f124c2e883871ce2349c2864441870e1102608c4a71bbd2fa61e484930a72174407a8e710827104420945e3807a178a5b5c3a502ce2daa0aec8f702b920be2778c9682bb019c48c8be902ba019c4a0839906be082c0188067075e1aac31f807b0252399449f415d87320d040338d3302ba20bc48e8929105a24942718d3b03e6087c6c48e0f12361aac35482cb1ada1a540f48bd106ee0df427c80270042318c1a5812506ba059c4938c11001635d25e2c2cb1ada07a41bd8bc49a7711fc1cc835f1a760eaa0aec06702ba2532699c0671a6624626ffcd431a771aac5bd8f1e9a67019c4a683c9006201cc1c083990682138c0fd8cbf024e34cc2378f1c997f00c40fd80810c8a1b9478f4be980ce251a5b5c21f03fa0b2c5f480ac920b102c0958bfa91f300f41cc8e328a9b00bc2a648f7805e074433248818b7e3b8a432c1fd1ad9169e25c836303a212ac69d8e0280bf0d8c01e81d100be30422a6c1fb053701f43208637195d02de20a813b1bfd019e03380b70b4e231205bc0b701fb00d41b38b6a816f381c033829b01fa02dc78b8880816f21c405b804906be12e443280350b1e11e41b38cbf00d220241b983ed069503f614d80670a9a237407e8f1711ed03f60188deb01fa1aac466863f00fa07cc0fd8e6511f1153614d80b700ce0d7c25c858f06ce1dc214dc06705363c5c482429b80ce111c05b8049052e0a6c65f821f06e602940b8854d1dab0b2c25e454d8aae15342588bda9d071b7c664406780923574033418d9c0e2732033c067016e012401a821f1d0606ac1b3818c9ccf01246aec035172512f61008e6683870b34670418d997e0dcc10f834d06963574621415d83f63c9207eced51bd503de01a836701ed019e05b8035009205842d3821f014a06340ae815700ce03f40d48029038603542af84bc9e4f120c1d84f21806a0d9c7904f2586be0e4c68180011e47364c34c8c109e43040c0344ead86be3ab278fc4ab19913c7603e8b7f1bc53c6e0318cc889bb137478cc6d70d5922fe45f88bd05393c5e1d28cbe9e2b087c645404180820bb2789c3991835097e10f825e9e23055c7044d1782ae345a618c0ff093230c2787c1450e653c3636785189c2703740b844418bb211026aec049016e02941008e671c5e0c440108d5c8b9b17347094b0388fe2c0a785c48115e13c2651f8129145d3c1e0978a649e0b07f40f54d799ace01f2409c813102213343e7470782921c1c6bc4f03834e38ba5aacb550a5137fe1658dfe9e03052c4fe4eff9132226c2b24efd835207c277dc1491af13be610e8cbc9bfb2c846fe4ef78bb20e1c2894ef5874210340a98d6e845305446784225844a08a259fc4f5167d37f61088094845308a414e4d5b8276356a6e0c2cb1ada07a41be8dfc980f08845da417f80fa18fc355863d16420e546038bd702fe37025e1c221178534be60780251619098619a82609a2f04cc0ce4b0f84e609d40f843398172319c113848f02c63abc68b8051074a347c58783391a5d3bce3588d429de302e4777c21f18cd3bb62df8e989dd707f46074eb79d6e1912774c025004201a2773c5770bb53b963cd860d0f4d3b8e27184fe9dc316342944edf892a3b0276ec36f0855097e0fe825e980f2ec4603805a9db7162c2c6862a9db30e546814bd382b604cc1658bd2850304b41404ed7825e2fee2df8bfa8b0b16142c385188883105409d844097ef07c45e88bf69dab04a46844ed38726340a768c2111691046608c80d49d9f12643144ecd866e04cc0cf4ecb85b607aa764c1d30cc93b0e60081f0967b04a459e8ec29d8f06fc2614ec5882a0492761c129197503ae1eb80ea968b2d146ee4eb187263ac2760c141087d3afe1d78ebd8d5618fc6534ebb89060eca75cc27304ea2ed26e8c1f31ba201f275bc6e519913ad61d2816301593ace099837d02413ac6271851a9d5f16442c684669d5b12e426e4eab88fa0eca754c5f70a613a9e68f832f033d079617981e505dd3a9603185049d47162c1ff4ea189c60e643164e9f861a17e274ecca50ac93a5603b8e949d37051c0864e9989c6140a74bc3a70b1a163c706c2351c19044601380cd02213a562058d809d2701242ad4e91859a07c2747ce0110213a0e054837b074a00a40f880a518030384741417382e637625dbc3a502ce30040924111976e0442745c40b1d152f361908bcd18a53a363728c529d1704ac2164d8980ee102c7078d810d5135962438389081e) (ReplayFast.packedGroup 6 0x149c5b28bfe974f138c6bd4ba3842a2e5a5a6c3a119dd2c260fe8e46922700d41b38068921f007c628490d8972138c1cc851a8a47148c18b85f4861f0c3c0f74607904a24342d6c6070b5924362ff88048b5b1834413424d849a16b247ec20308d523ee0588b4c8d5f11c4202842d0d861abc6f648f58792349c25784ad181603d2471c40f0792331227bc03516a60d2c2be84f691c30e8c298852b0bd6150a46dc20f1b6d235e32d8b210e0d22fe27784f789ee12c245ec16708d122ae2488c26902b083c311c5d31b4d0dbe0fc8e170c8a190c37286c3187e0dbc76b44a3825a2f7a040c02d010106f60248ba2822706f425184c081bf052467840dd8c462db2053c0dd01be029a070c0e10226316a3c4c78907da202a22cc3811a910c560548315014d115e22c845706fd17461c385d11b4d1ede40587b7089a2052452c12d00f5227e0ff8d4a913b00c476c48959062224e01881fb1a0e0dac6814891874e0dfa28ec41b04e609dc28e488387462f3a43cc5d91d81218e1088eb490c307245a4485389d20e1c6a4456384e609c41048562909f0f0460e483b81fe173a148c28f051a0a0c14888be90630a3c14682830522235445f456386660baa28ec15b024905b61b28b38820f08442778b0e8137084475c407184e609dc0ab81330239016646a88bd020e14740b68ca70c8a18fc37286ab10c2218c1ae8059071e01c41d8883b08fe37ac4278853081e30441d284e11aad0166418816d0136041c11e886101960a0c14781d90a3a329c31f86ab0c8218dc3228679006207e446d8563108e37ac12388f506420e9447e848d01521d5401c805890c705b4083851d194e18fc355803103f23b4c6c9850311f52186733816c9063041c28e865184222e5a28ec107047a23540b6809b051e0a0c28e8e67019620b40ec81c90a7e1d6228ec16d0a0709d41398c9882db026c083827504e605b4108850310ae08545da88868a0723540838503112a227c0fc851d0d5618fc03f8d73024e2434449451d8a06225444c8071113a20c2281c16d04222354083827504e6085428e81f9176a2c3c47184e106ee0df4281807d1ae6000445288d68a070e54322863f0dca1aac2818e0f076216ec487846f079210ea28ec27504e62ed4489416d91aa026c083823d119607cc0b6888311c2147444f416d9156041c11e88cb03e605b4448851d872a147458480950c8a18fc33c86ab048a06041d8451d8c961944590863f0cf21aa403f8245030e0ec20b6c09b051a0a444318857072a218404a8b210d52383c1d8887902da1472430c857029221820b6cef302d92e061d38b0d177a02aa46ac20511a709d41398d688137041c11e88c30406026c02488cb851e0a3413a827303d207bc27a823a8ac70724423409b918609d4139871303d2026c064443d84ea09cc6b5417f96421aa437a4107915e10f44558ba7020e05fc2b18cd310ad158e08385610ac6154c2ae817f1dfe232c355889d871e383c60f889c9197041c6de889e918700dc5c9417f820e227c418836502fe215c13a8277006e00a401c8c4f1146350c3568637167105fe461839302fd230e418883983f61bda41ac47f1bc51bde01683651a0505fe43f88a2820f0e54083817f029204a437b81f304ea09cc018807b0c7a37f40f446f7820e05fc094807f0dee0e540a4863d1642232c04846f782fe052408381290c7a2c846788df1108d05fe083883500861bdc4618839005a0d840bf4839914a20e2461c107106a1bdc02188a5179218fc60f86ab11a60d7c71548a5872a2434093807f0c7a18fc59086ab012232d40a38b811c1e230a37bc8350086041c1ca827504e607cc0fd88d5121a049c0f4803104221bdc03d4835820e229441a88d5107207ec67d4835914a041c4868bcb0c7a2c8441a884719f700b41b2817e906b07cc41a839504ea09cc5bc821103d12f2e0938bdf1069229608388a50c7a2f244868127006201ea5e4cd4711a92e0613982771d892296590839504e609dc4658091196a051c452410790b6334c08348cb80723572452c8cb179223d2083c8a5072a041c5c0803b10692e06590827504e609dc0488093028e084445ccbcb0249041e083885b114a2c841ca827504e620e401d8093042208240f448a59172216c0838f0d1149041e1ca810719f621e4127cb81072a093a67dc149072a09d413b8cfb006600a401c8091164222e635488b9072a383a67dc8b9106a30661ca814917ae2c84127c6a91c1d041e083827504e609c460c814304120bac12781e8980f1aa46f1487f84ea09cc603451d96421aa43258b7b090611e4446887f0912221c2718d4306ba3042083c28d0522041c0b68149072a09d413981fd181e07a40f7888704220dec270837d012a194459086cf0d5214741d88deb0bba11bc234887e974f22ec4574b8196422c743834861828e09cc13b885710c20544092841b10fd2436146829104e609dc08e8cfb1cc5231e67f863c918709cc13b88d31792243245dc27504e608046b448b184222ed221ec8ab115e230c78b843d06ca2e9a21ec8b11e62216c1c780671a4a22ec45c83810792121c2078ccf087a049c5c085d50906231a792c537066a17ac24686289e2f381c45748c3915e0a3414884471e2e05c446188a51e4a2e9e5d3827504e63caa792c27504e63cb472dc1291cb6)))) (q (q (ReplayFast.packedGroup 6 0x13a429a8e74853700c414d456383f62ec22aec3a30a662f3a2acc2b916d9154e01a81b50b9d0c9e06c80f2856715d4159827a81d303a46d242f786ca350a13bc1330245095e0e88de484ab138c1d086a6849322bc12b81e184aa03041b38c3d03c215842a9883109f612c40fd8b5306ee026c3af8249161d09c613982770836374a12bc8af10fe078445d829104ae22541b28d0709c6215212bc28f0506077c04d85610aa6212c0e888bb052212c425587e284ab016445a41e1916a016461c885a8137026c0f988d303c2026c0f987a30a7d078645d81e1116a158c02c41e181360a440fd885a8137078404d85a104ea3c54148424b805a1b1204dc711013616840f082710ab2019c12a820904963c7427d85530ac212c4255832709722032125c4fb03c21684033827104ae0964125809b0a7601642ae828d18ce17ec104825506ba126417b86270b2612ac66486e30dae1364193c86f1c06211a17bc35d04aa16ec6ba8e9884e3168438881e11622019c12a8271105a169c4374271813615640f085a100ce095413882f7108e0d9470142f786be1fe2138c4fb013614ec0f08059067a05e42fe85590b42019c12a823d04e609c41ae8e03108e12e43fa87f30fee0bdc15083270d220bb433f861b1bb21ffa388c8ef03c21684033884b0b4e09522d0c5a104aa07843888873117638cc14846ff8dfe2ec2388c1e103fe078413a82730e26094c0f445a184aa20c42718d0700b2078461c85a1105a37ec42b45a1906209543d085a110ae21bc255871516ea33222d0c89506ba16841af88988b4300c401a883104ea09cc03e86450c7a1b945908cc9094e2d4c1bb8b93007236cc10881f084ab078404d85610aa6242402c883109f61c4442a80c10b420954258875c8e23026c4848711110e0d9444a4711813607843888e0711451c4604d8dfb1211168604d890900b207842d08563110d168602c8c27112911460168ec885fb11d422942a79d6e2ec204ac2150742312201fc39309c61b7c36d85850dce19ec59082150e062cc404a8245054e0bf40058451007e169438842ef8726138c2c28b21042a1c0c5988095048a0a9c2d082fd0016114401f871083c3026c46a853e81371e9c21e829110fe0a0c147882103c21e9c2b08553013622bc25581cb09621d5a04dc27504e6026c42088e900b202c440f889681370a0c14781e10ac2154c1398271039612c4585835d118600e404d84ab16721ee431a863901062dec33c8505048e16ec18d82ee8137212c02c80b1013636c2410c7a70f4323542b0855309621e82409c1cb18911e9e3d38503102621cc42b809b1a7e21ba40fc8b11941204e04d8b9690230e5437b47a78a0621fc13a827311d2225c47288b11a7d1e9674482428f47140c46547a186ce2c2a3cbc13d0db11e4e0168d0280c7018c1d846bd895e1af23c8c04d00d51cf63cf873d0f4d1d8612d8c55067d09461848251067d1d1e5ab89a3133604ac4cc410580aa04123a1c0331b6d13560198b8a89a73c1c52044cd94ea04b44d4444d87060d42182c44d060a3892262c4c509aa1e8a262c4cd0f2213143c944cd899a134c3d042ff8e1a0bfa39bc02703e1134626887368e7f0dcc6c4446986e60dd4234473d8c161ea2374c15d12b518962c5858d0c49135e37488130996135c3f246e99026208426787e689a31ba426888108e7317fc3f04737901e2074265881e89a3134441044d58f4a13243cb44c789aa1f9426387ce89ab132426a88108447014411180a48373014405241b5837206d239ac35f0dea1a646e147339d2a3a0a331c1490e12198a38ac0430e291c0662f85648d1300dc1c48c228ad304e4654454580860d7c6b58714864700846274087806602bc0434315874e012411b806900d60c540538e1885cf33c46e1844b07590b663408528849b08845fa423f8e8e08fc3a185690b3108fe3a387010e8a1d1c39b82af049a08fc2cc41b5836a00a211fc7350a8a159c3a482e105b20b9c39d87390ec21ccc11f8b130d120c8a39bc7310e8e135c39e83451b761cfa380cdd90e6d07562d785f283632d2c10b4165874e2cda075c0ff187a075c0ea80eb02ca057c72b8ea30e0103ae61e80ff01823abc0d18be5065601a40758700835b13bc0f640078362001c0d648f9881601dc47c4b4f8a9e2d42133cb4f04cd1d8617b82f90ec1361e149828503b11af667986bc9a5733cc6954d81872a235c7154d7f89d20e8c64b4d7b88fe2eea6b9c4f508b1301e6c08c069ad71a646c34d699e36378a5fbcbe108b118560138124847308e458645238c2a148a412c2d317ed181e1bc837b0b7116b630388250b5a201a65ace310d6632d26aeceb501952cb601781c91659181e2ee86069a5f08d46974d4b840a392a55ec47f15791c0e1d0870281bb0ae406e4563827a158a40ac38b10292c2627a8b0886b70e8c1ad465980ee19621b8c39906e1349e2d7837e80bf00bc02f4d258836059c5df4b71808617ac1d1852d0a4e08442598b708ebb12ac3ae4cff873e01d4590862d002232d267dc3411d412e6e1d18b9a99df09fc322863f07821b943558d7e998b08d40b381bc98b70cf47674c5183961bd42558f191d59235e35588d70d51309e1ae8c3c974300bc5d04c1183923632212c6ab084a378a605c4e30d0633225e5c55f09612f260fb81ae977b) (ReplayFast.packedGroup 6 0x258246ec0bd133523660188d02915b14dc59f42c3858631f205ec0bd153d210e08985308e071514499436d8dea12ac75240bd86da02f45ff894086db0db463a8c1f01910db651e8c75019222b43818ab9108628fa00cc01906da3132421c04309ea022c515835f02fe34fc1ac8153042212cc4708a448e0722b473c870313fe01d44218aa9154e236446e85cc91b3236435483af06ba2c2c2538b7090871c0c42189ff98ea27fc5038c45140923762058bee8e0731d438148ad806631d402c820f1952049c09b8a2b154613a440a8a43115a23744ff8aab072a11f41d886ab0d521b043848aa516e922b62058a09071e102c02c88ad149611f41af86f507561aa41e087091b42207c5224a09871e28241af847d109e0eaa5f8c3670e6d2a8e51f8c7507162a8c421c04310852a8e503835f1a86072c358862f17e23ab2381c70315452fc62538bda96e307dc5f84ab998ea27b2552c81f1549280e274853316e11c0e50187031571197632e8c2e98eb2a7c5ff80af1281319e2028471085d31161a086f5188a1aa262ac58f1dc131261048db6988b3a545f74c179e5e044c78a4c1583a237ca5ffc02f1a1a28fa5c1c5eb101d23d629988f496eb36841e0838b08d6144c0938d3290871e9c524441d87063194420822b074e3cbc0b2881f0b562d746708299050e0a4c20e88428dd318ec69e4581807205b2137c0670dd22582136c133059639f200dc26d04de006a157c581055e09ea0ddc1bb16b92cb66228b5295a7054c1cf812d16450ee62be83b895a31aac6bd4a9f84061c4a54dc0b10f2d284e1e08de69423010c1cd8cb7000a32c2385cd0916e91c1667488530d01184e30986ea8b331c2c382867f0e1a166413e85e493832ffc69385f6926b0d8459644dd8956137437a4359871e0d6437a48ed8ae60f346f348af9b062d7426b484382e219f241fc129038f31d406f406b80d6071a41dc39b1c0a33c4592814f1829071e0fe8a4e80d727040fe81d1153601ac41f8843126a073c0e38c2712c501ae54d89c103fa01ac47688c11426073c0e38c27158d01ae54d8c49040608140fe81f300d600944d4883b06be224c44e8a10907701344578ac511ce282c0188893182e228c1ae846f183e040c56083ff08fa167452b406b838a2a7c41d80c711260d7401a806a9077224c1ae883a953f00c403e863f0d561bd45624a9b989227040e8820503fa07cc54d896715a601240188b8f158a02d41c7835f153e2e0c23f8c1f15a12a6e0fe8c491382074462a8963158e01246a38d07171e18fc1b580b50d562a6c60f8e0f158131561af88929893080c0fe899c984f05fc39a8d3f01b6309a4e0c203040a07f40f98c49138226ec6ff835f1371312610281fd03e631247198acd00623b4a0d8c3030361312610281fd18920d7c7198acc989308140fe8c48989f0b2c0f84c499c662b12623c2cb026639840f84c3f88ba2ffa613c3011829308e621834c96fb00b45be808097e3138c2d0850097df022c5154be5825e2d425e7c14501060bb23f1c5910fc50d6634c8358975f271c2228990972304dc654487f86fa34c240ec4ef1039125e0a084968c3b082c71043058c020c122b8c5710c391e8e43f87a29717008463c4b7187362dc25bbc36719812dd61c98f2696b300c46ef46b782f22e422c1c153145503ce2c182ad01e6195435b8d2d0c612d5e0cd833e84b702a40c980ac84a3096c15a82510a612d460a88b22969705240bf48c388fe230a5a2cd9500f52ce675e86f4966f18dc5f946bd87061af2589c28916ed13de1bb84f68c2b13bc16582050c2a07ba40ec2cb040a358a407c1bf16ba149a3fec9f10bc627e2267c4cf0ff91f8e2c583f88e6f207c1c1834c898f131c40787e3099e20720e0c1c10981048e39b8122962307e404a821500022d124d4c23309ea0b1c0f8482586ce00d4472838319820f341e38b5306f233841698615104918665bd86c108fa16fc76e8c3e84b70ad412d8618807f00fc74c48bd88360e9445e430986160c2405549998ace182c2cc461d8c3a156206ec57301b910fe1e4843e92b70d9c2e7451f9a4e147a33eccb9015915be33e856e8a5b009c5da41bf8a4e06fc29648e999b62fc2472c3830695232e089802891870e5446b83b0913316fc23e889885ff0bfc36948bb8b223a8a031c47d00c6314a45cc4f51e0922c60b1819e91470e546bc4899975e215a44bc1a903bd225640b88190c1a2002443c3c91dbd125e24b8e2290b7359c65348579ace377234ec3371155173659084e30c5a004459843cb89721a742f143c587962d641e285cc90ab13bc1028e1e8827104c72f484786ca224a420c5351a9d20b615d82bd07fd20862e982051b4d207e6798d7e901b07cc68147ff835208b4717406186ca01823fcc38f06c2344237ec137041211aa17cc2f90df91ace1ca80910d6638aa3fbc6c10d3e34d421747f586ce03ae24780ea8fe711c42028dcc8f7307e466486df0dce2c843238b31000237723d3c35f1e451e860fb86d68ebb0b4410e88b882ff05fc678475789de0e2c1bf4715858636fa388c1eb03da06ac1668c628e07085469f46db88e21f6a36bc1d3188d1a9e142823a87572fbc1d5467b840e38ba30dc38b040e021a2fdc03b1b16192459845a1842a1b7c37386e5007e1b6c33d86b10e0609143048de28aeb)) (q (ReplayFast.packedGroup 6 0x1e9c01c85451a720d7c6a186ab0c7e224c4a7895313de20c435686370ade25ec19c807c93df030407f891292a7329c4f780fd1285253e24a8c1f079221e44a6494b974a25260128eea926b080449a43c582820f12212ced5127d03de11e824901ed01f605c8031084a25fc10f8e5d00fa229449f81f3178924d605c821f06660992498c415092d24be08080f91811236e23f812f1a89229e60f892a913f31747364837932603f449346f1859604922aec4e90ab91b860fa80310c3311f4451405b883e016a1adc04316421a54049835b19e1018e23e83b10d56018c30c84a714251a1637889be8c7306a47658efc8647176442042d3864633520a9c0d3024901661af80588263101423886e11bd9037e03389f4817f04c405f86d880b3022c02c405b85a61a1202ccd0f00b2037c02d81530c720e246688e07126118e64fd8d0f1552254a0a9cd0f02a6016c02c838919a224fa0a9c05b01be01640a980851a1e254a0a9c05b01be010c02c8389017a32d43d38a8114962a0a02dcd0f02a6016c02c838919a2381c41b415381be016460f894280b72d2c02c80bd010a18e402187a70dea05fc3568735028e054c31b83cf195e016a31cc059027e037c1c4889f11f627ba06fc0df029a02f413cc38f075e1ac431786790d5619a40fb827881bf00dc06f814d017a016434484a71b6e07cc31c47fb89d2236c10787fa81bf037c02c8c1f127d1ff660f894c81bf053405e80591696037c4a68aa913ed037e02c8087806e236a02dc94f1826252a02cc059070a016c05e88a719a6021c53f86f50d522c8406f8aa7141d021e02c8a3300b61bd43548b21017a037c02d87fd0dea1ac431786790d5619a445380bd070a01644fa808703e609e2454c5130ba615023fec8a700b602f402c8a3314e2186c4fa804301be32d46768b2114de29cc3548a030ff9229e02c8d0f12911ff675d8a7480b71e5c61c805914a237dc4a4405980b21ff405e8cd31c0e016c02c87fd1c0e02f46698d81106d213e160824c906f343c49747fd9872016202dc93f00b627aa31dc2c1035909a63fe892e82e711fc05e414d827a23f202cc14d04d202f402c81730c7627ac359c385154d18ee1c780bd1a221aac360847f109e3a2a270c0af18f105ce1c78d110d5a18dc0b98caf128505ce0b9863b127d05ce1c78d110d561b0423f8e8b0782368425384e1071e3444358862f0cf21aac334863b02e607dc4a644e1871e3444358862f0d561b0423f8e8b0782368425388370d5a18dc35984e0906f072c75646b3871e344435586c108fe3a2c1e08da1095e0e1431d883712c2253a134c14d0f2e09a45b844e1926a24ba134cdf7153624ba0a6c38f0086138405e805908fe344465a8d810d661e9c35586a91152229c5168a39146a053c0a686c116421a541c283a3164a11140d9826909ea2f041018a3719e62dd2270c4e10f2f02ec3cb426983ee09a2270ca7909c22dc6687894289c31bd4356863700860d642598d5104221aac0bf84fb0f4e0e3c1a08b7102a601dc5d584e111c237dc4a74a7994f237ec4a14a7980861e9c1c783410dea34fc1ac86ab0d521ab410884b3164218dc5b8807718fa13845d58bff11c229e25ffc67b00422fbe09e8ca8975737ec4a54b71982224fa161c04305851bc65018a568c7324d431a86390cd219e4317817284d30e3c1d786b10c5e19e4355866904d115be657893a84f312ac0b9c1cb000e137c123856d054a09e41908172855705240e88d1c84d312ac1b681cb048e001c26f82ab04d215ba35dcd110d522c843598d51196a38140a786f1043219cc35d4b5587462e0a5a0ce3f1a792ce65bd8c531882186259ac41906fd1bee1d28d3a8d6b08445c0456b870a32b21e1c56b0df61ad41e14b3380ce25f255dc3a717812ae61d38aa387022a8a555c4ef040a3bda554c389154f080c0434aa5815e2e3a551c40f1781292e27a8d48949324bc0ae8942948f00cc46d4a45881e0e941bf4a438c061df251fcdc917411fe60fe82cb16811a166788b25028e0844296c52d024907365fa81ef046608bc0818ee8826f1bf409b817b81921b6202dc7f90d522c8459286951c8a06cc2c38361071e357c35686370d561b0468a814d029e010c65a807508fe0d040178d8b00b6006c0e6817b0d0928f61d18d911755266e00f8cfc8d8b0e8c2d586c481670e2c10680b31929257e1e08cb2923b0e2c2778b34907b010c65a8c2d0746276a3fdc0210e0708d40f546c58746363c599837e8c771fe431d8934862b00cc057831480ef01dc68046078746336a05ec0bd147d09be167860681870e0c29c8e8f16a502f605e899b01860d7c4498a468187030c1b386c50e0600d41c1853511ca2d4c2be83c7095a08041108c8b035a044c5aa426384161fea061c26f17fe0d7c05e891d0d8a224c4af8535107a030c10082211916099413181a91ca520f65ff835f017a2474449895f0d8a09bc018883d00b2374420e426f97fe09bc3624a098bce18a2503c2cd03dd0d6e0a3821106b5237662f89608d8b28f459c88dc884b138c039803103f6351c362863d0c7e109467d4a05874a1af24ffc2c7046207b24f6cd3f04221c424b0c205104213a41d38165046a32f45fa8e2f059a06ac08985650a62105c4e0494188ba2702499cabd15751c0e0338a490a8a27b2137c26f0e06) (q (ReplayFast.packedGroup 6 0x12ec0d880ef1056309c27a829f039e137c1528597000e24b40f9853703d6225c13040ef82b2011403580ef00860d7c6a881d709561bd435580470d521a5422284bb02fe0c0410c86710d7219fc39a80db0b1201d459086b10c5e19a4360838f068211fc11486bb07a615242038c270d3e10ac0e785bf09fa137c6ec800681df0564022806b00860d7c6a881d709561bd402386a90d2a111425d817f060208643388657017a03fc06080ef06ce1caa0d8c159008a01ac021835f1aa208440bf814709561bd435581d7008e1aa459086b10c5e19a432d801b00b20e3c49581b306ce073c27b84df054a165c00389e903e630c40f680bd05961c1c4da406b89561bd435581d7008e1b0400d80590362085c48b822109ea0e9c4a580bd1612246c095806b08162fec4938b9b125901ae0a5806a842f019c4c441b19256019c4ca40478dea1aa434a86b10d9e1aac5bd835f071e12e470584e30f4e06c47718881121a146402385bd060617943778216808b05640eb84ab0dea1aa434a86b10c5e006c1af8059008a247c4338869138613d4112898b00ea010c0bf8d510e6a11141808211096612dc25d821911c2309c33989bf039e2d041e884df09ca165435142258036016402289c30dea1aac27a80350cb603f402483a71d2608d405e814700d626fc66288e113560446089840b022200a2035c47f09ea1bd435486c906be0e3c20282fd08aa0f3c2ee85310966044c26e806b03d5075e37a86b10c5e19e4255835f039607dc13c84df04860db417c8246808b006c02c8c5110ce21a402241b38dea1aa434a823d00360d7c02c892b110a22240338995088a12ec6134159803601640d981d7047a006c1af80590dea12ac35886a90c5e2c8434a822504ca09f4492887710f6019c0ac84f513222ebc05e883d097620ec29b81cf13c2165c26f427d8036016460f891884cb229c4ef42258dea1ac431786cf0d562dec35484ab06be0e3c25c84e30f4e3b8c26c81b10a32002c2b385a50bfe16642e141b18dea1aa434a86b10d9e0d7c1c784b909c61e9c1aa8519089e002a022c4ab0dea1aa434a86b10c5e1b3c1af838f0972382c27187a71d5a243428c8047008a073c0d841d7803601640eb891f043b307c4de41d7803601640eb81b3836627720ebc1cb06be1bd425581f706da1aac3588b7b0cd219e43178501000e091c26f84e50ada0a8430686dc8367307c494407d870e13a429a82210402324471788410ba215dc08981ab00f9037e1c7864b0d2e1aac17340d98182099200dcc15003501f6110824d0d8a0b6200dc38f06be3afc03e80df0036036413e80df06be06cc0ac81d7043a13a429a8383112620c411082011922322c1268841095e12b408986c50a521874340421d808600c41af8893071e13d4110821d12fe123c1d18b9b130a11f46a28cf7025a106c49f421d80622b4c584895683af0d7c449883112f621441108201070614d4645884118ca044c40f85291df239520acc94913dd036606f827d036600c41af889300fa0e3c06c897d13060e0c10084ef0c3a261c23e8d3f1a8a08440968d6d127d036603e80df118205e4021827d03660d7c449883100620d9c01a89ef01fe030461e80eb00961cac0f187710b0e12ec0eb815911ca0f1c15783d90eca1db415180d9064e195431882f5118a03da0acc9ef004a008c583891515a603dc54c81590eb9075e01a8367160a244447280f7040213bc10e871081bf09f40d9835f112620c4018807d071e075c05e8d37044a037c49c897b10a2203420e4225966628a20ebc27d03660d7c449883100fa0c8c0eb82250a6a0e0c1108201126a3244645824d108220cc40f81130a520c4c72a422586be224c4a5893a83af0d7c03e8893036609f41918831018209941b38c3d03ae27bc02580c101fe3ba403388a109ee08947824323906200c4191893d12fa260c19c89811a7a1aac31f88a508490c8e03389f884cb14d41108201181e0934132811306560cf459f8529074616cc2fb427d83660e3c1af8ebf00620c8c05e827d12860e3c1af8ebf00620efc1db86f50d561aa431f8b2100f622946788127145a051c6a543b7806a0d9c03e83bf11ca0edc274838f06be3afc449883111d623640f989ec877f0e3c1af8ebf1126294a1dbc38f06be3afc52a43239a6e294213ecd9512a506ce018835f112601f41df8c1f07020f240d987fd1a0a07cc2ec8323110e390c2a2895883670f241c08c1f077e0d7c018807d071e06cc13e80bd168a049c094893f082a396213ec49510f108e618c82388367307c449893b130608ac1d388d903e634bc27a8eeb049a0c4422c8113059a22b4754401b817a0d7c0218cb50062224c039838f06821bd469f873506b21aa40d98589096e2c8400d883b1c0a09f41db4545996202f21dbc2190ce219bc35c83d30a8e0edc350862c877f0d7c449883100620e3c60f838107921bd468186ab03e607d431f884512ce01ec2ec81270826110a134cb5d0a6101f61af8d430d5618fc3d3800100fa02f46908d390a8a329c1df815d04d227d21dfca5104d3307c524407d86be350c354869506aa0f3c1c787a70002340c0f986ab0c7e00e469c85450a2a224c418894f12a627bc03e826901720efc4528f11127d0efe428821f097a3c542778b2b0e220b34013802103560de41df870080fb) (ReplayFast.packedGroup 6 0x2fcc1cb86330d2a378425983a709d208d4298852b0a661c1464e83190aa902ee0428081148e001c4c783a7070e13a411a820510422aac65e87ff193a09a2042c007149e02341c38081010a2cbc05d8135027203cc0bd4135800e08644e98923005e0d8c09a8de5136d02ee0eb80330ad102161c384e91a92001c042821903ba023409f816f01921d3410e80ba827f001c5338085092a001c040813f04fa11ac21f850b0d1109f60038923135e32bc3248dbe810b0e1c2748d490102001c0428a4713a502160468007010202140b784e9043a09f40f985d11c3e1d0c4db80c713b2072c190874d042e1d4213ec0070102021410e808d02de291c04680c7040a1d3a042c0851341095e1038e4e827f04fc4d0421d82a2160a040c081183e014a040c007149e001c4a3821d03ea014c0e4803d070e001c1e48363173e18d431f80810bb2390c51881291481087602981b3892a0f2443c4053800e014c53240e5914a348451540bb8736001c4b98a91155e00bc1b182aa80a7014c00380e5043a02ec4a38a3103a20d8c14040bb81762c240d9421d817606cc06c80e500a608740038a41142228c210ec0e500a60e0c021839b000e2cbc2698a4114ce00c45a84053817609240728007043a09f40298c731341014e1c18007134200dc1068c65108212b402985cb06ba0d8c472884d18c5014e0038a41000e023445b89a104ae00dc0294257928e299c017825684fb001c67389a084a3052432e40e581760924003821d041603944f9421d817606ce0038a4e8177087401b81b3011a08f413c821d000e03bc256803718f202ec60e8367195210f4103838309d220545c888b718c61c442e582cd046608bc28881ef0982040c29280250b9e09441578bce84f32fbc0648c7884cb07ac28781a71995098e0968a30843b06cc0eb84e90439091663e8a30843b001c46a8205039607d4653863d16422c9410881eb034e008458b84a7089a03bc10e871084530c842408800836713ec0d980070452098c12242298452001c01a836701de23941e389f3070613a41d381651cce363c40785b119e6338c2104263874e08a427482350a56044c102870284c304bc70b86450c8619e4333832117b1006e01a801a845313ec0d981f5045203bc253850903962e5c58b82111e05091664189368453001c112cc81128d0876640884c80a7014c40f41cf870635fc40f8607082e3a720d9c1cf0365085e15a8760839f073c10b81d6843307440e58964842f083c0d841d7800e2682072cf2f01ca163c20e41cf800e29a20d9c00713e506c61c5816509d20e9c11a87a31d2e1c0c4b08d6d004a044c2a8854f0842156c22e853082ff0a4c5ae8b6482b30e04656412186fa0d6a079c4950881037e2f884f281b7170425484fe81871ad4122406b837607044ad405982660b3c090404589da2cd2003cd0f000d006e74b8158800f006c02c8919000e030c0bf804501de12b401a836711ca0e0c29a804309f620c41af8d3f06b20844259852904c616340f98c630b522102022c0df02fe030c00380ef094e0d9c274838300860234022842309f620c400d835f00b21cd437a8d3f06b20f3c35886a9042212cc25d862f164233c40a380db060206c407980c70ee61dbc299849b08ae01aa079c0ef094e00d41b388e501fe03cc26f81cb10d6207c4df40f382f20f3c2c980f307fe1e24395848f0932141c0cd89e70f1618343c341b1808a1bd4358862f0e6a0f3c003801b06be0164237847d08fe02f407f83ff0b26137c0e5868481bf001c0bf80c300860d7c65a80bd01b2030c00d8059133a011403a835f168211c406f86c1080a001c01a836711ca0f0421585a301de129c69e86a90d2a111425b8dc307a216245908b25042233c40a3804318fa1ac431787a709f620c400d80590396137c27385670d1a20a4412885e82ff030c02187a7003601644d340c3808a001c00d835f00b20e3c06181b1006a0e0c27d883106ce23941e081b3075a1aac36081cf02ca05fc66641cf90b21cdc4c941b381de13a423e847f017a03f441b8997074614cc5c141b1806a0d9c47283c10fe626240bfc42309f620c407e83a70e8e21745bb40c3836200d4022800709f620c400d835f00b20d9c07788e5094e38041e381cf0972350c0d986b100ce030c317899708fa05fa0e7c995111628144f241b3800e03bc253801b06be01646a186b10c5e3ab40e5899c83630114003803506be34f4358862f08e2006c02c836701de23942538e01134e05fe1b3835f09721e9c7568809007207141f6895a80b733841a44045808a016400d8918808b0114003817f008613ec418801b06be016402d80bd196a307c43e89db006a2fc202dc0590036010c27d883106be307c43e803506ce03bc4728737095a276c63181b107661aa45908c7d00b626c20d8c46f08ee278429985c50bce1dcc31481930f6d05fe0228043003601643d3826482b30e0c274820511b9011600d805902b2019c0224159800e056427d883100360164022838301de307c257887d12c10566003801b00b21bd4358862f04ca08740e58ead094e03be1c18bda808b307c4c84007800e0112035c3a308da0df42984047994a318a022c05900362692003c4ab02b21bd435586a90d2a1ac4317866900360d7c02c81d7008a011c03580431aa21cd422282110b12))))) (q (q (q (ReplayFast.packedGroup 6 0x14d40bf85490a5635c40638023009605d4378832a8a932d740dd87908a8b13340248367006a0d2c1bb83730a8a08d45c0852b02263b0c4654545970a14d62538c1f1c02152453581f709c633242a286df09a614d22a4c9d11c662bd22a3cb9709ce08440d38c4e8a8b07dc2718cc90dbe1b9c323807f0a6b271425c87251c6914ce0f9813d08d50e762718721073914a61088147188d004e6648c0b00261b8a292c02d18c1146e02087748a3313d45c782350bda00940278b811d0a2ed2287c50f011600340218c3b1509143e66e812711f90cae19581450e8e1cba285c015162d02160968084855f0ac4157806c899b133453345078a0e28620cfc395039a2e5c65384e708de084431e800f034e07ac0f88b2101220b6c0a382d5033d141e1ca800713922ba424c8b97194e139c108863d001e069c0f581f11642024416d81471aed13ce0038893139113a62558d6889cf07e40e58d40807f1ac401f86a885df0854758403f807e19e436782ee8993138c10a83a10f722c44264851a89cb194c12a410f8956072c01881f71bba2c5c5cb863d002a069c1088b1d176a0b04165810f1521137e10187bc89bb18143e385710fcd115e09a8ce101dd11062fe845f08ae177422082c289b30fac1f98dce88bf17f422f44578bfa115c16c44cd800e297225dc3a119ad12de05e8aae8953001c00d8a6088f707542f985b106fd11de00389b888e7001c526445f90363a7c5b1845787da2252227c01b14d506b66358e27035911166df86d11de911061df855888570314212c1dd04321d6220ec20b1c9909063ac876b04821d8a1f6c5f90be60a142a78b6c86b30f541ac43d386be296a1e8c7750ef218143be43cb86f225021dcc379177902ee09580ba81bf0e8c06f439987320f2a1acc3a506b10e3e2c883b882730e3c09c407d89f201f21dfc36711d90ede03a85cc87672c3c38843ad803623821cbc04d0aa5095603a8254870f04e456b839f14290db656f8a870e12285a1afc99f025a28ba071c3ff09a2038c465435982c61a3a1aac0bd15410c4e081859d1b090c0e07f83fe81d303a41ec404180820c0c1898f0b155d0cae10e8f0114010b0e40b82c310310c8e3f686010c161fba189c47b08e62ab2181c483157a11dc55b42fd88e2279a17ac4cd14750b9e3bc877d0bfe1dea16cc81b1032180c4004041808229b2161c5ff103509e63bd87790c1a1daa130c79b0f2a09043cc41b18fda1ce43ee417786322702059ce5702ee117c0df40538bd612443154041960624ca00dc05314b201040438041041e006c0598037036102ce02084fb1062083c059838b09d20e8c1bf84170a6a31946c786bc8167006c029894500a6296c020820f0036014c01b80b3036306c413c40b3806e2fbc05e820f08d6049c1c580b3108216ec1b281391a221aac35686c10c6e319c13042ab85561f12040c3191a990106040804085571f7c30187e0854b2d1c3ca821118d9059601d8ad28103006c02981651242212404084fb10620a944b18ca70c7e1aac4298e7b076223d473f416580a6267c1b28081070e014c15583910aea0b0c0b2813f1bf6282a161c4fb10621e4c09f81f311ce176420942ab8102014c4298a5c854b15d40404261805e098450c42a396fe128a150c39116de0eb20e6c03103990a7e096840b0cb10a0610283830e2238bc134c02106950206040805314b504fe1b28ebe81030a7c09f801b04d2305c14083a700a60d940e882a108fe11f405e808103ea2e5c75f8c8d04220da401c8c891d6a2c345448147025a1962040cac30102295a150c2a1194e2dfc5dd42a186ca014c5618383165e29ec6e584a2853f04fc00d8269182e0a04029839106ca3afc526428180a6258c653863f0d56191433c81f5109213ec4188b97039608446f6828112da0e0c4b7881f1d023aac05e835d18e23ad2054cd5d01510a06653863f0d5637b44b686510ab909a600d826900a609f66fd89f084d3014c4a2426183a2362a128c03b17c9093e1b28944845f05b41b286e8806711fc130401b806613ec418801a842f397465342018292054451a41d788be14c20e6c1f51145070e06a802880d7120c23c8ae8806700cc020c05314b100ce02981c3006632a40938041113600cc27d8831183a307c1b387370782285c3578a188083070c035805302f600cc70a80bd09f620c41008815040e0e2c2748c1d01de04d43888ce1046608bc03e85cb059a040c012851112b6085c02041c383ae01ac27d883100a6031c0e6889b0385073605e824f183e081427d88310706188c0e1887111e61b8447f41c3826a0d9c077820509d2070c0e6424f872a26e401888db0443307c560420191e6230c46641d789f620c429a82210402093462a8c8b02262cfc2948c690b6604d467041cf872a2b041278a7a82f700cc5c8406b98f601aa06cc2110c7501ae60f805314b2014c52d84fb1062036407f836701de123c25784ad00d622ec0e740d980a6036409f8a4d194e18fc3558ded14b904fe029899e82730e441ca8a18826b00d41b383c711c903ce1b18922810314cc2e9869c80fb08145034053810208f4124807d00a502ee1cd804304a102161618709000a31ba040c053010a020400380bb13761fec50640bb8102021405d80f3000e1fec4f940f3870e001c274898f124600bc6a489d306c6) (ReplayFast.packedGroup 6 0x8960038a62842f0cc4194829c82bf1e5c52789a102be006c17a8bb90606057c0c8c2f50922174c19b86250c5217a446a845682b712440ad80ff1d9904860fc8c2b04c617ac248839b05f201fc0a3863d02421bca0afc19102be307c564415f8322057c60f89d082bf06440af82f51772085c1128c1f15e5089619787b91622129c0e28224865f307c5104217983e2bd20c8ca4f02be0bd45dc8bd3146229ac52c89f314d2102c1a0821682bf0db417a84f502be0e5c53284891a92064421c88aa82bf0db460f8af681670e6c1ad405382be123c51e83a301660cbc2ce8052872f13d42478a3d074617ac44183370a4e06fc5b480530982057c2ce85611b5d0db617a848f177229a44d08a4f14da29644f981f90bd630ac1cd8a31025a13d403f835b0c790bd60098c7b05e90c960038ae2862700c429742f58026307c01a80ef06ce03f425684af11ca0f041928a570626279c4ec888f111a2784357812705ea321440e431380360c4c0038a1f17462bba192c36701fa03fc24c88bb064a0d4e07989a0864b006c1d480ef095e12b41c18135183e13ec1928831000e2ddc2b284eb149a0f4c2e2851103e601fc31e863f06da1aac6f68ae717462862192ca4f064a27ca193c04303ea072c04a43259746113a18cc39310b50c4e00d830396022e8c51342f9918e01fa13bc473149d004e13b801308e50a960fd850b16e509de0098a4e84a32e746eb8d5a849f001c4c6421789ca1c3a0dcc39f037101ae57082171395004e03580130427001c52f41b9805a0942035c1b9183e06e40358013099a307403283c10f2e02f46f580070d561aa43608203011611ac0938b1f06d9070601b8e14837301ac0ee81f70396137a0dacb0b1b420f041ae83aa80d7004c03580f3800e267a035c06b002613341c880bd08f2216a042cca70c8a1b940fc81cb172e12ac123850505f2136a035c06b0026133404280f302fb001c60f89c681e71334009806b01fa021402a80ff000e11c40bc8391139e263424c8ded03ee072c35886a90cf21b241218247042603ca0bac1cb09562f2207cc9cd03ee3c7a079c78d05520c940be869108a6195c19340e189922b8c04cc4f5033d02161c8885b06ce13dc23880ff01fa067c60f89f480d7004c266808500d6001c4e7800701961c7c05e892108f237ac3ba86a909262c844e38e39073a263428c89cc80d7004c0428007019613341c88099017a25bc035802d10ad02660fc8007072202f423c8e3b10ae1dd4016849312d502160098099010a0382073c4ab19f1038600389ce810b004c04c84cd12a20e4404240998026133424c8db5000e0e4404c835d075e1aac31f8ca703ba271c0e586da81ab11c442d40998722001c04c800708e2093c405409992d6271c042c1f90ded019605780e0809703a406a401394d201940a6804b00ca07dc00983c91b360212009c04b03ee004c042c9d912f20a6c56e401380ca012c0ee821903ee1ef424c8175002627144e880f301f208943e783450fa9004e02581dd043207dc3de8065066e1f1c24c8175099a1c8c00980e70fae112c3d8808512d210ac21283a70132055c1e982a4810b126419b8edb1806212c4b8822501f21f540428345093a0f0c3e740f98852109c3ca82e90fd1039e0ee821903ee13d40738b470856089410883a701d214ac1ec829916b9039e11280e907b203e4073878302fa1ec2009c6930026300c7198ada802725c44bb84ab0062101400941859b4203a62a88bca81c7084433a404b80ca1e5c0254085878e318c19b85c71411012e1b3808509ee019407f81b9030a0f1c01a804b01c63294112882d1c35038e1b388bb006a038c03681c1098d038e41681db051e06a40db8e9118c5012e1ee83d90096038a042c1f706ce13dc0dc806518862d3c2668c1f01fa06141b3803509420f1c07483030ac20d1c07f88bb062633941d489a9036a266c6c2859d010a0b2c13b41b58b3e31dc6ea8337053206d431c81f102322da2189c49d0ac203fc21082cb17a23754036899b009a0b2418983b9047502164ec8add15ee289c0428a9683732e141b3803500ca03fc0c283fb08020efc258855f094203a20c2c49914d905d60ee82190fb50196520806502ea13340dc8e2d0792077410c8353076a34a418c8783030a050c3ca431987ce1f5c224844b0fd61ec418c8e1283730194266839703710ed60ee821906a61f6a1cbc1dd072e0d141124397843207741a987db08ea29921a9c7d507c20fd41f987d70f060ed43f341b980ca05d401b8b0b1b9e0f1c0ee821918861f3c250849d01d21f943eb835314b103861b38c1d0db200dc0248be312262ca46b881b501c206e2112c4ab1b5501962668175183a00dc1b38b0b00ca15243bb822507e20f741f5890f00de20b41cb81da844b1dcc265877880cb290460e81f70782307c1b380af16160f1c01b8385165a128424e80e9044a2b5403281cb0f9e1f5c1e1c3530fc901960578c1f07820d9c58582251442054401b80650dda080c23580e10f69089628789f282eb05d406582250a8a248a112c175019607743ac8bdd02ea07e411243b5876a0f0c6a9454583a614d60ee87588657138c7324175899a307c0ba83c114ca26840fc817f148109fe0d384e682ff1014097847504fd05d660f8367006a13345c2834b06e60dd41bb8545018e)) (q (ReplayFast.packedGroup 6 0xe041d3836509ea2aec22c8403082a27244d684791c62052c15086b10bba18bc0ad8530846f006c5d2801d017208dc1c083c9092a371c5ae827d06fa13c4663843a84fb02e46ac8b99070208ac1d38d57184214c429b83ca843f0e040d9c4151575043e0308249021e098c07980070366087c5308249017a001c01688b317d2298c714870a843f02f40038a61000e1adc52f41b38366001c19c8693043e20e4575421f879202e41098b5906ba087c1c0834b003a0084595837b1e09098e0038a5a84bf31ac5ad85d305e107fe2e981fe849f12b425783c907061f8c2e48ce080c301842394245891a1502117c38309de08144178d2b19e622a202dc38309da326c02d406180c2077a0ffc53918b501ae590806a83bf001c4a240e18062236a035c15100d603820bec133066607f4165806f05d615ec0be418d9c6625320bec5db09f205f2035c5171b2d0186030806a80d316d40344161879a22fc2588557076504c60d581ea81ab37ec4c4406f82663a1a030c10f1c0e043c124806f0d6e02f4271806102620d0405c8393067207fc06a89b30bc601dc34b40d586c211c406a4131849204c40874139866602e40ab8d170446347c0b08023059101be703813900c206341b0815d067224d429c806f01a906361b0815d01aa11c419c89e28273381c098c99f00c338cc1c98061178e02f2030c3330172001c03c839308460184098820b043e13bc3ff825f03be0a2c1e9828117be0d746d44061866602e468b80ed00c104c60038a8b05460bda087c00704f901ae098810f000e01ac0c64131821e01ac09c8245026202f40038173045e098c7038007135a27242058d7b0d561b04482842f139e16ec792422f9c0e001c4e481671af61ab431b824e8263101405e800702e60e9c584822f028e098c0988e07000e273c1b28537054217745e14263825628ba117c22b074e02b401c822e849f08ac1d38581015904c62df813080d7043c09c806b0179091609c801b017a001c0358e07139504e64a581391c0e269a112c0b903ff087c0fe8bc48343087c78a80250149067e09981a082730d9400380b903a2067c54684a3053e19040a38637027205b468c8ae6833f001c05c815702723bbc5734139845e00e4704410f9bf6043c09c8847049d056e25981d11895043e61c810f02be306405e413993f2006c4fb4121943a006c50d410f8dfa37ec4f540fd83fe093416981171781018617b86ad0c6e0182070c40519fd03562f186991cdd02666a3863f0d56191437284ab1bb6383a042cb210d520bda035cd230c7e2b42034c5b706fd014e031849b0a35013602680e10f2e03ca026c08500a6018c035853f0ba60e0c19b809b009a050424b82051556104c179828b0afd0136029806b0a7e018c03484910ba60cdc01a809b01fe0d9c07788bb08ae239428485e90c4e16741ee82b3009a119c0c782f280d30384035869301fa001c01a80ff06ce01a442d847115ce026450c406b80a6018c6da806b010b293400380e080d7327c029806301c2006c0358c2b000e1e5c1e980e1000e006c52f801b03ea01fc322862f0cf20d9c27b8179172e021410884b3075901ae09c80070bfa1e5c07f836709ee01ac2838ae480d7001c03580d5033d038652c80e10f2e2682070c0fd149e307c0298063021e14fc2e983830242056c51089fd025a289425c81cb006207d418984ef040a1914289866d094e38040d787bb034e03820adc10f064e29aa090c22500a6018c0ad8121159508965278c1f021e08941228a21064e2bd2122c9f30062010c56983271529043e02980631b6a043a119c2b305e50896527812180a6018c0908133066e043c29f85d3040a3a1a090c3811261043e64f805300c608940878a6513e6006c0908a68821f006c087422580a6018c11289f30086329c31e8b210489089600d849902660cdc1b38b6909ee051c653863d164233c42a38a22821f2be40878af0837f001c4e34069800e01a20cfc36709ee001c60f80ff033e285a0becd61192501be23e82fc80d3285c00381bf15c50136034806f009a076a031c54300361502029c053149a001c527805381fa05f403182330036014c60f800718f608920bec0630036014c1198c7b000e00d407f8c1f02fa06fc4cf417d800e05f44e6423384c6018c07e823318f6263a119c3830465098e0318c7b04c62682132c5cb0a21098e5d183830036275c119c1f503962e5c10884ef040a0992112c98d142e287423e8318837f07d444e835d013105f63708ae281c313bc1028caa80c70384031821281c329a4031c797183e0384031847701fa014c070806303f600c40038a0b0c322b02070ca4f00c707dc02980e106ce03f40df817d000e018c1ca898c81c306fc02980311132329c32286cf000e307c07e80ff01c2285a0dfcc1f14ca014c0fb89a1194e12ac746864480a71e5c0294191800e285a0afc00713e103e60038a6080a7057c112819100a5026610a8ca7169218f40e28b2100da00e4598405380a611cc0af405382be084c0af82f5013207dc0038bb9139e263402989cd10da168407c405390de30ac2f583a306ce123c5dc84f516aa220c0df8b5304660dd402984688133057c17a8007177227c40038a63183e001c04c8a5a80a7014c62c4099872a03fc0fc800702b60d7c517807f081618f41db809914c1) (q (ReplayFast.packedGroup 6 0x3a4c0a384550bba14c408988cb18023262025c03900ca013405e806b000e00fc4c6800b03ee307c0df84ab03962f344e7847f1a4a12344d6812b00720d9c005801b09ee01240328035046a3a4c0b683ad02d2044c4658c9905b6012c3ce406b80ca11da01fc03f0016006c109403f81b600fc071839500d60734653863d1642191433c81f909ce072c007824703020242035c00700ca01ac56040e381b60e5401c80f301c611fc1d886ab06ce307458583c1094e036c23f8423000e0194101808b08d6053c0938e3681c700e403280db000e08841ca800b003600d470a820301162a1c1b38c1d03ee052458581610396038a07cc007007e296a075c4f508b2296a06dc03900ca013405e40658016006c109806501b603ac04c80bc81b7036c01c8067183e064206dc065000e002c77581a9004a069c06d81fd0072078408980eb017a00c425581fb11262c5c451835d038a133c24185cf0a6e23fc08140eb80163bac01289ef0071039e7748eea81b707f4163824c80cb00e466980f2807f307c01c400b8072307c01f8325007e39ac0058065000e00e406d80e70c36271a06dc8f3070600e4033804d017a399c23c8adf074a036a073c03900ce216c5604065800e00e4005806700ca00fc5708e33138d036e0228456807f00fc07c408783f2039a01fc007072600e40058067009a02f4070803e80d700e402680bd1c7607d4239403f801600e401a803f09c200fc00582050ffe13bc4ff88710072019c7338049006a0d9c22b810311ca172c166895b055e328c176403f8072002c033804d02e61acc4dc89cb03ee13a2005c26301f2001c01f800b0072013477c8039009a22cc07b403f801601ac0af80bd0726001c70786a91642021c01f88db00022cc45264087817a001c461803902f628ba035c00b017a01ac003803919ce267a037c45716ee172c137406b8726038201fc00709f620c401c8871106a230c35489ad00d6272420d8367026a115c5bb805b0b960b3c2dc84610c29002e01f80bd00720134060800700162bac0378c37139901be003803903c2351c31f86ab112637b41ae80eb15cd002e109803f017a00e402680c1186e057c01f800b017a00e4026847103c2001c06081fd00de350c1ae808703f603ac4e4408788e2138c00380bd0e36021c2558732810f341c4d68bd3139101be01c804d03fa138c1c9800701821aac3548b7b01b62c84043806f1d2a0d7c3908c1b0a76051c618400b807e02f401c804d0182378c35586a91642073c005808783e62dec31f84e3000e01bc043400b9bc61aa459086ab0c7e001c2058e9500160024390871d18fa229429d8491139101be01c804d066601bc0be8133059635f42dd8dc105d613fc10884a71b2e37140a382b11865073e6f186ab017a036e5bd8e990b7618fc2718393000e00e406081fd00de1c6c03b808680df0ccc0fe806e810f351c4d6403f83ae001c01f8ac7143a2bac1ca88c3151a022c71e89cc807f001c52f800703ae11fc6f184e30d562dec06d803f010e282a01fc385011611fc6f1839311ae1aac0038039006a073c464814f167200fa0a7c1f7039d036e1c9800703ae036c5058e3d1319036e0bc81d7018e0e4c29f80db1c7607e423940db80ea11fc3908c07080e10246f1839311ae138c35886cf0b0a1aa459086ab16f6001c4dc886d135a0bbc5a680db096a053c2a582cb0d1609ac3b341d781f2075c669803883af0e4c07080f2836b01f416683b30352394417640e79c2e18fc355847f07620da41b580e6827f0d1c2be88e8824317f400940e7807200d470b812f19dd00e601c81de81530534090406185962ed201cc039108e001c4cf81c11bf60534003835506ca02a40308007007208f409f80e71c622b7c1018a1702db13d411a83ad02262fe209fc36500c200e40738b868243032454f40e78d5a18dc355866903a607dc01780e6815300e407c84e300c20bdc3558b7b010f07dc58a408589ea08d40eb855a8073001c4a282130072021c042403980360184003823d02da27341b28df5024204fc4308c8f071a1a4c1088039015105b61b280610726001c4cf81f50f2502162548085000e05b452d806103a606d401b8c79195202c409380bd02e60d941c98e0f0d56196c0038a3f001a022c52e8cbb145d05b604280611062074c00d8007047a05b4479802f06ca17ec50b83a5045d05b603081d3106205b40dac365005e001c6fc89f082db0e9401b8393000e31e465487570162049c201841702e606d445986bc810b02140308007133e006c349813e810b006c0308007010a2b8c4e68ca70c8218fc31b86ab1bea2e5c0b68bbb0242084401c8eb502e50216030821f010a30d210fc39300c2001c10f813f1319087e0308393046e08f40ee81d30036087c0658173036e09143aa4237800e04fc4e3421f874a006c4188061047a058c2478eaf045d06de11e8544836706dc33e415b8a7e004a030c06108e5052e0a0848a80c301840ef40d59b463baa030c0d500c2098c087c03718910356087814b01aa001c00d8061129602f40ad8ae115722b9472d821f1515056e030810f01aa052c4a5826307022ae40d980bd000e3c245ef83650c7e1aac6f584f282970354087814b0036001c4238a1a8297001c00d881103f6297a06ac10f00c2035411589a3046e02f400d80071396) (ReplayFast.packedGroup 6 0xd54002801b00860ac407e81cd001e01aa021c01b055e0184021800f000a043c1b481f900ca385c31e8b21163a021c27a85eb074603cc0af814919be367c160821110862ed2032c09100c3010c00780050036043c1d1839b00c205f40a4812914222a8c0b740618086003c07e800500c207e441f8c0302c101860a7835900c9010e02183550086006c1668043021e106c00780fd000a0e8c10480db03f2385c31e8b21010e17ac5df814701e6367c10884f50a62044c0304087800a108c007807901fa0234063808700c606da048c0eb021d010e007800501fa006c02182b1039a01ae601806a8087003c00280fd0036010c04882a3180a0b3a048c005008604bc087841b012207e470b836505f102460028043025e0e6c087841b001e03f40328d2306ca315a021c01b008602cc13e404380860e6c087841b001e00140fc84f508b202445ea86ff0c7a084459081b919e102ce0ac810e808703f40878159053d003e07c821f001e307c07e80050036043c0218a1102fa053c1b781f902d2385c24685eb0165010e13e829f02e609fc0fc81c6801f307c087800501fa006c20d834100860d5406d82cd025e0db40fc807f177e19140a386e509ce12ac0188ddb001e2c8a021c10f0836001400d804304a20ac2021c043073600141a0810f083604bc1b4803106262c8c1b2c63d028e2c84592821106c90da607e82768683043c20d8c1f000a006c13e80e104a3351c31e8b21164a33c410881b9828e0d92002c21f01f203f41a08005011a02a2002c0430736094407e83410372012c17982ef19b232dc3268005166d0d0607c825106ce06e41a9822105ee006c1578dcf079a0f1c1e0810f070a181c58580fd0746318c5f0849d09420dfc1d684030422080c1a0839b00ea010c049864b0d3e1b0423581ef024e0b0421880bb09fa204c0a7425186a615ac08740fd843e03e407e810f16120944508819084a3006c128817d04fa307c1678359059909461b4827f04a203e21b4c23d04920e8c0a38149066e05cc1c08487081e0f2466784650bae0f545fb427f824e04a40b9838111c509460fd82f88413043c0ac824281fb087c0dc80fd06a608240c880f9109e02ea07ec10f06a60e141d180fc8373090c08783c91aca0d4a0b7cc570121043e087821e82a3006c1588b090596073413f8bb4821f043c0a8816f001613341cf8191046e04a462b416f899a043c0a8816f037208da0b7c08d04a2090a0a8c21f021e04dc26680f9073e010c0188be4826f307c121410f821e04dc1a9821f0036145415784cd02a2090a09bc237021e0d4c60e83c10116087c12184cd026e3374095c12b032104de00680431876057a087cc1f011a0d4c09b816f0016043c0648368826f307c09b42ff85fe0b4a043c06b01220dbc043436d86aa03841b7809886d702341cd838686d30774003874c858b16fc04c4151880a0e7c23a8e3902a2192c32786c10cb61b3422a808b032224141628cde840307ec157400b8402002a059c4f5016618f21b2c2cb0a590d8620a837e86770cec67542a589560a921acc02d1961099607c8cb103210876095812f05dd086e1058264821703a41a84095963a042c04a407780ee192c68941b780aa06da042c3a5010904e60388138843306a410d410d882e0d6206cc5ab0bb5025e5b185f30b6210ea02cc41f00b10066432837d0ff100260048018812b2c8458e809701b20432005c21d096d00060e581f70016000404a400b839608540fb800a800f001c10c435f800e39a21adc00709a50d1e003884a8673001c57e4337800e2342197c007120d0ca60038902864f001c4394325800e275a18cc00713a90c0e00388ee85fb001c55942f7800e22d217ac00712110bce003892285e3001c4db42ef800e26ba176c00712150bae00388de85a7001c24242cf800e25d2166c00715b10b260038af8858f001c57f42b1800e2ac2157c00714d10a8e0038acc8543001c567429f800e2b22140c00713a109f60038af284df001c480426b800e2bda131c00715e109160038a6a8487001c5324237800e251a117c00714d9088600388b6843f001c5204213800e2bea0fec00712ed077e0038af483af001c58041cf800e2b2a0e6c007153907160038ab4837f001c5564191800e28c20bec007152505ee0038a9482eb001c4674173800e2a3a0b4c007152d0586003895482bf001c542414f800e29f209ac00715b504ce0038ad681f3001c52c40f3800e25a2071c007138903860038ad481b7001c55f40bd800e23c204cc00715b902460038970810f001c4bc406b800e2572032c00712c9012e00389ba807f001c43a4039800e27ca005c0950486003c00586768067001c0268a9c801719a40ba400781f2036c005801b000e01ac0258a7701c1001e01c800b003600fc032806b000e012c50d8049158a013407c8173017a0e8c01a81f50062329c01986450c7a190c576866d163a1b0c2f58367091a34945458e8b07822e141a584a708d2072c0a38c2880d7001c005804b0072006c0358049154a272a025c0390096019402680bd0122021c07c409180ca012c01c804d017a02640328007044200e2025c0390016012c5f3800700d700fc4f8404b8072019402680bd000e307c0df847f06ce002c01f898d074e012400d803509ee012c4e48391080a37ac35486c9046a)))) (q (q (ReplayFast.packedGroup 6 0x2eb402486fb00ce09c400682cb0c2a08c4116866b024a302408183bd12b604fc1b381e3057a14fc268400f8182030c11b804b005200c401c82cb09de08140f781ab0ffe2354033806f097e003c17640318096030c11b8c1f048604bc00683c10062348432186c31ce6084c65f82c88097030411b8039007e0c9c0378237001a05e40618c1f0486033c01c806700960c941e0831903ee039c0ad406f86ce01240378b77017e08143ff831701423c82060c0c1048603ae60f823681830d4c10e8237001a0f04075835f018203bc21640c182f21b1c32380c081df11d426640eb846e00e41d2821d0186003473383c7006201ec31e80ef066e05ec0758cbf02f903be11b800d078e00e473383a500e6030c2058221048a03e467d80eb055d00a6014823681cf0cec77640c3846e00e40618e6706a60d9c74b8314818708dc01c806704ee08dc01c801b00f2003460f83c104860abc073836f03f21914321822f02fe19e436184cd1a4a064468d80c316e6005427340c38072019c0bc81470302030a051ce71082a0b2c5ce8beb0246028c1b040eb8d7a03ba074c3a712922caa072c4cd163e0f040068094819307243de40338932055c27a855b0aaa2244027805105a2045c753400180020552014c03900ce09da006cc1d0192307c01a813700522e141b384a711ca2d3c074800d006600e4033853f009a056c2fe804109363b9c22040338072012403380330df60844066cb97019900ce01c8067019a072c01c8067006603361518e33054100ce01c8067009a00c407286450cda00d402481f5035e069c0e1400d8072019c02682f100960c6419281cb03ee33242718bcd0dbe00340ad8211037a059c0a380e3043a3c4c177402986a60d9c01c8e93028e08d400d813700ce013401480330562072c1528151145500a6018801b006a0d3c07484a700723a4c0a38049026e13d411a83a7019204bc69086430cce00a42238475031603b44ad80cd037614c2014c039009200c4690863d163a3a4c0a384f5046a00d40338029039e03ac08883ac805300e402480311a4219143368e93046a00d40fa81cb035e069c0148119176903ae01c8067039e059c0a740cf86b60d4a066c03506ce23940648c1f019a0f641fd40cd8072019c026849b0c2e0482064c299051200e4033804901f6076c4ad40c7843e0d4c0948190818300c407240bb80ce025611b8093803603041224091807a00bc5d086350c7e321c047c6650649023601e80f881130abc07c801b02ba091203fc4b70d6e084a03bc025193100e6000803880eb04ac121401983f201fa008c0251e29003625581cb0f4a1402002c00d06fd00060008243002200141228c1f046e169c07c401180320abc00082430716001404680110286081c2778ca90112135401080c903d60c3c11d828709de081c654802103d6095c2ec8aab0afe37a40f24011800a09146738010807712541e2401789c60e62006c87f08c6002e20c8d26800300640058c390001002e00b84470116031c10f8191001a002a00bc08b0002031c1d0807506be087c2668191025611d403b823709761c5400684450c96005c157822f0716083401d407799a60002008c0c1046d0036006801107420244006403b8a721fda006c40b09c60e8403b8255001a197c77d400b80761332000c00b043e0004157813d041e11aa005c08b000200ec0bc80c704ee08541d0808d02560d7c0058b4d0c96193c32d86cd055e06442668b1b19be11d400680cf0cc6023c22a82a9063a1784343865501e201540648092800309dc00080c68123005c65b407d97d604c42b2403b855e031c00c808b09de081c002808d0076024411b8221032203e405d82c103da339c21e8c1d00fa115a048c091043d00ee048821f0076015400c808b09de081c21e83a10716024404682210256024c064861d032208bc2058149196e120404a865d019a1afc16081ef03da06ac129891d083a086c2dd85770866257c2b24093811613bc1038b8b0cf607bc10882c10126192c32d8cdf0321006600c835281230244079801901c6001419285a701d503ce61c80eb018e1e842d380da81d70014122801901d623dc07140eb81d603cc639827681e730e415140eb8a661b5a00cc019046e031c060c8f701f101fe03f8b19174d006660f80eb006203041ad821f00f618f459080f904ca33c4592814704220062060c22101d6030407f836701ee3ba472040eb983e0134063821f04ee03e4387864b0c7e090c073c0311a4103562028e48818f001412240c585963acc623407d840a13bc1e685cb00fa06d40d486a704f502fe10284ef070638bc1d98268816701340fe40a985e20c6435b8324810f0bf40ae835480cb04b40c8406185b62edc0a2400f851602f40ed81f5039612e43dd400580360abc03281fb001e0014032808700c1024611b8087809a07843fa400f810e0194018800f0122133411b81650485024600280ff009a03041b380e6801f003c0c8408780ca307c03c8005011a221c0a085d70baa309404380c500c6001c29a408784420352035c74505d21dea032c353029a0012007c00517a6006c157800f000a2c24035836b09ea019431e8b2116f214a45eb406b800a2c24026823680cb2f5413b4061846e010e14d80f8801f0014046800f009a02a41a9400f800a02fc1a940058086) (ReplayFast.packedGroup 6 0x5ca00ac039002a021c00d80b30561005601c801500ba01e40bd801b02fa019c11b80911a8e190431b8caf02bd005600a801b00f2091200ac2af007202440948067046e00b403d804700fa2cf400a86450cda080401c8067046e02440168b3a80fb01f426640798072024403c86b70111016e3a0805b0e4d01f66b9807d00ff3a5c01c407d807201fc29b823d049208ac1d2809100f2017407484f504ba096410c81eb049a34bc06f8cc3004e009408981ab062202142988c6308ba116c659851f00fa166c1fc8343018e051426240b3807202440338237015315341aa407f80720e9403f409181860d4a03fc03904562cfc08988b880bb2c24061803900fe017476a80a880bb2c2401c80b700b901fe112803880bb00e403c805d065204e476a809080bb00e45b58039044a00e403c805d00ce08dc24d8041019214ec059807f08be10142ef82fd067216fc29240c99daa00e2059c03900ba071405981d68177225405d860f0c16200a05dc8050c22208a048c09104f902ce35b82c680ff00e403f82c881271c9c39681870e510176049805d161202ca02ec039047a092405c8157067a12641118edb0346017468f40b38166011e0618046816702ec01c4093807214e429b80c3066a011c05c8157033d024601c81bf0d6e077a047cda107de2c2a02ec03900ce089c196826680b7062439d405180720b2c5db40478072087c15786b70489011655d8038807b07e4153403197f20b7464c402f82ce054a015c57706a100460088b2a803308d45c784f5040633d200bc00106aa024c00640078eea18043be4001807200c407b8ef1177208dc00c85dd00020e940158007083216bc64b8017005e00b409a80db01e60b342718b94805f043c15184510671005e19280e3002e0c62003c0f7003200ac778810d091e2ee411b800119d2163417b8163074a17d45d48317003a00940f883770a42001c017834d07b60d42017c3cf06ee127c1c786bd005e0d2a018c03107020f240a54031803200ac07b8bb9046e077c778829f01c21144140402b800203dc1d280b1070a002c060401980023bc40318ef11772001c0b1848f08ce0f5c00c8127005600c4149803d07ce0fa4457403d824e058c247846707ae3abc17b8217116100c600c803102c6123c23383d71d5e0bdc0884031824e123c0808331116100ae0b1848f1d5e3bc417b8bb9074a361c0158101056a22c200cc163091e3bc45dc8179088e07743d887db0f2a1fac00c87e900620bfc16f87c08063182417287c6803318041828d9905a5000601e803103e60004141828f1772092411e81d90a3a026c139849101ee058c17a8175068e072402287b10faa1f6c3e0810900322ecc08140198522092419380191b5a109c1374045868e10f40838b47064d00f600088d5000209245dc8347039209d4139803d06ee0e140f88ed1064d00f60008bb9068e03dc01e8a45020500f601880010ac212440b1852103ce3ad400e83db184500c600082490062234c0fb8290806300045dc8283051e092411e81d9013603241a3402b83660a72000c04700560f741ed83df1de2058c24885fd01ee2ee40bc8447000e077401e804504223ad402884c300020b4c3ee84cb0fb10006369866100b6000406b803080b71ebc26587b280030c040004045977200ac023816309220f7c1ed8ef1000e08dc1e68eaf074a342c058810d01ee03fc06680450d7a016c2b2834d003a008475a8ec7094900f63e887ad0efe1f3415680d705a61b54369867f0cc237644cc80010f7e1f4c17d82e10f8500ae08d8ef1008e058c2488eaf01ee2ee41d2800700560dd41c183851c3a08dc01e892f080100f61e7802f86ba00bc08c402b9de22ee4003811b008e04341e7816309223abc07b83a5007a025435e844d046e0d2400e802b06ba3ad4108809100ba023c07140918542024409a405d80ba218406d405d913e303201ec007079e04841ae83e71a1602c408c802f01660634179402f807a00bc047805d0c6a18cc31f86951a8e0d5c19c41218a7e07741a48e0109ad046e778804707ae04340b184911d5e03dc5dc83a507ca16741f480071a1602c40888e1d06ea10641a4834b19c208dc00e8863019904461d28c0881ff001c1c180cd046d011e08881630922119c2f783a508ca106407b85211d5e011c75a867d004a014407f859d07fe130c1a284a518c5011e108816309223abc1d281111a1602c423385ef08ca105c20c837501ee2ee411b8ef10a42001c02386130a46033435e850c819b046401780cd011d046609a80e31c660b32023cec707fa0ffc1a280468223058c24884670bde0e94757892e821f005c1508c030649040e28e82f502ea09bc18188f9052103fe68f8b8c81fb018c77287a880cb0d4c032824281ef058c2478eaf0ab61554281802500a22fe44d482d505b6347c45840f3858a0b32025c04b0c1e18243f840f18792093c1a4404f846a2e3c0558025009e367408d8170818317d40b580c080df23dc166404d80de0132077c09506a5039e1d280388187381c01c40958072186c04a4045874a0112060c317015502fe3f587e70bfe1fa2037c0670071012e3e586010f9100c63c284cb0f01000e01e836306e2000c76440298af20362007c5bf090208a43cf82e51031003611b80390d66030c11b80c1001e00e41d2841b02ce)) (q (ReplayFast.packedGroup 6 0x11c060400780ee0074038837906f60174003805300f60b8c16b81ec80ef001400e85fd0336126a029c37b040a020c06e8b88800f00742fe800700a601ac0794007800a01f40034071800a0ae42c5801d0bfa01dc029807d032e0234032807105960384068811c811b0ae42fe8053003a065c074807b09de081403180838706144203dc5fd008e1e7c3d486010f5501de2c58295051a0a4c0488307015a00940f4821700d70074101805480c30ae40834057817a11ea005c9c1001617d2029c2b9013100fe19181b0807b029c15d8104803b00fc01e801b000200742fe81ad00a6018c3be40538036013e26685df048900fe002802d007a025405085fd007e03f40068321019e014c00280e700a2051439d80db013500fe01e8095003a17f4002803f00a20194787403f800a126c020875a807b0014027827d014200f414081f9003a17f43af803f008d013e157803d003a02842df835303f20dbc10f804f09c6091401fc011004a032201ec713003b007436c803d003a1d142fe8062807b0d4c0028065005a081409581f317620abc32285bf0dca3a6412282cb003d0076102801c8073027403d401d803a0b6c00fc077019100762fe812b024e011c171801d003d00b60028242803b00742dd806a803b2a7c13c801d005a1d1200ec005014217f424d83f307d60fdc00e824100ae02742fe8e27148601aa00ec2bd0b3e0d3c1a4801d06e6022404f80b6805b00140008060803f1dac035860f0ee9001e0768064800b0e0400288fd000a02340038495079202a401c85fd008e03ac02a8745018e105422180a11ab6175c00f80d306a2028c253832f05da00f401f4005800a02340038495079202a401c85fd008e03ac21b814300aa1df43bd82e70c06162c1f9876b06960b8c15c80df015e008416b802d03d1001600384950792001405480390bfa03ac0ea847b18d636e45b18e270e7e07b40f88025014a020c02a4007800a02a401c85fd000e0f2404b40cb85160a5c04c40c181820b643078609104d001e00380cb014200e4075843f010e074c3f587db0c121372065c0a9007217f4046804681830b6440386011009001e04680a9007217f402380eb0286050402a80070efa1dd43bd860905ca1daa002c40f01ce0234002838917da0f246678cc71b41001604680a9007217f40238487081e000407380eb0702028402a8111000a03041f283d081530e0405580390bfa13d40868063019500e61178db501ae00e4075808d056202a417840d78072035c10f4039807203ac0bc81c100a900e60bc83c907020234117812d00720422096c5d5199d03d60fc8b42819702cc05ec1770d0202c2046c855011a124c031408d811a032c05e804c81970234175800d011a02f604a8353003602f409082ec81370464398408d811a176421f408d81ea10d409380a1012a0d4c095841110aa026c065841303a60d740f9808d16f904ae0268113801a087a07ac3c910aa03d4031404b83a6012a01cc0390089036e06d8112815f0a0c146809880ab0154057408980aa0222043c055010d01b6036823681f70d9c11b40f181f608da026c04d046d00d601a8236810b021411b405f80be08da024c049046d032e1c180f08067032c01940a38276028a001c003014104a607388e8800b039c00240cf8846033a092cb4301410306060847a80730de401c412382f20d6a07ec0fd0141031603980c482431144050411f81ce11b201dc0ab007500be20d802e8017039c005405980e6016208dc09d17e904660e980a080db01240364113856a0262088c0551c5a02bc0db40c180160302087c2370092032207ec1f505e1013e026824b046d012e02582aa8073013c01c40c1818200e2004c00901f900ce019803880ef01dc01c402f805e00e2051c0a3007104365228038806300c401c41098012056a030c0610071041e0048b66820700e4004816c80a7002402940138012004a080c11f007103fe11c803881ef096c01c40f393fe00e2076c26d0071006600c803881d300245ab40e3917a00e2070cc090071037e0048b1281b70c2401c40d791f600e206ac0090759029e053803880e301c401c40cd807200245c040cb8a0600e2064cb8f0071030e5d480388173384401c40b79bde00e205acc6d007102ce35280388163155401c40af8012032a052c0a5007102b6056803881570e9c01c40638012018a050c00904ed027e1168038813b08d401c409980120cfa048c2310071022600481d88093012401c408780120772042c0b5007101f6058803880f702ac01c407982ce00e2039c157007101be04e803880cf027c01c405f815e00e202ec0a10071015e394876900ae1d4a023c0090a7900ee7068038805b2ff401c401580120a1c149833e80232fe401c4009807200544a5824500ba064401c8009002a000434980b90122017403382370022049c09683330416097c0ff80f90bc6017c34d80ed0d9a06940ce846f092a051c01682631ade09aa008c009002a0004349806f007200540008133081a02f405c823d04923c5449a80110342011c0d5853906e6051c32d80990d96035401d80e080df00e403388f7046d011e01c84bd03420b0474d40098072091400a80010d26019c11b806f0072019c11b81d1012201cc02e85a709c607ec255813302be1404004840d0d0500b61af8263081a) (q (ReplayFast.packedGroup 5 0xaa017c005001200340bc831b091a0144032814500b600ae01e809a8053002418d80930306016a004c21f001203bc011c007000204241a9801580fa0062004c21f002a002200ec01b0401005600d804d055e153407c400b800e08ba004c21f009a091409080f8800f002402e80150156001c2fe8031013a0094056808100a5002600e8009010a00ea004c0150016002405085fd00c6074c02787ea802b001400080e7000e00742fe8055012a0e1401b80d9005200aa005c01d0b1a001c2fe8b6300021bac14a828d05260a14061802500aa080c05c4009803a008c0044007803a002c0428087000d002e2fe800b002a001c15a80890075002e0058095000e00740118034801702840058321000e007410f8023810e0212005c5fd00c6201401685bf055d0026043803a800f17f40318009000a00740058085014201f400080070bfa049c032807300b2008c2d6819b03a600fa011c6810be617dc08e802301fd002600e800b0bfa018c003802f0332066c004402f8016001c00e80bb032e1cf2007c005024e0404032400b803a00bc08c800b003a17f402a800f00c61f1a007c005012a02842fe8321037e0ac42df80630fd1002e002800f007617f4003801d014201ac02a809508d60e1416b80b1008e002c24d80411d3e0b0a005c0070bfa039c0e980bf061a002a01dc02f0039003e00e800f005f017c01a400f8bfa018c003800f005e046405f402f800a17f422d849a801f04642fe830b000e00fc61f8107056e007403380df015e032c007808b02e239dc1c28ce4801f015400e4007803a17f4003800f03260182007c005003a001c03780a10bfa003c03e818f00e601940318260801f0014017801d000e019c05085fd001e00d424d805f070a015c025400f803a17f4007811300aa023c5b0803a801f001c03c800e805f006c0418007003a17f400081951b7201c2003c5fd000e00bc34080b10bfa00bc1f68006806b007402a805c805f0074000807b000e039c2c585fd006a023c1c2857316c200ec674800b001e00bc146841b025100ee04e84f501a900d600080e70b16007402a8049006a03ec0618b9300da03c415f80e0800f001c000808d0bfa01dc007803b013a033201dc08f16c200ea007c005000200742fe8047043e003403a8055005a028415784d9001d02360008083803a01ee04a8055022501de20d80e307c6047a02ec01d010a044a003c5fd000e014e03180b2800f00742fe812b000e014c02e819900e3018c060405d803a01f402e80a10bfa01c41308047040a08ca038c5fd16be079202ec005024e019406282b303c9014e002812b003a17f402a849b012a) (ReplayFast.packedGroup 4 0x14004800d0002001c1a980030485000600380010226002c00780a101ea0aba007c01b000e09140908016800f04ac050800703ea003a003c007012a010c1a9400f81de001e0038109001e00641a980070016007c084801d0249003e01480070016042404e8015003e02ac00980630142021c0e98023023600440138025004202d407b802b001e1e3a015c00500fe02ac1ba803300d20eec08584208047002c05081d303e6091c33b8c7f004500a6003801f021201541018005070a0114055811b08d601a408b83bb030a108200fc00d003e021410f401f800e043c084400b800e002400681790016015404a82af003e028410181090022069c07c81f7164d007e016800902f200340058055000702540458203055e064420580f90206000c122400b803e0254005802901ce00ba014c01f012a0d4c00282430012007c04a8035001a348c32186c301c9007e003822f000e007c07380ab0211007e0038a9f005e0424002800902f22a7c01481450072045400f4029800e2a7c0178013006a00ac01486210c2e187c0184035800a00240bc8123019e0a02018c005000e00240508a9f001a0c7418f87190e2e08fc3a587490df20abc1a98243099a1c342b1832b1aa900ae004800d02f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20596 : (runProg 6 (evenMask 217) (s20596,get4 s20596 0) p20596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h74 h82 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5734 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1125 85),(R Z7074 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 Z2275 108),Z3267⟩,⟨⟨(R Z272 u38 38),Z6084,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1377 27),Z7338,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2451,Z3572⟩,⟨⟨(R u108 Z610 108),(R Z6606 u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1570 27),(R Z7817 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2776 u38 38) u56 56),Z3866⟩,⟨⟨Z787,Z6876,Z787,Z787⟩,(R u101 (R u98 Z1936 98) 101),(R u121 Z2982 121),Z4947⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z5863 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1178 85),(R Z7146 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2325,Z3307⟩,⟨⟨Z336,Z6160,Z336,Z336⟩,⟨(R u27 Z1395 27),(R (R Z7453 u99 99) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2523 121),Z3663⟩,⟨⟨(R Z668 u69 69),(R Z6722 u99 99),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1626,Z2840,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z827,(R (R (R Z6909 u10 10) u74 74) u104 104),Z827,Z827⟩,(R u37 Z1974 37),(R u57 Z3106 57),Z5178⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5982,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1206,(R (R (R Z7194 u10 10) u74 74) u104 104),Z1206,Z1206⟩,Z2379,Z3375⟩,⟨⟨Z396,(R (R Z6225 u10 10) u74 74),Z396,Z396⟩,⟨Z1447,(R Z7654 u99 99),Z1447,Z1447⟩,(R (R Z2644 u99 99) u116 116),Z3743⟩,⟨⟨(R u94 Z713 94),(R (R Z6749 u10 10) u74 74),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2910 u104 104) u116 116),(R Z4761 u8 8)⟩,⟨⟨(R u91 Z982 91),Z6979,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2117,Z3175,(R Z5359 u56 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6038,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1249,(R (R (R Z7263 u10 10) u74 74) u99 99),Z1249,Z1249⟩,Z2428,Z3460⟩,⟨⟨(R u91 Z550 91),Z6338,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1539 94),(R Z7784 u99 99),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2700,Z3811⟩,⟨⟨Z758,Z6791,Z758,Z758⟩,Z1825,(R u121 Z2943 121),(R Z4814 u8 8)⟩,⟨⟨(R Z1040 u116 116),Z7026,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2254 108),Z3225,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5769,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 Z1135 94),Z7081,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u37 Z2284 37),Z3274⟩,⟨⟨(R Z297 u69 69),Z6095,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z1381 91),(R Z7365 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2464,Z3591⟩,⟨⟨Z621,(R Z6622 u104 104),Z621,Z621⟩,(R u91 Z1584 91),Z2792,Z3875⟩,⟨⟨Z796,(R (R Z6884 u10 10) u74 74),Z796,Z796⟩,(R u101 Z1940 101),(R u57 (R u27 Z3015 27) 57),(R Z5017 u56 56)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5878,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1183,Z7161,Z1183,Z1183⟩,Z2342,Z3314⟩,⟨⟨(R Z349 u69 69),(R (R Z6172 u10 10) u74 74),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1400 27),(R Z7459 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u52 Z2552 52),Z3689⟩,⟨⟨Z673,Z6728,Z673,Z673⟩,(R u94 Z1635 94),Z2854,(R Z4740 u8 8)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6916 u10 10) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z2009 u99 99) u104 104),(R u121 Z3132 121),(R Z5188 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5996 u99 99),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1228,(R (R Z7200 u10 10) u74 74),Z1228,Z1228⟩,Z2388,Z3382⟩,⟨⟨(R Z404 u104 104),(R Z6257 u99 99),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u94 Z1476 94),(R Z7661 u104 104),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u52 Z2651 52),Z3750⟩,⟨⟨Z726,(R (R Z6758 u10 10) u74 74),Z726,Z726⟩,(R u98 (R Z1759 u97 97) 98),(R u57 Z2928 57),(R Z4766 u8 8)⟩,⟨⟨(R u18 Z1001 18),(R Z7004 u99 99),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R u108 (R u98 Z2154 98) 108),Z3192,Z5371⟩⟩,⟨⟨⟨Z189,Z6055,Z189,Z189⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2432,Z3489⟩,⟨⟨(R u91 Z558 91),(R Z6462 u104 104),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1546 94),(R Z7790 u99 99),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u101 Z2729 101),Z3818⟩,⟨⟨Z768,(R (R Z6848 u99 99) u104 104),Z768,Z768⟩,(R u37 Z1879 37),(R u57 Z2948 57),(R Z4849 u8 8)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z7036,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u108 Z2259 108),Z3240,(R Z5413 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5779 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,Z7115,Z1148,Z1148⟩,(R u101 Z2307 101),Z3283⟩,⟨⟨(R Z322 u8 8),(R (R Z6102 u10 10) u74 74),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1385 91),(R Z7372 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2471,Z3616⟩,⟨⟨Z644,Z6668,Z644,Z644⟩,(R u91 Z1591 91),Z2803,Z3883⟩,⟨⟨Z806,Z6895,Z806,Z806⟩,(R u37 Z1960 37),(R u121 (R u91 Z3041 91) 121),Z5082⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5958,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u85 Z1188 85),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2354 u38 38),Z3341⟩,⟨⟨Z381,(R (R (R Z6198 u10 10) u74 74) u99 99),Z381,Z381⟩,⟨(R u91 Z1423 91),(R Z7465 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2589 u82 82) u116 116),Z3694⟩,⟨⟨Z699,Z6732,Z699,Z699⟩,(R u94 Z1644 94),Z2858,(R Z4752 u8 8)⟩,⟨⟨(R u18 Z909 18),Z6926,(R u18 Z909 18),(R u18 Z909 18)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z3143 121),(R Z5204 u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6008,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z7232 u10 10) u74 74),Z1236,Z1236⟩,Z2398,Z3388⟩,⟨⟨(R u65 Z443 65),(R Z6264 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1487 85),Z7675,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2661 52),Z3757⟩,⟨⟨Z733,(R (R Z6763 u10 10) u74 74),Z733,Z733⟩,(R u98 (R Z1763 u97 97) 98),(R u121 Z2933 121),(R Z4773 u8 8)⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),(R Z7010 u104 104),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,Z2181,Z3198,Z5379⟩⟩,⟨⟨⟨Z193,(R Z6068 u99 99),Z193,Z193⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7280 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2437,Z3539⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z6572 u99 99) u104 104),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 Z1550 94),(R Z7803 u104 104),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u101 Z2738 101),Z3837⟩,⟨⟨Z773,(R Z6857 u104 104),Z773,Z773⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2973 121),(R Z4863 u8 8)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z7044 u10 10) u74 74) u99 99),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u108 Z2265 108),Z3251,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5848 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1170 u21 21),(R Z7140 u99 99),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z2316 101),Z3299⟩,⟨⟨Z331,(R Z6134 u99 99),Z331,Z331⟩,⟨(R u91 Z1390 91),Z7395,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2480 108),Z3645⟩,⟨⟨Z656,(R (R Z6714 u10 10) u74 74),Z656,Z656⟩,(R u91 Z1598 91),(R Z2827 u56 56),(R Z3979 u8 8)⟩,⟨⟨Z818,(R (R Z6901 u10 10) u74 74),Z818,Z818⟩,(R u37 Z1970 37),(R Z3075 u44 44),(R Z5111 u56 56)⟩⟩,⟨⟨⟨Z88,Z5966,Z88,Z88⟩,⟨Z1194,(R (R Z7186 u10 10) u74 74),Z1194,Z1194⟩,Z2375,Z3357⟩,⟨⟨Z387,(R (R Z6210 u10 10) u74 74),Z387,Z387⟩,⟨(R u91 Z1427 91),Z7477,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2600 52),Z3719⟩,⟨⟨Z706,Z6742,Z706,Z706⟩,Z1649,Z2900,(R Z4756 u8 8)⟩,⟨⟨(R u91 Z970 91),(R Z6973 u99 99),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u121 Z2093 121),Z3155,Z5321⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6032,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1243,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z1243,Z1243⟩,Z2416,Z3441⟩,⟨⟨(R u27 Z522 27),(R Z6313 u99 99),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1533 94),(R (R Z7773 u99 99) u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R (R u52 Z2668 52) u56 56),Z3799⟩,⟨⟨Z753,Z6777,Z753,Z753⟩,Z1788,(R u121 Z2938 121),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨(R Z1036 u82 82),(R Z7015 u104 104),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R Z2222 u99 99),(R u94 Z3204 94),Z5398⟩⟩,⟨⟨⟨Z247,Z6078,Z247,Z247⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R Z7290 u10 10) u74 74),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,Z2444,Z3550⟩,⟨⟨(R u108 Z598 108),(R Z6592 u99 99),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1558 27),(R Z7809 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3858⟩,⟨⟨Z777,(R Z6862 u104 104),Z777,Z777⟩,(R u101 Z1895 101),(R u121 Z2978 121),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨Z1111,(R (R Z7051 u10 10) u74 74),Z1111,Z1111⟩,(R u108 Z2270 108),Z3262,Z5468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5747 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z7076,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,Z2276,Z3268⟩,⟨⟨Z287,Z6090,Z287,Z287⟩,⟨(R u91 Z1378 91),Z7341,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2455,Z3575⟩,⟨⟨(R u108 Z611 108),(R Z6608 u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1571 27),Z7836,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2777 u38 38) u56 56),Z3868⟩,⟨⟨Z789,Z6881,Z789,Z789⟩,(R u101 (R u98 Z1937 98) 101),(R u57 (R u27 Z3003 27) 57),(R Z4948 u56 56)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5869 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1180,(R Z7149 u104 104),Z1180,Z1180⟩,Z2329,Z3308⟩,⟨⟨Z346,Z6162,Z346,Z346⟩,⟨(R u27 Z1397 27),(R Z7455 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2529 121),Z3665⟩,⟨⟨(R Z669 u69 69),(R Z6723 u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1628 u30 30),Z2841,(R Z4299 u56 56)⟩,⟨⟨Z828,(R (R Z6911 u10 10) u74 74),Z828,Z828⟩,(R u101 Z1998 101),(R u57 Z3110 57),Z5180⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5983,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7196 u10 10) u74 74),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2380,Z3376⟩,⟨⟨(R Z401 u104 104),(R (R Z6226 u10 10) u74 74),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z7655 u99 99),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,(R (R Z2645 u99 99) u116 116),Z3746⟩,⟨⟨(R u94 Z717 94),(R (R Z6752 u10 10) u74 74),(R u94 Z717 94),(R u94 Z717 94)⟩,(R u98 Z1750 98),(R (R Z2911 u104 104) u116 116),(R Z4762 u8 8)⟩,⟨⟨Z985,Z6980,Z985,Z985⟩,(R (R (R Z2141 u10 10) u34 34) u44 44),(R Z3181 u30 30),Z5363⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6042,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1250,(R (R (R Z7264 u10 10) u74 74) u99 99),Z1250,Z1250⟩,Z2429,Z3469⟩,⟨⟨(R u91 Z554 91),Z6342,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1540 94),(R Z7785 u99 99),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u37 Z2703 37),Z3813⟩,⟨⟨Z759,(R Z6820 u99 99),Z759,Z759⟩,(R u52 Z1828 52),(R u121 Z2944 121),(R (R Z4822 u8 8) u56 56)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z7028,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u108 Z2255 108),Z3233,(R Z5404 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5770 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 Z1136 94),(R Z7109 u99 99),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u37 Z2285 37),Z3276⟩,⟨⟨(R Z298 u69 69),Z6096,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1382 91),(R Z7367 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2465,Z3596⟩,⟨⟨Z640,(R Z6624 u104 104),Z640,Z640⟩,(R u91 Z1585 91),Z2797,Z3876⟩,⟨⟨(R Z799 u8 8),Z6889,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1941 101),(R u121 (R u91 Z3029 91) 121),Z5019⟩⟩,⟨⟨⟨Z35,Z5953,Z35,Z35⟩,⟨Z1184,(R (R Z7173 u10 10) u74 74),Z1184,Z1184⟩,(R Z2350 u38 38),Z3315⟩,⟨⟨(R Z350 u69 69),(R (R Z6174 u10 10) u74 74),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u27 Z1401 27),(R Z7460 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u52 (R u18 Z2554 18) 52),Z3690⟩,⟨⟨Z675,Z6729,Z675,Z675⟩,Z1640,Z2855,(R Z4741 u8 8)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6920,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z2032 u38 38) u56 56),(R u121 Z3136 121),(R Z5189 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5998 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,(R (R Z7201 u10 10) u74 74),Z1231,Z1231⟩,Z2389,Z3384⟩,⟨⟨(R Z405 u104 104),(R Z6258 u99 99),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z7662 u104 104),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u52 Z2655 52),Z3752⟩,⟨⟨Z728,(R (R Z6759 u10 10) u74 74),Z728,Z728⟩,(R u98 (R Z1760 u97 97) 98),(R u57 Z2929 57),(R Z4767 u8 8)⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),(R Z7006 u99 99),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,(R u108 Z2155 108),(R u94 Z3193 94),Z5372⟩⟩,⟨⟨⟨Z190,Z6056,Z190,Z190⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2433,Z3491⟩,⟨⟨Z560,Z6472,Z560,Z560⟩,⟨(R u94 Z1547 94),(R Z7794 u99 99),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u101 Z2732 101),Z3823⟩,⟨⟨Z770,(R Z6850 u99 99),Z770,Z770⟩,(R u37 Z1880 37),(R u57 Z2949 57),(R (R Z4855 u8 8) u56 56)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7037 u10 10) u74 74),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u108 Z2261 108),Z3245,(R Z5414 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5783 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1156,Z7116,Z1156,Z1156⟩,(R u101 Z2310 101),Z3291⟩,⟨⟨(R Z323 u8 8),Z6106,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1387 91),(R Z7374 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2473 108),Z3620⟩,⟨⟨Z645,Z6702,Z645,Z645⟩,(R u91 Z1592 91),Z2804,Z3884⟩,⟨⟨Z811,Z6896,Z811,Z811⟩,(R u37 Z1961 37),Z3052,Z5083⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5960,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1189 85),(R (R Z7182 u10 10) u74 74),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R Z2355 u38 38),Z3351⟩,⟨⟨Z382,(R (R (R Z6200 u10 10) u74 74) u99 99),Z382,Z382⟩,⟨(R u91 Z1424 91),(R Z7466 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2594,Z3696⟩,⟨⟨(R u94 Z700 94),Z6733,(R u94 Z700 94),(R u94 Z700 94)⟩,(R u94 Z1646 94),Z2887,(R Z4753 u8 8)⟩,⟨⟨(R u27 Z954 27),Z6927,(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u121 Z3144 121),Z5205⟩⟩,⟨⟨⟨(R Z139 u99 99),Z6010,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1237,(R (R Z7235 u10 10) u74 74),Z1237,Z1237⟩,Z2404,Z3390⟩,⟨⟨(R u65 Z450 65),Z6270,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1493 85),Z7685,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u52 Z2662 52),Z3758⟩,⟨⟨Z739,Z6767,Z739,Z739⟩,Z1773,(R u121 Z2934 121),(R Z4788 u8 8)⟩,⟨⟨(R u52 Z1008 52),(R Z7011 u104 104),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R Z2193 u44 44),(R u94 Z3199 94),Z5380⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6070 u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7281 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2438,Z3540⟩,⟨⟨(R Z590 u44 44),(R Z6580 u99 99),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1552 94),(R Z7805 u104 104),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u101 Z2740 101),Z3839⟩,⟨⟨Z774,(R Z6858 u104 104),Z774,Z774⟩,(R u101 Z1889 101),(R u121 Z2974 121),(R (R Z4864 u8 8) u56 56)⟩,⟨⟨Z1095,(R (R (R Z7045 u10 10) u74 74) u104 104),Z1095,Z1095⟩,(R u108 Z2266 108),Z3258,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5849 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1175 85),(R Z7142 u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z2317 101),Z3301⟩,⟨⟨Z332,(R Z6136 u99 99),Z332,Z332⟩,⟨(R u91 Z1392 91),(R Z7425 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2485 u104 104),Z3647⟩,⟨⟨Z660,Z6715,Z660,Z660⟩,Z1606,(R Z2829 u56 56),(R Z3991 u8 8)⟩,⟨⟨Z823,(R (R Z6902 u10 10) u74 74),Z823,Z823⟩,(R u37 Z1971 37),(R u108 Z3094 108),(R Z5144 u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5970,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1199,(R (R Z7187 u10 10) u74 74),Z1199,Z1199⟩,Z2376,Z3359⟩,⟨⟨Z390,(R (R Z6214 u10 10) u74 74),Z390,Z390⟩,⟨(R u91 Z1428 91),Z7478,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2604 52),Z3721⟩,⟨⟨(R u94 Z707 94),Z6745,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1651,(R (R Z2906 u104 104) u116 116),(R Z4757 u8 8)⟩,⟨⟨(R u91 Z971 91),(R Z6974 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2096 121),Z3158,Z5322⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6034 u10 10) u74 74),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1245,(R (R (R Z7259 u10 10) u74 74) u99 99),Z1245,Z1245⟩,Z2418,Z3443⟩,⟨⟨(R u27 Z531 27),(R Z6314 u99 99),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1534 94),(R (R Z7774 u99 99) u104 104),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R (R u52 Z2669 52) u56 56),Z3803⟩,⟨⟨Z754,(R Z6784 u99 99),Z754,Z754⟩,Z1791,(R u121 Z2939 121),(R Z4806 u8 8)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z7022,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u108 Z2251 108),Z3205,(R Z5399 u56 56)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6079,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z7334 u99 99),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2445,Z3551⟩,⟨⟨(R u108 Z600 108),(R Z6594 u99 99),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1559 27),(R Z7810 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2753,Z3859⟩,⟨⟨Z778,Z6871,Z778,Z778⟩,(R u101 Z1896 101),(R u121 Z2979 121),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R u18 Z1114 18),Z7056,(R u18 Z1114 18),(R u18 Z1114 18)⟩,(R u108 Z2271 108),Z3263,(R Z5469 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5748 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z7079,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,(R u37 Z2278 37),Z3270⟩,⟨⟨(R Z295 u69 69),Z6093,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1379 91),(R (R Z7362 u99 99) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2460 u44 44),Z3579⟩,⟨⟨(R Z612 u74 74),(R Z6612 u104 104),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1572 27),Z7840,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2779 u38 38) u56 56),Z3873⟩,⟨⟨Z790,Z6882,Z790,Z790⟩,(R u101 (R u98 Z1938 98) 101),(R u57 (R u27 Z3012 27) 57),Z4949⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5870 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R Z7150 u104 104),Z1181,Z1181⟩,Z2332,Z3311⟩,⟨⟨(R Z347 u69 69),(R (R Z6170 u10 10) u74 74),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1398 27),(R Z7456 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2537 u97 97),Z3668⟩,⟨⟨(R Z670 u69 69),Z6725,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1629 u30 30),Z2842,(R Z4693 u56 56)⟩,⟨⟨Z829,(R (R Z6914 u10 10) u74 74),Z829,Z829⟩,(R u101 Z1999 101),(R u57 Z3117 57),Z5184⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5984,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7197 u10 10) u74 74),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2381,Z3378⟩,⟨⟨(R Z402 u104 104),(R (R Z6228 u10 10) u74 74),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z7657 u99 99),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u52 Z2649 52),Z3747⟩,⟨⟨(R Z719 u74 74),(R (R (R Z6755 u10 10) u74 74) u99 99),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u98 Z1752 98),(R u57 Z2915 57),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z989,(R (R Z7001 u99 99) u104 104),Z989,Z989⟩,(R u108 Z2144 108),Z3186,Z5366⟩⟩,⟨⟨⟨Z173,Z6044,Z173,Z173⟩,⟨Z1251,(R (R (R Z7266 u10 10) u74 74) u104 104),Z1251,Z1251⟩,Z2430,Z3470⟩,⟨⟨(R u91 Z555 91),(R Z6458 u99 99),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1542 94),(R Z7788 u99 99),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u37 Z2708 37),Z3816⟩,⟨⟨Z760,(R Z6821 u104 104),Z760,Z760⟩,(R u52 Z1837 52),(R u121 Z2945 121),(R Z4828 u8 8)⟩,⟨⟨(R u85 Z1070 85),Z7029,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u108 Z2257 108),Z3234,(R Z5408 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5774,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,(R Z7110 u104 104),Z1137,Z1137⟩,(R u37 Z2291 37),Z3277⟩,⟨⟨Z300,Z6098,Z300,Z300⟩,⟨(R u91 Z1383 91),(R Z7368 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2467 108),Z3613⟩,⟨⟨Z642,Z6654,Z642,Z642⟩,(R u91 Z1586 91),Z2800,Z3880⟩,⟨⟨(R Z801 u8 8),(R Z6892 u99 99),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1958,(R u121 (R u91 Z3038 91) 121),(R Z5038 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5954,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1186 85),(R (R Z7176 u10 10) u74 74),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2351 u38 38),Z3317⟩,⟨⟨(R Z352 u69 69),(R (R Z6176 u10 10) u74 74),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1404 27),(R Z7462 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u98 Z2573 98),Z3691⟩,⟨⟨Z680,Z6730,Z680,Z680⟩,Z1641,Z2856,(R Z4744 u8 8)⟩,⟨⟨(R u18 Z905 18),(R Z6923 u99 99),(R u18 Z905 18),(R u18 Z905 18)⟩,(R (R Z2033 u8 8) u38 38),(R u121 Z3137 121),Z5198⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6000 u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1234,(R (R (R Z7229 u10 10) u74 74) u99 99),Z1234,Z1234⟩,Z2392,Z3385⟩,⟨⟨Z406,(R Z6260 u99 99),Z406,Z406⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z7664 u104 104),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u52 Z2656 52),Z3754⟩,⟨⟨Z729,(R (R Z6761 u10 10) u74 74),Z729,Z729⟩,(R u98 (R Z1761 u97 97) 98),(R u121 Z2930 121),(R Z4768 u8 8)⟩,⟨⟨(R u18 Z1003 18),(R Z7007 u99 99),(R u18 Z1003 18),(R u18 Z1003 18)⟩,(R u108 (R u98 Z2157 98) 108),(R u94 Z3194 94),Z5375⟩⟩,⟨⟨⟨Z191,(R Z6065 u99 99),Z191,Z191⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2434,Z3495⟩,⟨⟨Z565,Z6487,Z565,Z565⟩,⟨(R u94 Z1548 94),(R Z7795 u99 99),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u101 Z2734 101),Z3824⟩,⟨⟨Z771,(R Z6851 u99 99),Z771,Z771⟩,(R u37 Z1883 37),(R u57 Z2950 57),(R Z4860 u8 8)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7038 u10 10) u74 74),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u108 Z2262 108),Z3246,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5785 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,(R (R Z7137 u99 99) u104 104),Z1158,Z1158⟩,(R u101 Z2311 101),Z3295⟩,⟨⟨(R Z324 u8 8),Z6110,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1388 91),(R Z7375 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2474 108),Z3642⟩,⟨⟨Z647,Z6704,Z647,Z647⟩,(R u91 Z1596 91),Z2806,Z3886⟩,⟨⟨Z812,Z6899,Z812,Z812⟩,(R u37 Z1962 37),(R u52 Z3067 52),(R Z5084 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5962 u10 10) u74 74),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1190 85),(R (R Z7183 u10 10) u74 74),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2365,Z3352⟩,⟨⟨Z384,(R (R (R Z6202 u10 10) u74 74) u104 104),Z384,Z384⟩,⟨(R u91 Z1425 91),(R Z7467 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2595 52),Z3708⟩,⟨⟨Z701,Z6736,Z701,Z701⟩,(R u94 Z1647 94),Z2889,(R Z4754 u8 8)⟩,⟨⟨(R u91 Z964 91),Z6930,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u57 Z2067 57),(R u121 Z3149 121),(R Z5218 u56 56)⟩⟩,⟨⟨⟨Z141,Z6022,Z141,Z141⟩,⟨Z1240,(R (R Z7236 u10 10) u74 74),Z1240,Z1240⟩,Z2406,Z3432⟩,⟨⟨(R Z455 u74 74),Z6282,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 Z1528 94),(R (R Z7770 u99 99) u104 104),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u52 Z2663 52),Z3760⟩,⟨⟨Z749,(R Z6771 u104 104),Z749,Z749⟩,Z1786,(R u121 Z2935 121),(R Z4792 u8 8)⟩,⟨⟨Z1021,(R Z7013 u104 104),Z1021,Z1021⟩,(R u108 Z2197 108),(R u94 Z3200 94),(R Z5386 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6072 u104 104),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7282 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2439,Z3545⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z6582 u99 99),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1553,(R Z7806 u104 104),Z1553,Z1553⟩,(R u101 (R u85 Z2742 85) 101),Z3841⟩,⟨⟨Z775,(R Z6860 u104 104),Z775,Z775⟩,(R u101 Z1891 101),(R u121 Z2976 121),(R (R Z4885 u8 8) u56 56)⟩,⟨⟨(R u18 Z1107 18),(R (R Z7047 u10 10) u74 74),(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R u108 Z2267 108),Z3259,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5853 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1176 85),(R Z7143 u99 99),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2320 101),Z3303⟩,⟨⟨Z334,Z6146,Z334,Z334⟩,⟨(R u91 Z1393 91),(R Z7426 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2516 121),Z3649⟩,⟨⟨(R Z665 u69 69),Z6716,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1614,(R Z2830 u56 56),(R Z4023 u8 8)⟩,⟨⟨Z824,(R (R Z6905 u10 10) u74 74),Z824,Z824⟩,(R u37 Z1972 37),(R u108 Z3097 108),Z5172⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5972,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,(R (R Z7190 u10 10) u74 74),Z1201,Z1201⟩,Z2377,Z3372⟩,⟨⟨Z391,(R (R Z6222 u10 10) u74 74),Z391,Z391⟩,⟨(R u91 Z1429 91),Z7482,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2641 u99 99) u116 116),Z3724⟩,⟨⟨(R u94 Z711 94),Z6746,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1652,(R Z2907 u116 116),(R Z4758 u8 8)⟩,⟨⟨(R u91 Z977 91),Z6976,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2100 121),Z3166,(R Z5323 u56 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z6036 u10 10) u74 74),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1246,(R (R (R Z7260 u10 10) u74 74) u99 99),Z1246,Z1246⟩,Z2424,Z3446⟩,⟨⟨(R u91 Z544 91),(R Z6316 u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1535 94),(R (R Z7775 u99 99) u104 104),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R (R u52 Z2670 52) u56 56),Z3805⟩,⟨⟨Z755,(R Z6785 u104 104),Z755,Z755⟩,Z1818,(R u121 Z2941 121),(R Z4807 u8 8)⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z7024,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u108 Z2252 108),Z3211,Z5400⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6080,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1363 27),(R Z7335 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2449,Z3563⟩,⟨⟨Z608,(R Z6598 u99 99),Z608,Z608⟩,⟨(R u27 Z1560 27),(R Z7815 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2762,Z3860⟩,⟨⟨Z783,Z6872,Z783,Z783⟩,(R u101 Z1901 101),(R u121 Z2980 121),(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),(R Z7060 u104 104),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,(R u108 Z2272 108),Z3264,(R Z5499 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5749 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1131 85),Z7080,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u37 Z2281 37),Z3271⟩,⟨⟨(R Z296 u69 69),Z6094,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1380 91),(R Z7364 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2462 108),Z3589⟩,⟨⟨Z618,(R Z6620 u104 104),Z618,Z618⟩,⟨(R u91 Z1580 91),Z7846,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2790,Z3874⟩,⟨⟨Z793,Z6883,Z793,Z793⟩,(R u101 Z1939 101),(R u57 (R u27 Z3014 27) 57),Z5002⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5871 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z7151 u104 104),Z1182,Z1182⟩,Z2341,Z3313⟩,⟨⟨(R Z348 u69 69),(R (R Z6171 u10 10) u74 74),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z1399 27),(R Z7458 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2541,Z3670⟩,⟨⟨Z671,Z6726,Z671,Z671⟩,Z1631,Z2853,(R Z4733 u8 8)⟩,⟨⟨Z830,(R (R Z6915 u10 10) u74 74),Z830,Z830⟩,(R u101 Z2000 101),(R u57 Z3118 57),(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5994 u99 99),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7199 u10 10) u74 74),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2382,Z3380⟩,⟨⟨(R Z403 u104 104),(R (R Z6230 u10 10) u74 74),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z7658 u99 99),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R u52 Z2650 52),Z3749⟩,⟨⟨Z724,(R (R (R Z6756 u10 10) u74 74) u104 104),Z724,Z724⟩,(R u98 Z1755 98),(R u57 Z2924 57),(R Z4765 u8 8)⟩,⟨⟨(R u52 (R u18 Z993 18) 52),(R Z7003 u99 99),(R u52 (R u18 Z993 18) 52),(R u52 (R u18 Z993 18) 52)⟩,(R u108 (R u98 Z2145 98) 108),(R u94 Z3188 94),(R Z5369 u56 56)⟩⟩,⟨⟨⟨Z188,Z6053,Z188,Z188⟩,⟨Z1252,(R (R (R Z7267 u10 10) u74 74) u104 104),Z1252,Z1252⟩,Z2431,Z3472⟩,⟨⟨(R u91 Z557 91),(R Z6460 u99 99),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1544 94),(R Z7789 u99 99),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R Z2722 u21 21),Z3817⟩,⟨⟨Z765,Z6826,Z765,Z765⟩,(R u108 (R u98 Z1859 98) 108),(R u57 Z2947 57),(R (R Z4845 u8 8) u56 56)⟩,⟨⟨(R u85 Z1072 85),Z7030,(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u108 Z2258 108),Z3239,(R Z5412 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5775 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u94 Z1141 94),Z7112,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u101 Z2304 101),Z3280⟩,⟨⟨(R Z321 u8 8),Z6100,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1384 91),(R Z7371 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 Z2468 108),Z3615⟩,⟨⟨Z643,Z6666,Z643,Z643⟩,(R u91 Z1590 91),Z2802,Z3881⟩,⟨⟨Z805,(R Z6893 u104 104),Z805,Z805⟩,(R u37 Z1959 37),(R u121 (R u91 Z3040 91) 121),Z5077⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5956,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 Z1187 85),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R Z2353 u38 38),Z3326⟩,⟨⟨Z380,(R (R Z6186 u10 10) u74 74),Z380,Z380⟩,⟨(R u91 Z1422 91),(R Z7463 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u98 Z2584 98),Z3692⟩,⟨⟨Z686,(R (R Z6731 u10 10) u74 74),Z686,Z686⟩,Z1642,Z2857,(R Z4751 u8 8)⟩,⟨⟨(R u18 Z906 18),(R Z6924 u104 104),(R u18 Z906 18),(R u18 Z906 18)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u121 Z3142 121),Z5203⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6006,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1235,(R (R (R Z7230 u10 10) u74 74) u104 104),Z1235,Z1235⟩,Z2394,Z3386⟩,⟨⟨(R u1 Z417 1),(R Z6262 u104 104),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u94 Z1483 94),(R Z7665 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u52 Z2657 52),Z3756⟩,⟨⟨Z732,(R (R Z6762 u10 10) u74 74),Z732,Z732⟩,(R u98 (R Z1762 u97 97) 98),(R u121 Z2931 121),(R Z4769 u8 8)⟩,⟨⟨(R u52 (R u18 Z1004 18) 52),(R Z7008 u99 99),(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,Z2170,(R u94 Z3197 94),(R Z5378 u56 56)⟩⟩,⟨⟨⟨Z192,(R Z6066 u99 99),Z192,Z192⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7278 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2435,Z3538⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z6570 u99 99) u104 104),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u94 Z1549 94),(R Z7796 u99 99),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨⟨Z772,(R Z6855 u99 99),Z772,Z772⟩,(R u37 Z1885 37),(R u57 Z2953 57),(R Z4861 u8 8)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7041 u10 10) u74 74),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u108 Z2263 108),Z3247,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5847 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1169 u21 21),(R Z7139 u99 99),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u101 Z2313 101),Z3298⟩,⟨⟨Z326,Z6122,Z326,Z326⟩,⟨(R u91 Z1389 91),(R Z7376 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2477,Z3644⟩,⟨⟨Z654,Z6713,Z654,Z654⟩,(R u91 Z1597 91),Z2821,(R Z3977 u8 8)⟩,⟨⟨Z817,Z6900,Z817,Z817⟩,(R u37 Z1969 37),(R u52 Z3070 52),Z5085⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5964 u10 10) u74 74),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1193,(R (R Z7185 u10 10) u74 74),Z1193,Z1193⟩,Z2371,Z3353⟩,⟨⟨Z385,(R (R (R Z6204 u10 10) u74 74) u104 104),Z385,Z385⟩,⟨(R u91 Z1426 91),Z7474,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2597 52),Z3716⟩,⟨⟨(R u94 Z705 94),(R Z6740 u104 104),(R u94 Z705 94),(R u94 Z705 94)⟩,(R u94 Z1648 94),Z2894,(R Z4755 u8 8)⟩,⟨⟨(R u91 Z967 91),(R Z6938 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u57 Z2076 57),(R u121 Z3150 121),(R Z5273 u56 56)⟩⟩,⟨⟨⟨Z161,Z6030,Z161,Z161⟩,⟨Z1242,(R (R Z7237 u10 10) u74 74),Z1242,Z1242⟩,Z2411,Z3434⟩,⟨⟨(R u27 Z518 27),Z6286,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1529 94),(R (R Z7771 u99 99) u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u52 Z2667 52),Z3795⟩,⟨⟨Z752,Z6776,Z752,Z752⟩,Z1787,(R u121 Z2936 121),(R Z4793 u8 8)⟩,⟨⟨Z1032,(R Z7014 u104 104),Z1032,Z1032⟩,(R u108 Z2203 108),(R u94 Z3203 94),(R Z5393 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6077,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7284 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2443,Z3546⟩,⟨⟨Z596,(R Z6584 u99 99),Z596,Z596⟩,⟨(R u27 Z1554 27),(R Z7807 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨⟨Z776,(R Z6861 u104 104),Z776,Z776⟩,(R u101 Z1892 101),(R u121 Z2977 121),(R (R Z4894 u8 8) u56 56)⟩,⟨⟨(R u18 Z1108 18),(R (R Z7050 u10 10) u74 74),(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R u108 Z2268 108),Z3260,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5857 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1177 85),(R Z7144 u99 99),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z2322 101),Z3304⟩,⟨⟨Z335,Z6158,Z335,Z335⟩,⟨Z1394,Z7431,Z1394,Z1394⟩,(R u121 Z2519 121),Z3661⟩,⟨⟨(R Z666 u69 69),Z6719,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1623,Z2834,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z826,(R (R (R Z6908 u10 10) u74 74) u99 99),Z826,Z826⟩,(R u37 Z1973 37),(R Z3100 u116 116),(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5981,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,(R (R (R Z7193 u10 10) u74 74) u99 99),Z1203,Z1203⟩,Z2378,Z3373⟩,⟨⟨Z393,(R (R Z6224 u10 10) u74 74),Z393,Z393⟩,⟨(R u91 Z1430 91),(R (R Z7652 u99 99) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2642 u116 116),Z3742⟩,⟨⟨Z712,(R (R Z6748 u10 10) u74 74),Z712,Z712⟩,Z1657,(R (R Z2908 u104 104) u116 116),(R Z4759 u8 8)⟩,⟨⟨(R u91 Z980 91),Z6977,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2112 u97 97),Z3172,Z5342⟩⟩,⟨⟨⟨Z165,Z6037,Z165,Z165⟩,⟨Z1248,(R (R (R Z7262 u10 10) u74 74) u99 99),Z1248,Z1248⟩,Z2427,Z3449⟩,⟨⟨(R u91 Z546 91),(R Z6320 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1536 94),(R Z7782 u99 99),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R (R u52 Z2673 52) u56 56),Z3810⟩,⟨⟨Z757,Z6790,Z757,Z757⟩,(R u52 Z1824 52),(R u121 Z2942 121),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z7025,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u108 Z2253 108),Z3219,Z5401⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6082,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1365 27),Z7337,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2450,Z3564⟩,⟨⟨(R u108 Z609 108),(R Z6600 u99 99),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1566 27),(R Z7816 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2774 u38 38) u56 56),Z3861⟩,⟨⟨Z784,Z6875,Z784,Z784⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2981 121),Z4942⟩,⟨⟨(R u85 Z1124 85),(R Z7073 u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2274 108),Z3265,Z5500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20596 ok20596)
