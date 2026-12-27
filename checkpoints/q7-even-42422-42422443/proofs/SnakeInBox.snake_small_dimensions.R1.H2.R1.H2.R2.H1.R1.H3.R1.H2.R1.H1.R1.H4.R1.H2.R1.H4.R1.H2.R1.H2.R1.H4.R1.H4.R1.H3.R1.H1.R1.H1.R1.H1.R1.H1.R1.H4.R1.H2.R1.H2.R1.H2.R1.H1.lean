import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s39259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002305) (lf 122055186694156) (lf 57349)) (node (lf 86441664369572614550765582) (lf 878296495806578716) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399665309) (lf 117661166649416) (lf 103916399665309) (lf 103916399665309)) (node (lf 57731139264581) (lf 846758097833058324) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 9740205152083657170950) (lf 3211553) (lf 8781713106670514438158) (lf 9740205152083657170950)) (node (lf 15369347235) (lf 1135001673426501676) (lf 15369347235) (lf 15369347235)) (node (lf 1859779) (lf 9150485866255372320796) (lf 1859779) (lf 1859779)) (node (lf 909419) (lf 1153009474127421472) (lf 909419) (lf 909419))) (node (node (lf 86321931657349) (lf 3490135) (lf 122056126218266) (lf 86321931657349)) (node (lf 385039) (lf 1026937276360065108) (lf 385039) (lf 385039)) (node (lf 64327672045637) (lf 9298023798844391161900) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056419) (lf 1153042459476811868) (lf 2056419) (lf 2056419))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 140750105870396) (lf 8043618171440365453450)) (node (lf 2023575) (lf 92369580261406) (lf 2023575) (lf 2023575)) (node (lf 1135030266232520916) (lf 135802302988339) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 8560181037701221892104) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138823) (lf 3162371) (lf 666610814739972110) (lf 1138823)) (node (lf 122606218043535) (lf 1116978478823964700) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 138553901154406) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 108203214755541699262988326) (lf 720660606197432346) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 3391797) (lf 8560009907512451268628) (lf 1269899)) (node (lf 3154452519) (lf 1035935128356700206) (lf 3154452519) (lf 3154452519)) (node (lf 127007083520135) (lf 9371981903129110954012) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726061) (lf 557107) (lf 15906726061) (lf 15906726061))) (node (node (lf 5838725143) (lf 3514795) (lf 8560136014899087638560) (lf 5838725143)) (node (lf 4362444841) (lf 1135030260728823904) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856248573974) (lf 9150422825756193669166) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564533) (lf 1153052358504087662) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 13087637548) (lf 1044956066809086020) (lf 33537319477261)) (node (lf 12953526441) (lf 123156577386536) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 1112511162878771208) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067049149) (lf 8781650052977196253192) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 87970459942926) (lf 4630618117)) (node (lf 53328528777241) (lf 1026927928028200990) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 6346436651858344083484) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498665) (lf 1112511164086730778) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96217938911367) (lf 3178813) (lf 122055723565076) (lf 96217938911367)) (node (lf 7046766601) (lf 900827140340645946) (lf 7046766601) (lf 7046766601)) (node (lf 127556839325832) (lf 6862999535715749363752) (lf 127556839325832) (lf 127556839325832)) (node (lf 17114718443) (lf 1044943977214443590) (lf 17114718443) (lf 17114718443))) (node (node (lf 31338296188937) (lf 3162479) (lf 120957017227296) (lf 31338296188937)) (node (lf 11363464596172608782356) (lf 1144052856904466556) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6376087579) (lf 9150611976940543574062) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 6936615357632695353352) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 15033172035) (lf 130855172161606) (lf 121506572230805)) (node (lf 1126004373065261234) (lf 136350985551916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088606) (lf 135799081828364) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445872510601273245884) (lf 8559955859918876213260) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 1152999578522910734) (lf 9597689991)) (node (lf 123708011454621) (lf 783720902490964012) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 9297933718055750565916) (lf 106115691421857) (lf 106115691421857)) (node (lf 16712016101) (lf 1112497970349654048) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944596496403) (lf 3342661) (lf 8560009910810986151962) (lf 15944596496403)) (node (lf 499757) (lf 1116998270033264704) (lf 499757) (lf 499757)) (node (lf 7449862223) (lf 6862972516317008347180) (lf 7449862223) (lf 7449862223)) (node (lf 1941737) (lf 15972884590) (lf 1941737) (lf 1941737))) (node (node (lf 828750302635262088) (lf 3424633) (lf 9445795903220870905888) (lf 828750302635262088)) (node (lf 516135) (lf 139648178307096) (lf 516135) (lf 516135)) (node (lf 53332555767837) (lf 9298185936127558189114) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 8559982879317617229832) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939732) (lf 878297595049787416) (lf 129757942218856) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 138550545711156) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 806232303759261710) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 8707583855704349605900) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 17249067201) (lf 140746884644876) (lf 155655)) (node (lf 105014166282395) (lf 878304192388087836) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021021) (lf 123159530176596) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328745918533) (lf 135799618699284) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 110512261111943) (lf 3162411) (lf 6936669407425293664276) (lf 110512261111943)) (node (lf 15369347241) (lf 810743599766863918) (lf 15369347241) (lf 15369347241)) (node (lf 11953940559313576148996) (lf 9150539909450900865052) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943843) (lf 891816092325429308) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3244381) (lf 140747824168986) (lf 117110136316053)) (node (lf 3154436111) (lf 1135023667417153620) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262509879316) (lf 9371954890327439704108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 1062971569863491678) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 3277185) (lf 13288128580) (lf 18143888236557)) (node (lf 3825639449) (lf 109961766567966) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471708) (lf 806229004821676040) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492573) (lf 120955406614536) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1204363) (lf 3252619) (lf 8707529813608332689422) (lf 1204363)) (node (lf 8191210140627843104918) (lf 1144000076588236828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 5829873772398985314328) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 1112492472388780058) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 147337511141389) (lf 3522869) (lf 846758098370002964) (lf 147337511141389)) (node (lf 11342766243) (lf 1135014320159031342) (lf 11342766243) (lf 11342766243)) (node (lf 1035937878814244998) (lf 7822176178857304195102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676909) (lf 120958292295748) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429659287) (lf 3457381) (lf 990879885126303776) (lf 14429659287)) (node (lf 167130062766120) (lf 1035953271707844708) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108007568553951430) (lf 8486367060699206123566) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 630578719186059272) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237020685) (lf 12080734260) (lf 1044957166320730180) (lf 51129237020685)) (node (lf 16711622825) (lf 138549740404776) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 1112518859460280328) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653533) (lf 8781713103371979554824) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122437) (lf 3162383) (lf 846754799835119630) (lf 1122437)) (node (lf 10625756950164884652056) (lf 1135014319085289502) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 8412471988117571960860) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738633) (lf 1112518860668239898) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 783713206178758790) (lf 3350935) (lf 140747421515796) (lf 783713206178758790)) (node (lf 128104447402121) (lf 1008913531397734458) (lf 128104447402121) (lf 128104447402121)) (node (lf 876611) (lf 7822257249148155150376) (lf 876611) (lf 876611)) (node (lf 17114718383) (lf 14764703795) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929301) (lf 3285391) (lf 130852622024736) (lf 88520954929301)) (node (lf 12685090997) (lf 94568200896536) (lf 12685090997) (lf 12685090997)) (node (lf 14832853203) (lf 9298194936729743179822) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 8190993954647226564616) (lf 2023639) (lf 2023639))) (node (node (lf 88521223348365) (lf 15436636262) (lf 9445723866517553774662) (lf 88521223348365)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 12013633548) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747966) (lf 693631312992616460) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 120955809267726) (lf 10134610055)) (node (lf 1008911880453079196) (lf 878304193461829676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728417) (lf 6862999529118679597084) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835899561) (lf 990879885126164512) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3293511) (lf 7305757414586021543962) (lf 46731190542357)) (node (lf 7315365933) (lf 1144019867797536832) (lf 7315365933) (lf 7315365933)) (node (lf 1835208) (lf 8486285994806401679404) (lf 1835208) (lf 1835208)) (node (lf 958515) (lf 17180917879) (lf 958515) (lf 958515))) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 990895278289092668) (lf 10404224882845128286226)) (node (lf 1564857) (lf 95667980976156) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 9298185939426093072448) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 6936696422425988169736) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 900827138058944536) (lf 140753327095916) (lf 1302559)) (node (lf 33538661785629) (lf 136351925076026) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 891811142040076302) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808609) (lf 103363488743436) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 548883) (lf 17249050849) (lf 9445723834631716569100) (lf 548883)) (node (lf 105014166282383) (lf 900827138327379996) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 138552827412566) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906676963) (lf 16577101844) (lf 15906676963) (lf 15906676963))) (node (node (lf 756688309476966532) (lf 3309867) (lf 8117261028144852451348) (lf 756688309476966532)) (node (lf 810742502202294404) (lf 878307492130979886) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 47833655336967) (lf 9150593952646429409308) (lf 47833655336967) (lf 47833655336967)) (node (lf 68726792478821) (lf 990895278289027123) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 9445723842328297963546) (lf 7822122132367603810436)) (node (lf 104465350049934) (lf 1035945575126450262) (lf 104465350049934) (lf 104465350049934)) (node (lf 120960574963860) (lf 6862999539014284247086) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389599349) (lf 1153057309192093790) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 10470121500) (lf 1062958370958917700) (lf 33537051025429)) (node (lf 8120705081) (lf 136350046027806) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034719) (lf 846775145363636232) (lf 53332690034719) (lf 53332690034719)) (node (lf 68726792364093) (lf 130851011411976) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597587) (lf 3383707) (lf 693632412504244238) (lf 1597587)) (node (lf 1318945) (lf 878300893987373086) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 7822203197156533583896) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 10335182874) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 94567463469188) (lf 3473719) (lf 9932668948) (lf 94567463469188)) (node (lf 11745419427) (lf 954870335466537012) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 9150539910550412492830) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 135805256138820) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 3457383) (lf 1071944679626932256) (lf 14429708439)) (node (lf 483379) (lf 1117019164512288870) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 8412616113201252728878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8190984947447971807240) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663781805736280084) (lf 12886040640) (lf 1071984262045827140) (lf 85837127663781805736280084)) (node (lf 34638710399003) (lf 102266124582956) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862815) (lf 806222408020246540) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 8117206980551277395980) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3293455) (lf 8560136005003482988558) (lf 1105927)) (node (lf 88521357631641) (lf 878307491728326696) (lf 88521357631641) (lf 88521357631641)) (node (lf 1581121) (lf 6420241642551826022428) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 1153006175592538138) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812127763) (lf 3506497) (lf 9445723839029763080212) (lf 1812127763)) (node (lf 128105521160329) (lf 1144021520219095098) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 9298023796645367906344) (lf 1925315) (lf 1925315)) (node (lf 1144045712696983726) (lf 15570108467) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715631349909) (lf 3359091) (lf 8707854082677108604960) (lf 101715631349909)) (node (lf 12685058197) (lf 105563317338136) (lf 12685058197) (lf 12685058197)) (node (lf 16846151899) (lf 9150449850652492824628) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515448) (lf 81372987424776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682637) (lf 16913031292) (lf 127558113624156) (lf 121506840682637)) (node (lf 68723839311931) (lf 125356003328046) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337444088922144) (lf 1112510063635562508) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304358887647) (lf 8191048000041778364428) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13356032135) (lf 3293467) (lf 130851414065166) (lf 13356032135)) (node (lf 319523) (lf 954857688331354156) (lf 319523) (lf 319523)) (node (lf 1153027620231151776) (lf 8412553052910864777244) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835670185) (lf 1044933530578911264) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980732527781374738436) (lf 3244363) (lf 10335322138) (lf 83418980732527781374738436)) (node (lf 7315234829) (lf 1008916280780783688) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 7084360466799689891884) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 1044956071842349148) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501148690) (lf 3391869) (lf 1153024867290349628) (lf 10404369013426501148690)) (node (lf 1564851) (lf 109961632350236) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 8486529204579442917448) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 9445453616455050592264) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165851) (lf 1026927927625547800) (lf 8781695135152958406748) (lf 52229017165851)) (node (lf 95507501207548606221221916) (lf 116561118134336) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7181492323) (lf 16577052686) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590849) (lf 9395798028) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1138821) (lf 17249018049) (lf 9445795892225754628108) (lf 1138821)) (node (lf 122606218076311) (lf 1008892087766876188) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905971885) (lf 138553498501216) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008067021611234) (lf 1062947928283119636) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 900812294652502150) (lf 3244337) (lf 720657308803399700) (lf 900812294652502150)) (node (lf 1026919682631024772) (lf 963877534318641198) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 98531217821732469624815622) (lf 9150611967044938924060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441399517228) (lf 1044938479656304700) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 7822230220957885309060) (lf 3342687) (lf 846764695439769632) (lf 7822230220957885309060)) (node (lf 1071961176664227982) (lf 1026943873429831776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283796) (lf 8486313017503677579310) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389566565) (lf 1071986465699643500) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 13087522846) (lf 15838576708) (lf 51131384569883)) (node (lf 12953526453) (lf 95668786282536) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 16577003528) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768221) (lf 8781641045777941495816) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 872488965) (lf 3260681) (lf 8781343811501069385742) (lf 872488965)) (node (lf 35736342749209) (lf 878307491057238046) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 8264852999531353325596) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 990890334647713818) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1216014782356905990) (lf 3391803) (lf 108861583835156) (lf 1216014782356905990)) (node (lf 15503515783) (lf 1135014320561684532) (lf 15503515783) (lf 15503515783)) (node (lf 15638012103) (lf 8486285992607378423848) (lf 15638012103) (lf 15638012103)) (node (lf 13503584176538450182190) (lf 13288128563) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 18143619768329) (lf 3244397) (lf 8191246169420499304480) (lf 18143619768329)) (node (lf 1532083) (lf 1135043458626453624) (lf 1532083) (lf 1532083)) (node (lf 8255152219) (lf 9371846805035894243374) (lf 8255152219) (lf 8255152219)) (node (lf 9298276040562678857908) (lf 9445363544462503018504) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914654638235) (lf 14228676692) (lf 120959567364166) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 117659287601196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479638) (lf 1112477078286237708) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513900345131196) (lf 666609715228344332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 990869989521653774) (lf 4764803079)) (node (lf 123705863954585) (lf 1026927928699289640) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 7822194192156302082076) (lf 70922862567457) (lf 70922862567457)) (node (lf 16712016103) (lf 98417028661280) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3195205) (lf 6936696432321592819738) (lf 10403111059)) (node (lf 1342130966160048162) (lf 1008911878976176192) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128657491771530) (lf 9150485872852442087464) (lf 128657491771530) (lf 128657491771530)) (node (lf 17248936169) (lf 15839158380) (lf 17248936169) (lf 17248936169))) (node (node (lf 720660063086346376) (lf 3506547) (lf 8781650066171335786528) (lf 720660063086346376)) (node (lf 9002857885867424759956) (lf 123155503644696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675162) (lf 9371810782835944980538) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 9445399573259522048008) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730837) (lf 711652313336627224) (lf 127558247841886) (lf 121508719730837)) (node (lf 33539064438813) (lf 139649654702126) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212065) (lf 1062947927746248716) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099734106302) (lf 87970325725196) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 8560289127390813863950) (lf 40134926082057)) (node (lf 11611218083) (lf 1008913530458210348) (lf 11611218083) (lf 11611218083)) (node (lf 565315) (lf 9371810766343270563868) (lf 565315) (lf 565315)) (node (lf 8255283307) (lf 1112518861070893088) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840616371656237060) (lf 3391829) (lf 1062934181703090202) (lf 83418980840616371656237060)) (node (lf 15906218125) (lf 1135017070347386952) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 8264979109117012951084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 1071977664975962163) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820755) (lf 3539325) (lf 122058407919676) (lf 120407194820755)) (node (lf 1564823) (lf 125354795368476) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 9298276015816687157320) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816699) (lf 9127362568) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636696870927) (lf 1144021517937393688) (lf 8781695136252470034526) (lf 34636696870927)) (node (lf 106115557187765) (lf 126456722931776) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 1071955127135223822) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238152835136) (lf 1152998479011282956) (lf 14167680482238152835136) (lf 14167680482238152835136)))))) (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 127552744914956) (lf 155653)) (node (lf 86441664369572064459407374) (lf 783712106397941788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021045) (lf 125357748158536) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 846775146168942612) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9740205152083657170948) (lf 3277089) (lf 9445795893325266255886) (lf 9740205152083657170948)) (node (lf 15369412771) (lf 1135014320024813612) (lf 15369412771) (lf 15369412771)) (node (lf 55531042054213) (lf 9298059818845317169180) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040960235) (lf 1153019921635999776) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 3539287) (lf 127553684439066) (lf 99516339658901)) (node (lf 909359) (lf 1035944475614822484) (lf 909359) (lf 909359)) (node (lf 51132995510293) (lf 9371810775139363586092) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 1153057309057876060) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 3539327) (lf 8191345264005464424508) (lf 8043618172539877081226)) (node (lf 9076653869361316282518) (lf 94568603549726) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008927827197329564) (lf 806221308240166920) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889607277) (lf 8707754990291166740488) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1204359) (lf 3187075) (lf 81373390077966) (lf 1204359)) (node (lf 122608365592719) (lf 1116999920441557020) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 138555109113976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118569510) (lf 806232304564568090) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155085) (lf 3424565) (lf 8707583860102396117012) (lf 1155085)) (node (lf 6912548903) (lf 1116988374428614702) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 9298275991627431346204) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639781) (lf 1466436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893331) (lf 3539297) (lf 8781496943784004911136) (lf 10268893331)) (node (lf 1369129474180087848) (lf 1135030264486920288) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 122609976631495) (lf 9297996778346138517550) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 5239505895649074839560) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 11678081070) (lf 1062970465587003460) (lf 51129505521677)) (node (lf 12953526425) (lf 125355600674856) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 1044933528968298504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719085) (lf 9445732839631948070920) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3260685) (lf 8560009904213916385294) (lf 4630683653)) (node (lf 53330676293661) (lf 1116979578335592478) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 6862945485923151052828) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755017) (lf 1044919782925033498) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 86871016292486) (lf 3277117) (lf 127553281785876) (lf 86871016292486)) (node (lf 10920940896786378440712) (lf 954865384912748602) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 745551) (lf 7084360464600666636328) (lf 745551) (lf 745551)) (node (lf 16040943791) (lf 1062958375723958342) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330428900450345598996) (lf 3211631) (lf 122056528871456) (lf 10330428900450345598996)) (node (lf 11363716799950966136882) (lf 85772107743256) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6107586587) (lf 9298185929530488422446) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 639585918440816648) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 15033983072) (lf 140750776959046) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 138550008840236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 891811141905858572) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 8707529812508821061644) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 108861181181966) (lf 10134560903)) (node (lf 123708011454617) (lf 878297596391964716) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 9371720694350722990108) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241481) (lf 10737836064) (lf 15638241481) (lf 15638241481))) (node (node (lf 29138736029715) (lf 3162439) (lf 8707583863400931000346) (lf 29138736029715)) (node (lf 368653) (lf 1116999922857476160) (lf 368653) (lf 368653)) (node (lf 6375989263) (lf 7379481350381815316524) (lf 6375989263) (lf 6375989263)) (node (lf 2105581) (lf 16577839214) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 3449251) (lf 9445804910420125663264) (lf 1269787)) (node (lf 516119) (lf 86871887822876) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 9150485886046581620800) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 8707556831907562078216) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 878300893584719896) (lf 130857453863016) (lf 8117414157133615939724)) (node (lf 68723839311925) (lf 105565599039546) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101304993) (lf 1112477078420455438) (lf 15101304993) (lf 15101304993)) (node (lf 70927023841401) (lf 8781370831999322030092) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286727) (lf 17249050873) (lf 8191345237617185357836) (lf 286727)) (node (lf 122606352326811) (lf 864776899690758172) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 138552693194836) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418583777378) (lf 9932529684) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 92919001325701) (lf 3195179) (lf 693635711039127572) (lf 92919001325701)) (node (lf 15369412777) (lf 878300895061114926) (lf 15369412777) (lf 15369412777)) (node (lf 11953940565910645915652) (lf 8265105201110486532124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846282987) (lf 12616958003) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670533) (lf 3277149) (lf 8191345245313766752282) (lf 117108525670533)) (node (lf 7449468943) (lf 1144030866671910996) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785941) (lf 9298276000423524368428) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 1112518865231642718) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 3309953) (lf 990900775847247940) (lf 33537319477275)) (node (lf 8120639541) (lf 116558836432926) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 720650710592782344) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 122054918258696) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8781316789903305113614) (lf 1335435)) (node (lf 8191210140627843104910) (lf 1144021518205829148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 6346382606463792283672) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 135800021352474) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1206988891270258692) (lf 3359031) (lf 103364025614356) (lf 1206988891270258692)) (node (lf 11745435815) (lf 878304193998700596) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575395639430) (lf 7895981169550786134046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 135804450734148) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671546515) (lf 3359079) (lf 999887084515262496) (lf 10671546515)) (node (lf 167130062749736) (lf 1117018065000661092) (lf 167130062749736) (lf 167130062749736)) (node (lf 1108007568553951382) (lf 9150449847353957941294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 7305541231908302716936) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569877) (lf 13087703092) (lf 1062971565098647620) (lf 51131384569877)) (node (lf 16711622809) (lf 139649252048936) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 1071955126732570632) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224653501) (lf 9445795890026731372552) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 7305757407988951777294) (lf 10000375941)) (node (lf 10625756967207516225564) (lf 1144001176099864606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 8486258964412544385052) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738601) (lf 1071941381091909658) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3375425) (lf 8191345242015231868948) (lf 1204243)) (node (lf 12416524425) (lf 1026927929907249210) (lf 12416524425) (lf 12416524425)) (node (lf 876635) (lf 9297996775047603634216) (lf 876635) (lf 876635)) (node (lf 131407411994799) (lf 16577691740) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84122774184073) (lf 3309935) (lf 140748226822176) (lf 84122774184073)) (node (lf 103916265447573) (lf 95667712540696) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846135515) (lf 9371981913024715604014) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 8781289765007005958152) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638229) (lf 16644137080) (lf 8707908146763358076998) (lf 103914654638229)) (node (lf 35738222026805) (lf 109962840309806) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 9396215820) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634616894) (lf 7305604284502109274124) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208351879) (lf 3162395) (lf 122055320911886) (lf 11208351879)) (node (lf 1008911880453079192) (lf 864785695783780396) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695649) (lf 7084360458003596869660) (lf 141300197695649) (lf 141300197695649)) (node (lf 16712016073) (lf 1112510064977739808) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801155093) (lf 3408201) (lf 103364428267546) (lf 46732801155093)) (node (lf 7315234829) (lf 1144021520621748288) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 9150368781461153497132) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 17181892736) (lf 811091) (lf 811091))) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 1044938474622844988) (lf 10404368998033204142098)) (node (lf 1515687) (lf 98966515908636) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 9371981922920320254016) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 720650711733633032) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022454295) (lf 954870333587488792) (lf 140753461313646) (lf 18144022454295)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 9529876494) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 8117414146134136815628) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 548899) (lf 17249050817) (lf 8560289126291302236172) (lf 548899)) (node (lf 122606352326799) (lf 954848892238331932) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 139652339056726) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906709733) (lf 990873288056397844) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803497552822404) (lf 3326251) (lf 8559982885914686996500) (lf 900803497552822404)) (node (lf 1026919682631073954) (lf 900815592314437678) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 56629748359175) (lf 9298167905236374257692) (lf 56629748359175) (lf 56629748359175)) (node (lf 68726792429613) (lf 1112510066856788028) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957885309074) (lf 3211615) (lf 8707908122574102265882) (lf 7822230220957885309074)) (node (lf 130854635823270) (lf 1117010368419266646) (lf 130854635823270) (lf 130854635823270)) (node (lf 1098999269653364884) (lf 7084360467899201519662) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131109) (lf 1062977067421630568) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 10469531676) (lf 14764703812) (lf 51129237069845)) (node (lf 3825541145) (lf 138549069316126) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001999) (lf 98415418048520) (lf 53332690001999) (lf 53332690001999)) (node (lf 114852675792889672658419772) (lf 140746616209416) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597603) (lf 3178761) (lf 7305604285601620901902) (lf 1597603)) (node (lf 18144022470681) (lf 837756401438113822) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 7379535382582227583000) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 12013748250) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 94568470126730) (lf 3506487) (lf 990873288056537108) (lf 94568470126730)) (node (lf 15503515811) (lf 963877534721294388) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 6641611585233067819048) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291535) (lf 130853897093188) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14429642887) (lf 3309929) (lf 1153009474127560736) (lf 14429642887)) (node (lf 417827) (lf 1135033563021803622) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 8486403089496225153070) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 8559919828922833928200) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 1153049056546455620) (lf 85837127663781805736280076)) (node (lf 4094124059) (lf 105564659515436) (lf 4094124059) (lf 4094124059)) (node (lf 122610245099679) (lf 806229005090111500) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664395965) (lf 5682263784414951669772) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1006706695) (lf 3326223) (lf 8781496933888400261134) (lf 1006706695)) (node (lf 106113677910173) (lf 900827139132686376) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592289) (lf 6641602571436743295004) (lf 4362592289) (lf 4362592289)) (node (lf 13282196222757367775272) (lf 1153019921233346586) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10134659219) (lf 3522881) (lf 9445777882225291624468) (lf 10134659219)) (node (lf 1044936279962468488) (lf 900827140743299136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925339) (lf 9371810772940340330536) (lf 1925339) (lf 1925339)) (node (lf 16040960233) (lf 15570722920) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715094446217) (lf 3391859) (lf 8781641058972081029152) (lf 101715094446217)) (node (lf 16443220149) (lf 109961363914776) (lf 16443220149) (lf 16443220149)) (node (lf 14967070875) (lf 9371810779537410097204) (lf 14967070875) (lf 14967070875)) (node (lf 13872496543863466164280) (lf 8559955857719852957704) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121508719763613) (lf 17046790270) (lf 129757136912476) (lf 121508719763613)) (node (lf 33539064504365) (lf 126455514972206) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585337444088905760) (lf 999897532962947084) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 141304358756543) (lf 8559982881516640485388) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 7305658333200028598407) (lf 3326235) (lf 140747018862606) (lf 7305658333200028598407)) (node (lf 811043) (lf 963864887586111532) (lf 811043) (lf 811043)) (node (lf 1153027620231119008) (lf 8486340029205837201436) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150634525732254580904) (lf 1112516662047604768) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83418980840616371656237074) (lf 3260747) (lf 990876586591420442) (lf 83418980840616371656237074)) (node (lf 59927477723149) (lf 1026930679290298440) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 7896017206044386557996) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1112516666074136668) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 3416479) (lf 108864268189756) (lf 87421711769747)) (node (lf 1466535) (lf 116558702215196) (lf 1466535) (lf 1466535)) (node (lf 123709890977949) (lf 9150611991234194735176) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 103363220307976) (lf 16980598971) (lf 16980598971))) (node (node (lf 34636831121423) (lf 1035935126880305176) (lf 9445777921807710224476) (lf 34636831121423)) (node (lf 95509714830349899919622172) (lf 117660629778496) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504023779) (lf 990890333842407438) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 990868890010025996) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1204357) (lf 141303956119745) (lf 5682263785514463297550) (lf 1204357)) (node (lf 105014032031887) (lf 1008913529384468508) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 139653010145376) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 1153002877057654804) (lf 1892455) (lf 1892455))) (node (node (lf 900812294652502148) (lf 3309873) (lf 87970862596116) (lf 900812294652502148)) (node (lf 1026919682631073924) (lf 1008913530592428078) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 98531217821735768159698950) (lf 9371972895929856196636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399468076) (lf 1071960072789655603) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1237015) (lf 3375457) (lf 7305757417884556427296) (lf 1237015)) (node (lf 3154485289) (lf 1035951072684589152) (lf 3154485289) (lf 3154485289)) (node (lf 1761367) (lf 9150395804158429397038) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1112519965682810988) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 11275427880) (lf 15972810820) (lf 18143888187405)) (node (lf 12416622761) (lf 102265856147496) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 990866690986631176) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768189) (lf 9445723832432693313544) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 9445426598155821203470) (lf 1409359877)) (node (lf 53328528793625) (lf 954870333990141982) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 8412426952121298173980) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 1112510064575086618) (lf 1908841) (lf 1908841))) (node (node (lf 1216014783430647814) (lf 3440955) (lf 8117459186528457113620) (lf 1216014783430647814)) (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 9150368779262130241576) (lf 13490512009) (lf 13490512009)) (node (lf 13503516619794991923246) (lf 13288529990) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619751945) (lf 3260781) (lf 8707755003485306273824) (lf 18143619751945)) (node (lf 1466531) (lf 1144050654123114616) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 8412724199592309817390) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 5460875831733246869512) (lf 991351) (lf 991351))) (node (node (lf 121506840682651) (lf 14362435670) (lf 122059079008326) (lf 121506840682651)) (node (lf 105016045559963) (lf 123156845821996) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973726) (lf 846775145632071692) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872513900345000124) (lf 7305577262904345001996) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1044913185855406094) (lf 1543626759)) (node (lf 123708011454623) (lf 1116999921246863400) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543137) (lf 8264916049926136627228) (lf 4362543137) (lf 4362543137)) (node (lf 15638257865) (lf 135800424005664) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161240211) (lf 3227973) (lf 87971265249306) (lf 14161240211)) (node (lf 1342130966965370924) (lf 1008913531800387648) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989319) (lf 8486529186987256873000) (lf 6375989319) (lf 6375989319)) (node (lf 1958121) (lf 16577822828) (lf 1958121) (lf 1958121))) (node (node (lf 828750302635278484) (lf 3252619) (lf 8781695102167609573408) (lf 828750302635278484)) (node (lf 516153) (lf 125354526933016) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 8412670162993851039802) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 6936669400828223897608) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730829) (lf 878288798956634136) (lf 129757271130206) (lf 121508719730829)) (node (lf 68723570860077) (lf 102266661453876) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 1112518859728715788) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 8117288045344570212364) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098481635332) (lf 3490079) (lf 8781650056275731136526) (lf 9740061028098481635332)) (node (lf 12148088995) (lf 1035935128222482476) (lf 12148088995) (lf 12148088995)) (node (lf 581699) (lf 8265042150715703230492) (lf 581699) (lf 581699)) (node (lf 893035) (lf 1071944679626792992) (lf 893035) (lf 893035))) (node (node (lf 86321931657363) (lf 3490133) (lf 1153006175592677402) (lf 86321931657363)) (node (lf 130304812884109) (lf 1144024269602144328) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 9297996777246626889772) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1071977669606621276) (lf 2056439) (lf 2056439))) (node (node (lf 6862900449933387776138) (lf 3359103) (lf 127555966140476) (lf 6862900449933387776138)) (node (lf 2023615) (lf 136349911810076) (lf 2023615) (lf 2023615)) (node (lf 123709890928797) (lf 9150621013826612281444) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 108860778528776) (lf 16846250171) (lf 16846250171))) (node (node (lf 52228882915343) (lf 711654512359882780) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187757) (lf 136352327729216) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772442787) (lf 1153019920428040206) (lf 15772442787) (lf 15772442787)) (node (lf 14167680481138641207360) (lf 108861046964236) (lf 14167680481138641207360) (lf 14167680481138641207360)))))) (node (node (node (node (node (lf 286725) (lf 141304358969537) (lf 129751768203276) (lf 286725)) (node (lf 88521357615255) (lf 878300893853155356) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399599773) (lf 138551887888456) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930430971973) (lf 81368424275988) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 92919001325703) (lf 3457321) (lf 9445804900524521013262) (lf 92919001325703)) (node (lf 12148121769) (lf 1144008872681259052) (lf 12148121769) (lf 12148121769)) (node (lf 11953940565910847266882) (lf 8412670146501176623132) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906726115) (lf 1153057305031344160) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525703317) (lf 3178845) (lf 129752707727386) (lf 117108525703317)) (node (lf 3154436111) (lf 1117009268907638868) (lf 3154436111) (lf 3154436111)) (node (lf 64327135043605) (lf 8265105209906579554348) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056371) (lf 1044957171353976926) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 3178881) (lf 8560280145480326545468) (lf 1286173)) (node (lf 4362543157) (lf 95668115193886) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520860) (lf 806222407751811080) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732019293) (lf 8781541966586139164680) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1335431) (lf 3219847) (lf 8117234003248553295886) (lf 1335431)) (node (lf 7010483411371519295630) (lf 1134992877333479452) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298010295745849426076) (lf 139654620758136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407277777123) (lf 846761396367941658) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 147336437276676) (lf 3473717) (lf 8781370836397368541204) (lf 147336437276676)) (node (lf 3154436131) (lf 1116999921649516590) (lf 3154436131) (lf 3154436131)) (node (lf 1035945575462789314) (lf 9372062967922403770396) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639725) (lf 974916) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671562903) (lf 3375461) (lf 891800691847757856) (lf 10671562903)) (node (lf 167128854790184) (lf 1144037459983581280) (lf 167128854790184) (lf 167128854790184)) (node (lf 118211661586583) (lf 7379562416274619760686) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 5682227753418909384712) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384602653) (lf 11677491246) (lf 1071977664975962180) (lf 51131384602653)) (node (lf 16711688377) (lf 126455112319016) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 1112516660436992008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719069) (lf 8781695088973470040072) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 8707583856803861233678) (lf 9463472261)) (node (lf 53330676293657) (lf 1116999920575774750) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 7379454319987958022172) (lf 12819325103) (lf 12819325103)) (node (lf 66527500754985) (lf 1044933530176258074) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95667109314694) (lf 3309885) (lf 129752305074196) (lf 95667109314694)) (node (lf 11342766217) (lf 954870335869190202) (lf 11342766217) (lf 11342766217)) (node (lf 876623) (lf 9297969753449839362088) (lf 876623) (lf 876623)) (node (lf 17114718439) (lf 1071965574978715718) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330428896601853558792) (lf 3244399) (lf 127554087092256) (lf 10330428896601853558792)) (node (lf 93091568025198314593337364) (lf 86871619387416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255135771) (lf 9371972905825460846638) (lf 8255135771) (lf 8255135771)) (node (lf 2089207) (lf 78074452492296) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 15301959780) (lf 8560280150977884684358) (lf 121506572230797)) (node (lf 1126003273486450842) (lf 139649520484396) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329693) (lf 1112497969007476748) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726687) (lf 5903651734897633214476) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 8191246159524894654478) (lf 11208302727)) (node (lf 864779649745649816) (lf 878300894926897196) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744801) (lf 6862972507520915324956) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638241449) (lf 10738393120) (lf 15638241449) (lf 15638241449))) (node (node (lf 46730922074131) (lf 3211591) (lf 9445453626350655242266) (lf 46730922074131)) (node (lf 892973) (lf 1135012668542779456) (lf 892973) (lf 892973)) (node (lf 7449731087) (lf 7822203208151649861676) (lf 7449731087) (lf 7449731087)) (node (lf 2105577) (lf 17180917811) (lf 2105577) (lf 2105577))) (node (node (lf 32437673631771) (lf 3473785) (lf 891816085010546748) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 92369446043676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 9298059838636526469184) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 8781343808202534502408) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414155484147122316) (lf 878304192119652376) (lf 140753058660456) (lf 8117414155484147122316)) (node (lf 35738221912093) (lf 116560715481146) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 846775145766289422) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841377) (lf 846753700323491852) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548871) (lf 141304224751841) (lf 8560280119092047478796) (lf 548871)) (node (lf 88521357582479) (lf 878307490923020316) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 139652204838996) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604255219359170628) (lf 12013699092) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 110511187370117) (lf 3244331) (lf 7305604288900155785236) (lf 110511187370117)) (node (lf 15369412781) (lf 837765197531136046) (lf 15369412781) (lf 15369412781)) (node (lf 1630279) (lf 9371909845535072895004) (lf 1630279) (lf 1630279)) (node (lf 1126030764565946594) (lf 12617441340) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117110136348821) (lf 3293533) (lf 8560280126788628873242) (lf 117110136348821)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 9372062976718496792620) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056518695862450) (lf 1071978769118249054) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521691) (lf 10201686040) (lf 999907975236206660) (lf 51129505521691)) (node (lf 4362543145) (lf 117658348077086) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034775) (lf 806232303356608520) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889361469) (lf 127552476479496) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597579) (lf 3514795) (lf 9445399576558056931342) (lf 1597579)) (node (lf 8191210140627843072142) (lf 774706006654812190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 9150359763266782461976) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 891797393312735258) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774704907278172292) (lf 3408183) (lf 8117414150532183326740) (lf 774704907278172292)) (node (lf 11342766215) (lf 878307492533633076) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 8264916051025648255006) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598572) (lf 135804584968260) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642899) (lf 3408231) (lf 1044923081460056096) (lf 14429642899)) (node (lf 1466419) (lf 1135032463510175844) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 9298023799943902789678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 76974940848136) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569869) (lf 12483387450) (lf 1071978764487606340) (lf 51131384569869)) (node (lf 9150449853405299277976) (lf 95669054717996) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 1153019920025387016) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224522429) (lf 9445804897225986129928) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1155205) (lf 3244303) (lf 103363622961166) (lf 1155205)) (node (lf 10625756967207516225560) (lf 1144021518340046878) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325167) (lf 9150341751067296202780) (lf 17114325167) (lf 17114325167)) (node (lf 57731139051561) (lf 1071955127940530202) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1543675923) (lf 3408193) (lf 8560280123490093989908) (lf 1543675923)) (node (lf 15637881001) (lf 1116999922454822970) (lf 15637881001) (lf 15637881001)) (node (lf 1486246157188972610) (lf 9371783751342576058408) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203773485231) (lf 14898937907) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929289) (lf 3342703) (lf 8191345248612301635616) (lf 88520954929289)) (node (lf 134702859493557) (lf 98966247473176) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832853147) (lf 9298276001523035996206) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710259515496) (lf 9445372551661757775880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506840682645) (lf 16644595832) (lf 9445804931310846591046) (lf 121506840682645)) (node (lf 35738222026797) (lf 116559910174766) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337444088922204) (lf 16577036300) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457101795695841518534718) (lf 84671790792716) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355835527) (lf 3195163) (lf 127552879132686) (lf 13355835527)) (node (lf 1008911880453062808) (lf 878307491996762156) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 869299194305118368) (lf 7084387479601361141788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712016041) (lf 999887084515123232) (lf 16712016041) (lf 16712016041))) (node (node (lf 46732801187861) (lf 3162443) (lf 8117414153830718210074) (lf 46732801187861)) (node (lf 4094009357) (lf 954873085252239432) (lf 4094009357) (lf 4094009357)) (node (lf 14430150867) (lf 9297942734051098345516) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 1112511168515915868) (lf 811059) (lf 811059))) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 1062952873400762428) (lf 10404369013426501156891)) (node (lf 1515671) (lf 102265050841116) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 9372062987713613070400) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114833147) (lf 87970057289736) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022454287) (lf 963877532842246168) (lf 9445732885811436437596) (lf 18144022454287)) (node (lf 68723570810909) (lf 139650460008506) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181475939) (lf 12013649934) (lf 7181475939) (lf 7181475939)) (node (lf 70927023611969) (lf 8560136003903971360780) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224555201) (lf 8707863078881247084556) (lf 9518817198302440767492)) (node (lf 122608365609119) (lf 954870333855924252) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 126458870415456) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443580645) (lf 1112510064172433428) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3178801) (lf 9445426601454356086804) (lf 900812293645844612)) (node (lf 1026915284316078212) (lf 900827139535339566) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 98530627489893313900199942) (lf 9371954881531346681884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441399517284) (lf 999902477677985843) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7822230218758660702340) (lf 3277151) (lf 9445777885523826507802) (lf 7822230218758660702340)) (node (lf 130853629116558) (lf 1135024766928781398) (lf 130853629116558) (lf 130853629116558)) (node (lf 134154714497172) (lf 7379508373079091216430) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131093) (lf 1071984266676387944) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 13087506460) (lf 14898937924) (lf 33537051025421)) (node (lf 8120639529) (lf 139648580960286) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 891811141637423112) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 8560280116893024223240) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 84671925010446) (lf 7158066364012550996100)) (node (lf 35736342749213) (lf 878304192522305566) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 6862900449926877265948) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 16577151002) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3522871) (lf 1062930883168206868) (lf 1171471)) (node (lf 11745419399) (lf 1008913530995081268) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 7084333443002902364200) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438291503) (lf 140749501890628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 108862389141536) (lf 7895918115861830975622)) (node (lf 417811) (lf 1144040762276560998) (lf 417811) (lf 417811)) (node (lf 6376104027) (lf 9150485876150976970798) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 8707493781512778776584) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223397525) (lf 13423370312) (lf 1153051255569743940) (lf 88521223397525)) (node (lf 4228341787) (lf 109962706092076) (lf 4228341787) (lf 4228341787)) (node (lf 140202699612319) (lf 1112473779751305228) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104127525053) (lf 5903624713299868942348) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 891790796243107854) (lf 1543577607)) (node (lf 123705863954589) (lf 954870334661230632) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362575905) (lf 6862963500321660567580) (lf 4362575905) (lf 4362575905)) (node (lf 15638257893) (lf 1153057304628690970) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403094675) (lf 3547567) (lf 9445795896623801139220) (lf 10403094675)) (node (lf 3959808045) (lf 954870336271843392) (lf 3959808045) (lf 3959808045)) (node (lf 1794187) (lf 8412616109902717845544) (lf 1794187) (lf 1794187)) (node (lf 17248936173) (lf 15570231400) (lf 17248936173) (lf 17248936173))) (node (node (lf 101715631349897) (lf 3424627) (lf 9445723845626832846880) (lf 101715631349897)) (node (lf 134702859460757) (lf 116558433779736) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569883) (lf 9298185932829023305780) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259417144) (lf 8707529810309797806088) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386137229) (lf 17047249022) (lf 130856648556636) (lf 103914386137229)) (node (lf 33539064504349) (lf 136351119769646) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 1112511163147206668) (lf 15101321437) (lf 15101321437)) (node (lf 140203773386943) (lf 6936696424625011425292) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122313) (lf 3490077) (lf 8707854072781503954958) (lf 1122313)) (node (lf 1368227) (lf 963877534184423468) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901280) (lf 9150422815860589019164) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1925227) (lf 1062937480237834272) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840614172431630340) (lf 3293515) (lf 999883785980379162) (lf 83418980840614172431630340)) (node (lf 12684992653) (lf 1035937878545055816) (lf 12684992653) (lf 12684992653)) (node (lf 14430134419) (lf 9297969755648862617644) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1062970470351863900) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 3441021) (lf 8117459208518689669180) (lf 102815008792731)) (node (lf 1466519) (lf 117658213859356) (lf 1466519) (lf 1466519)) (node (lf 139103053766869) (lf 9150620998433449492552) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816747) (lf 8560136001704948105224) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165839) (lf 1116999920173121560) (lf 9445795936206219739228) (lf 52229017165839)) (node (lf 95509714816837451367415836) (lf 123158187999296) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772459235) (lf 1044933529370951694) (lf 15772459235) (lf 15772459235)) (node (lf 70926620958785) (lf 1062926485121695756) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 5903624714399380570126) (lf 1335429)) (node (lf 122606218076303) (lf 1026927927893983260) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 138553766936676) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029942616135) (lf 1153019920830693396) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3326257) (lf 8117288049742616723476) (lf 1155211)) (node (lf 1368103) (lf 1026927929101942830) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9150620974244193681436) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726117) (lf 1071960077420576828) (lf 15906726117) (lf 15906726117))) (node (node (lf 2080579607) (lf 3440993) (lf 103364830920736) (lf 2080579607)) (node (lf 4362461229) (lf 1117015862219309152) (lf 4362461229) (lf 4362461229)) (node (lf 52232641470535) (lf 9297969756748374245422) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 1153051258992459884) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 13087604776) (lf 17180917828) (lf 33537319477269)) (node (lf 12416622745) (lf 105564391079976) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938719) (lf 990890333439754248) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105067180253) (lf 8560289124092278980616) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 6936696425724523053070) (lf 4630585349)) (node (lf 53330676293663) (lf 963877533244899358) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 9297870667660967264284) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755045) (lf 999883785980239898) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1216014783430770703) (lf 3506491) (lf 8560181044298291658772) (lf 1216014783430770703)) (node (lf 2751782921) (lf 864793392365174842) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147913) (lf 9297942731852075089960) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584176538449985582) (lf 16577511494) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 31338296188949) (lf 3309933) (lf 8781541979780278698016) (lf 31338296188949)) (node (lf 1466515) (lf 1144050657881211000) (lf 1466515) (lf 1466515)) (node (lf 6376087635) (lf 8486511175887282241582) (lf 6376087635) (lf 6376087635)) (node (lf 1040503) (lf 5682236760618164142088) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 14362894422) (lf 127556637229126) (lf 86322065875085)) (node (lf 138001394393243) (lf 125355869110316) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465621479582) (lf 1112492471449255948) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872513899808129212) (lf 81373255860236) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617368583) (lf 3293461) (lf 1062927584633323534) (lf 2617368583)) (node (lf 106113677893785) (lf 1135014319756378152) (lf 106113677893785) (lf 106113677893785)) (node (lf 8657575969) (lf 8486276978811053899804) (lf 8657575969) (lf 8657575969)) (node (lf 15638257833) (lf 891800691847618592) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 8117288053041151606810) (lf 7748434236364146507923)) (node (lf 1342130966965354530) (lf 1026927930309902400) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731143) (lf 9150611973642008690728) (lf 7449731143) (lf 7449731143)) (node (lf 2105583) (lf 15972810803) (lf 2105583) (lf 2105583))) (node (node (lf 828746454143238280) (lf 3375481) (lf 9445777888822361391136) (lf 828746454143238280)) (node (lf 516147) (lf 136349643374616) (lf 516147) (lf 516147)) (node (lf 68725718605909) (lf 8486457139288823463994) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284664) (lf 84671522357256) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6936696433977169445004) (lf 774702708119928856) (lf 130856782774366) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 105565196386356) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 1071955127001006092) (lf 15101321377) (lf 15101321377)) (node (lf 9445881518900173848766) (lf 8191075021639542636556) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205143286557491204) (lf 3522847) (lf 8781695092272004923406) (lf 9740205143286557491204)) (node (lf 15369314467) (lf 1116987274916986924) (lf 15369314467) (lf 15369314467)) (node (lf 1630403) (lf 8412616103305648078876) (lf 1630403) (lf 1630403)) (node (lf 7449960547) (lf 1071955128343183392) (lf 7449960547) (lf 7449960547))) (node (node (lf 99516071190675) (lf 3359063) (lf 108861986488346) (lf 99516071190675)) (node (lf 129754989961356) (lf 963886881576763476) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132995625029) (lf 7379562415175108132908) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 1153042459476590643) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 3383707) (lf 129754989428796) (lf 8043492070650799079562)) (node (lf 1368215) (lf 138548935098396) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 135800021213210) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 8117459179931387346952) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882882575) (lf 878288799225069596) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 138551351017536) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 693635709898276884) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249067261) (lf 8117459182130410602508) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 548869) (lf 17249067233) (lf 130851279847436) (lf 548869)) (node (lf 88521357615247) (lf 837755301926486044) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 139651399532616) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328477483077) (lf 98416223354900) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 110511187370119) (lf 3522857) (lf 5903651739295679725588) (lf 110511187370119)) (node (lf 11611218053) (lf 1144021519279570988) (lf 11611218053) (lf 11611218053)) (node (lf 11953868501719538221060) (lf 8486457122796149047324) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846266603) (lf 891816085010481203) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190661) (lf 3195229) (lf 130852219371546) (lf 99516071190661)) (node (lf 7449468943) (lf 1135023663659057236) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262509879364) (lf 9371909854331165917228) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859795) (lf 1112516666208354398) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 3211649) (lf 8707908141265799938108) (lf 18143888236565)) (node (lf 3825639465) (lf 105563719991326) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703452) (lf 693629112828510216) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558109) (lf 9445624753240890982408) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1597575) (lf 3227907) (lf 8559955861018387841038) (lf 1597575)) (node (lf 8191075032088930599054) (lf 1135014318951071772) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808193998979228) (lf 139654889193596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608643271) (lf 846775146571595802) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 147337511018500) (lf 3506485) (lf 9445453623052120358932) (lf 147337511018500)) (node (lf 6912598055) (lf 1135002772938129454) (lf 6912598055) (lf 6912598055)) (node (lf 963880284776317062) (lf 9372080982320913285148) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980484325) (lf 2023492) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893319) (lf 3391845) (lf 10737975328) (lf 10268893319)) (node (lf 167130062766124) (lf 1144037463741677664) (lf 167130062766124) (lf 167130062766124)) (node (lf 122609976533143) (lf 8412580084404233699374) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 6936606350433440595976) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 13087653934) (lf 1153042459476590660) (lf 33537050976269)) (node (lf 12416524441) (lf 136350717116456) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 1062947927477813256) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719037) (lf 9445777875628221857800) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 9445453619753585475598) (lf 10000343173)) (node (lf 10625612834976808796184) (lf 1134993976845107230) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325087) (lf 7822176177757792567324) (lf 12819325087) (lf 12819325087)) (node (lf 57731273269289) (lf 1062947928685772826) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95668115988618) (lf 3326269) (lf 130851816718356) (lf 95668115988618)) (node (lf 15637749927) (lf 963877535123947578) (lf 15637749927) (lf 15637749927)) (node (lf 745539) (lf 7084387486198430908456) (lf 745539) (lf 745539)) (node (lf 16040911023) (lf 1153030368271532102) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330428900450345598984) (lf 3260783) (lf 129753110380576) (lf 10330428900450345598984)) (node (lf 11363716797751741530132) (lf 92369177608216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967087323) (lf 9150620984139798331438) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 8117206978352254140424) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730843) (lf 15302418532) (lf 8707854103567829532742) (lf 121508719730843)) (node (lf 1126004372998078618) (lf 98967723868206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051105) (lf 9395658764) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711704186634747998) (lf 6936669403027247153164) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 8560181040999756775438) (lf 13355786375)) (node (lf 1008894837821505688) (lf 837764098019508268) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171361) (lf 7822203199355556839452) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835899593) (lf 16577200160) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3227975) (lf 846761396904886298) (lf 29139004497941)) (node (lf 4094009357) (lf 1135014321366990912) (lf 4094009357) (lf 4094009357)) (node (lf 1843401) (lf 8264925065921484406828) (lf 1843401) (lf 1843401)) (node (lf 140753462198504) (lf 17181335680) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 50031738724379) (lf 3506553) (lf 12617023548) (lf 50031738724379)) (node (lf 1515699) (lf 94568469331996) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 9298167925027583557696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615723) (lf 9445426594857286320136) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414157133615890572) (lf 878307490654584856) (lf 130857722298476) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821409) (lf 98415820701710) (lf 17248821409) (lf 17248821409)) (node (lf 70927023841345) (lf 7305757406889440149516) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286739) (lf 141304224751809) (lf 8707854071681992327180) (lf 286739)) (node (lf 122606352326807) (lf 900805696709787676) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 123159664394326) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638241507) (lf 9933086740) (lf 15638241507) (lf 15638241507))) (node (node (lf 110512261243017) (lf 3260715) (lf 84672327663636) (lf 110512261243017)) (node (lf 15369412741) (lf 864786795295408174) (lf 15369412741) (lf 15369412741)) (node (lf 56630687899719) (lf 8412724189696705167388) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 16577429564) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 3342685) (lf 8707854079378573721626) (lf 6641530511650192507012)) (node (lf 131404458745999) (lf 1026938375871692886) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283858) (lf 9372080991117006307372) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007157) (lf 1153043562411065438) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 13087473688) (lf 1044943972181000260) (lf 15944730714125)) (node (lf 4362543129) (lf 123155906297886) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 846751500763291656) (lf 69825498701915) (lf 69825498701915)) (node (lf 68727329366109) (lf 129751499767816) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3547567) (lf 6936669404126758780942) (lf 1335443)) (node (lf 8191210140077751713934) (lf 783713205909569566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 7084333434206809341976) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 891811142845382682) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 85771370446980) (lf 3424567) (lf 891794094777991188) (lf 85771370446980)) (node (lf 15503532199) (lf 900827139937992756) (lf 15503532199) (lf 15503532199)) (node (lf 57729259987013) (lf 9371720695450234617886) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 127555362160708) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3424615) (lf 1062937480237973536) (lf 10671546503)) (node (lf 434227) (lf 1144039662764933220) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 8265042160611307880494) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 8117197971152999383048) (lf 16980549845) (lf 16980549845))) (node (node (lf 85835946946058649289785356) (lf 13087752250) (lf 1062977062656868420) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 98967589650476) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 1153057303420731400) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 78074720927756) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1220741) (lf 3260687) (lf 8117414147233648443406) (lf 1220741)) (node (lf 10625756967207516209176) (lf 878296496611885096) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 9297915703657241051164) (lf 17114325151) (lf 17114325151)) (node (lf 66527500509225) (lf 1112519960179884058) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 3440961) (lf 8707854076080038838292) (lf 1812111379)) (node (lf 15637749897) (lf 1135014320964337722) (lf 15637749897) (lf 15637749897)) (node (lf 1794243) (lf 9150449844055423057960) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 16577708126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954912905) (lf 3482023) (lf 8560280130087163756576) (lf 88520954912905)) (node (lf 12416622741) (lf 102264782405656) (lf 12416622741) (lf 12416622741)) (node (lf 14967070931) (lf 7084387492795500675124) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 7305577260705321746440) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638221) (lf 16912572540) (lf 122060555403356) (lf 103914654638221)) (node (lf 35738222026781) (lf 123156980039726) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 990890333708189708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304358985951) (lf 8117261023746805940236) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355901063) (lf 3277083) (lf 129751902421006) (lf 13355901063)) (node (lf 1335331) (lf 900827139401121836) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 8264979100320919928860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638012073) (lf 1044923081459916832) (lf 15638012073) (lf 15638012073))) (node (node (lf 83417800140907063963435012) (lf 3195211) (lf 8560136011600552755226) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 963880284506996808) (lf 7315365933) (lf 7315365933)) (node (lf 14698586323) (lf 6862999537914772619308) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 1044956066809086003) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426366930962) (lf 3375485) (lf 1071960072789721148) (lf 10404369013426366930962)) (node (lf 2023609) (lf 105563585773596) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 9372081002112122585152) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599019) (lf 8707583853505326350344) (lf 16980599019) (lf 16980599019))) (node (node (lf 34636831121435) (lf 1008913529116033048) (lf 8707908158857985982556) (lf 34636831121435)) (node (lf 68723570745373) (lf 109964048269376) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778806307) (lf 9530433550) (lf 6778806307) (lf 6778806307)) (node (lf 70926889590881) (lf 891789696731480076) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1106053) (lf 17249018081) (lf 8707908114877520871436) (lf 1106053)) (node (lf 87421577519247) (lf 963877533110681628) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 136354475212896) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443613413) (lf 1044933529773604884) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3211569) (lf 6936696429023057936404) (lf 7379454317793297612932)) (node (lf 1026919682362589316) (lf 954870335063883822) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 98531217785703672605851654) (lf 8486529180390187106332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639370194860933164) (lf 1044938474622779443) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 9445795899922336022554) (lf 7822230220957683957892)) (node (lf 130854635823246) (lf 1144031966183538774) (lf 130854635823246) (lf 130854635823246)) (node (lf 1098999269653364884) (lf 8412526041208705155118) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131061) (lf 1153049059969204328) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 10604339230) (lf 15570108484) (lf 51129237069837)) (node (lf 8120639513) (lf 94569274638376) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 1112497968739041288) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768237) (lf 8707854069482969071624) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1089541) (lf 3227913) (lf 8559982882616152113166) (lf 1089541)) (node (lf 53328528793629) (lf 864777999202385950) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228243487) (lf 7895918118056491204636) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266164902) (lf 990876586591281178) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1215997190170861574) (lf 3359035) (lf 1153002877057794068) (lf 1215997190170861574)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 1477237857281687560) (lf 8264925063722461151272) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13503584176538450182222) (lf 140754065293380) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1253401) (lf 3195245) (lf 8117459193125526880288) (lf 1253401)) (node (lf 1482931) (lf 1135043454868357240) (lf 1482931) (lf 1482931)) (node (lf 6241869907) (lf 9298059828740921819182) (lf 6241869907) (lf 6241869907)) (node (lf 16443416757) (lf 8781280757807751200776) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223397517) (lf 14228217940) (lf 1153052355081388100) (lf 88521223397517)) (node (lf 8254873627) (lf 116559775957036) (lf 8254873627) (lf 8254873627)) (node (lf 140202699579551) (lf 806232303625043980) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131228) (lf 6936642381429482881036) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 9530015758) (lf 2617319431)) (node (lf 106113677910169) (lf 1008913530189774888) (lf 106113677910169) (lf 106113677910169)) (node (lf 8657575997) (lf 7084324429206577840156) (lf 8657575997) (lf 8657575997)) (node (lf 128108608659625) (lf 846764694902824992) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161191059) (lf 3178821) (lf 9445804903823055896596) (lf 14161191059)) (node (lf 1342104577880981538) (lf 963877535526600768) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925259) (lf 8486403086197690269736) (lf 1925259) (lf 1925259)) (node (lf 1958125) (lf 16577790056) (lf 1958125) (lf 1958125))) (node (node (lf 6789122479188201341064) (lf 3473779) (lf 8707863089876363362336) (lf 6789122479188201341064)) (node (lf 16443154581) (lf 117657945423896) (lf 16443154581) (lf 16443154581)) (node (lf 16846119067) (lf 9150449853951027707962) (lf 16846119067) (lf 16846119067)) (node (lf 136905641238713) (lf 8781316786604770230280) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572181645) (lf 878287699444989976) (lf 140752253354076) (lf 121506572181645)) (node (lf 68723570860085) (lf 138550143057966) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 1044933529236733964) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 720652910756888588) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134925950983) (lf 3359007) (lf 9445723835731228196878) (lf 40134925950983)) (node (lf 1859747) (lf 1008900883859898412) (lf 1859747) (lf 1859747)) (node (lf 1597507) (lf 9371783744745506291740) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 1062947929088426016) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371454885892) (lf 3342667) (lf 1044919782925172762) (lf 83418980840616371454885892)) (node (lf 15906349229) (lf 1117002671837872200) (lf 15906349229) (lf 15906349229)) (node (lf 14698569875) (lf 7084387488397454164012) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1112518865097424988) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 3473789) (lf 120958896275516) (lf 120407194837147)) (node (lf 1564839) (lf 123155772080156) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 9371981927318366765128) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816731) (lf 8781496930589865377800) (lf 17114816731) (lf 17114816731))) (node (node (lf 17044242358287) (lf 1135014318682636312) (lf 9445804943405474496604) (lf 17044242358287)) (node (lf 95509714830349899516968988) (lf 125357211287616) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772475619) (lf 1062947927880466446) (lf 15772475619) (lf 15772475619)) (node (lf 14167680482238421270592) (lf 1071933684510654476) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 1597573) (lf 9482770506747171569856) (lf 6936642382528994508814) (lf 1597573)) (node (lf 122608365592731) (lf 1035913685531148316) (lf 122608365592731) (lf 122608365592731)) (node (lf 7084401006900703232156) (lf 139653278580836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 108203214782563847118798886) (lf 1153002877058211860) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171595) (lf 3375413) (lf 8191075026037589147668) (lf 1171595)) (node (lf 2751782947) (lf 1035923581135798318) (lf 2751782947) (lf 2751782947)) (node (lf 118210990497927) (lf 9298194926834138529820) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 108863664209988) (lf 16980484331) (lf 16980484331))) (node (node (lf 5838675991) (lf 3490145) (lf 8117414157129253093408) (lf 5838675991)) (node (lf 4362461225) (lf 1117015865977405536) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248672278) (lf 7084387489496965791790) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564565) (lf 1153057310131617900) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521685) (lf 11543863340) (lf 999920069864292420) (lf 51129505521685)) (node (lf 16711622837) (lf 109962437656616) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 999897532694511624) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 8707863076682223829000) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 720654010268516366) (lf 1409392645)) (node (lf 35736342732825) (lf 1008913529518686238) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 9371657643955939688476) (lf 12953575599) (lf 12953575599)) (node (lf 57731273498697) (lf 999897533902471194) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593105864873598982) (lf 3522875) (lf 120956211920916) (lf 9961593105864873598982)) (node (lf 3825541129) (lf 878307492936286266) (lf 3825541129) (lf 3825541129)) (node (lf 15638012041) (lf 9371729708147047514152) (lf 15638012041) (lf 15638012041)) (node (lf 16040943847) (lf 990900775847247923) (lf 16040943847) (lf 16040943847))) (node (node (lf 31337759285257) (lf 3342701) (lf 9445624766435030515744) (lf 31337759285257)) (node (lf 1482805) (lf 1144052853146370172) (lf 1482805) (lf 1482805)) (node (lf 8255168603) (lf 8486529190285791756334) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 5903597689503081414664) (lf 974951) (lf 974951))) (node (node (lf 103914386186389) (lf 15033524320) (lf 129755660517446) (lf 103914386186389)) (node (lf 855787295844221082) (lf 126455380754476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621446814) (lf 98415686483980) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9335178535360133824700) (lf 8117234002149041668108) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 1071934784022282254) (lf 4764852231)) (node (lf 123705863938201) (lf 1144021519011135528) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241696) (lf 9150359765465805717532) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 891811143248035872) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 3293509) (lf 8191075029336124031002) (lf 1220629)) (node (lf 1417261) (lf 1035935129564659776) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 9150620980841263448104) (lf 5302181903) (lf 5302181903)) (node (lf 17248919785) (lf 15973376110) (lf 17248919785) (lf 17248919785))) (node (node (lf 828750302635278472) (lf 3408249) (lf 8781713116566119088160) (lf 828750302635278472)) (node (lf 417815) (lf 138548666662936) (lf 417815) (lf 417815)) (node (lf 68725987057749) (lf 9150539925943575281722) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 8191047997842755108872) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117288054694580748428) (lf 878296495538143256) (lf 140752387571806) (lf 8117288054694580748428)) (node (lf 35738221977645) (lf 116560312827956) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 1153019920293822476) (lf 141302345490593) (lf 141302345490593)) (node (lf 9408965512754617893054) (lf 8560009903114404757516) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152082650513412) (lf 3178785) (lf 9445777878926756741134) (lf 9740205152082650513412)) (node (lf 12148121763) (lf 1116999921515298860) (lf 12148121763) (lf 12148121763)) (node (lf 1728707) (lf 8486403079600620503068) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 1112519960582537248) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516339626131) (lf 3408215) (lf 120956614574106) (lf 99516339626131)) (node (lf 1433647) (lf 1008922877850550356) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9150449846254446313516) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 1153042462899437660) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539944263818) (lf 3408255) (lf 130854501072956) (lf 8043618172539944263818)) (node (lf 2023591) (lf 139648446742556) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 135800423866400) (lf 139103053717661) (lf 139103053717661)) (node (lf 9372081034554964132026) (lf 8191246156226359771144) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550798358) (lf 756690508633669660) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399665325) (lf 139650862661696) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 720657307662549012) (lf 1876069) (lf 1876069)) (node (lf 141304359002337) (lf 120955675049996) (lf 141304359002337) (lf 141304359002337)))))))
set_option maxRecDepth 524288 in
private def p39259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b863a183a90e4a19b43ad52df8cda254295bc72d256d4b7604e92bca5b70e8456cc44308dd146656c8518964b04242c148fda5a623f256ccad916494b660d58fcea5af1fc455352cd88924b32454c55b03c520be41788a8868b0cbc1a252c58e8a1db43eb48f992e623e20a2d2c502894b5619b840f07321cc41ac52d392fa2572968c9cf0fe226c2442c94f11094b3e050809f0b62089a966c0a125970ce43bc83c6a577027417e802b00324aea964c6ab0f792c9657487f516494b1e467896192c62582962c82d12cd2b663f487eb15b14b0e3648314a543028419c92a0a5831db43dc52bf910a253c4b252b9866e0e641ac422ba57208aa95ec6ab05f94aee3548296a5731fa43fa8ae914d61db435587b8a56f1a9c3dc52b5872a1cec197871725671d4c1a192b19142257a590c22b16421fc456c422b8fde1fd45724227844e0de411552af83263f12956c249255720fc954c96d11014a662279298a11342240cb90aca1bf0ecc86f52a78e621eea952c82f11a54a8e2f9861890cb258c43252a1887a0efa94cc0a1013e04c494c4931929e24c24a8c7430e560e7c3ad486390c6050a418c83112a21bba431c8a110c54a7e2f98634a53b2334450c973114124ae3bc87da915720c4455836490c325f4495428182860d941408860a5370adc3638636a10f068c8434867832e062484e482d905a219a94cc5b7045d481e19c9206a52f0ce43a287790e192cee1a88296966f2cdc59d87e715c1481e3bc9206a52b1fcc59b529388160a5a948c2eb0cf61a62947c97d11f90c5e3b687d8862b0c541bb8316a51b0734136528b81e24a2646e885b9292216a943c4ed0a291f062a6817c8f7b1f0437987bca50b0ce43b983c4a5071d2409484ed0a55487619c83be8bf31cbc3df44758e8648720b0c747056617e4319415982c20db40ac447188ea0da423852818e66186293fc3a705a549f602680e48393072493dc09d009602ba499c8df0ca220ae41589328163027417c804d016149e649c88db92b6236a93bc37708dd14863a08520a4eb012c0eb80aea4e70e943b044a988fa12a2938c74324db0ea43b0451996762c743f68ae08a23144437b8518a4931bcc381850ea4770ea43af5237824a048c2dd84d5006948b60848514a4570eac3b0521d87561d7a90ac09f01894826393875891c7029c446c325105320fc4b68896904b027c06180c5012a024c098844b074e4822411c4b32491039604e80b080ef01dc91591e9242a03948f5867710463e4c8ce8825238612e493891e511b620a449c926a904b0394015802504ea209491b488b92d62222412c26f245647a490a80e523d619dc44682d91116209442584dd10463e4c02c80ba911b039491691ea904748ac8f480e523d619dc90a8077095a12fc25d91e52386467430e847b09ba181493589351272208c41488e311b6125c000848881cb48ac8f4921500ee12b4137867b24760bfc16c8889111a208c4148833107a235c49a882724da3e4c93891c308f601648ce803d090e005427d8059245647a490a8077095a00bc00e807d014e04dc07290092192487413f8114a4e348ac8f48077095a12e48ce91e524df11e4302803d091149b691591e9242a01dc25f926d23c948ee36d922b23d219ec90a826f23ca48ec16c8889104624d4936d19d24d7181434b526982764322933c1ad0f2202a4932c56b24c7210c930c9491215497e0f6925d80be137c05c523b8056009491d525b8e5a1c32448c82b1121496634184d8a4af053c0875255891248fe91f88daa4a725b4445525180be493e18380baa49b02ec90bd2171115492e2a984d8a493016403f52478d020c0c16c52458e4a1d72921c3a308e549064b98952a47f20a442080a6a47b25ac471521f804a007404a521386ca227c140c97d115509f625891c280ef484c140921f00560074058807720110386422882b127a1a5a03bc01d04fa009404a8f9300720a042ff80a7176a2e5c42280771056038449e91e9246719ec34b5213806600bc0158025003a48ac8f49233233a48f480480b1050e1b6c04a91e51f26484c16084b519a948f68ce8041245647a433d921f04de00ac01280a7107a208c44482d905fe48ee062830120e548e6444896b107948ce8f58275005600949199237a0e60314061923588960c4a919c4e504de487c91591e90cf648b416c888b104a250c4258033004a1aec30d84a9238648c602f80baa45f0b3c04a522d80560094916522ba43e09bc0158025245620f441188890dae47ac34082d9245b0bfc18580c520e548ae90f919d245a0be4915522d80560074058922ba01248a602080a68fff113c3b687fea44f131416c521fa43e0b8c8045225907a488e4b5884881c300e4137802f003a17fc309828323ca467423c84b50912235c46c88db104620944148821106a210400a807d014a038409b8185021e4322910c14d0705487e16f921d80560074058521b92d621aa90cc86d242f25b4425521585be00ac00e82eb01624022909c6052339484649e89171089483e2af871b0f29247e490891ea41b13ac28f47ff8e8a16c43ff87daa41703ec0808034a4131d1c1578382a40f11241e3520588921de41e15203874609740ad46cf8e8a1b3c900c2b70c7147fe1578632a3fb04a429551fb8bd6187a143c279050e00d23a6c73b0e99) (ReplayFast.packedGroup 6 0x15aaa1cc05926b949061b286ef248222b2447c4c3111d0a6e166838285270a6c00e8292818b027c035830d018950de2778558a86b085c1c154338a921c32a18c399022950be0f18b6685a30b441c1542d85b650ae4488870a7cb248c45ac36511aa22d2436c96d10d9220e127808127ca220aa14c02f02294aa62b5824f120f4aa4483542785fa0a6a885c09f0aa608748855425a1b23f547e3818d1fd5436686c8189034643b286cd11f032e4362a11c2c10101508641a883f92da20faa0fc45d0f122ff2a0ec47f09b1506e01c93eea83311748c05171a2d21e248b8537181424dc2902c3392409505e56d8aeb0fd22b8a485c90b12922372a0ac5470b054fa61d0826ca2174fa40be4fd1a216402c0cc8fd0a21706540d6910aa8271ddc3ed54118f221a62a07c0390582029ca06c82906554d8601c9360a817115c01c80a7281320a41935407808e0242a02d3b50b09031e04f80c687870ce422383c2a74702749d14fc59f8a06840c581a51f9d3f16a0281ad03323f12a02cfdb032a4372a01c78d23a550063c88bfca7ff2ffc5fa87e917f54ede2e5856a818f030c0638027276d4ff619c83c2a63f16e4225931ea7f71c349e5848109b114b63a4847f0a594fe69c98246a7ef115419353f5803600bc14a492f92c624ba44ec8c911394fce1348267074611ba9f5c01727d54fc60b7800f05b94fbe160882292a7254c37753ed804a0a529f5c02505214fa601180c290f7248443d53e785fe07a49e4539b83164e6a49bc93712da4e429f2c94910714f8e020860524a94f86092934490af009c26c408392da215a040c083000202029efc13704d54f761bc846ca6fb1b748e147398e721c32981d21101551f469be87d10b721d2498153db8b724f663a481310a594f5e07b885992b621629eac0cf02dd24764b0891c90d721ac4b588d6a7a70aac189538d813e4d9c2dd80c309da4e321e0c33907814f4609d93a7279f091c9e6c86b12d621fa99dc54726754c063a49300a7971a2c344870ca793027c063538188aa092a447d3810766223c437816ca78f0aec14b53c5852e0d3c1c153c3827600ec06780eea78307342c153bf8bc613a29dec09d03a24e8a9ddc03109b14d5e2ef9356a7731f542de47018dea1c043df53b78d8613629dac77307814ece240870ca763011405753af86020c9a662cccb079633129d6c3a308d94eae2e2856aa70313149c053a9911624d29d3c4c326114e960a78092a747013405753a180c248529cfc2df24f94e7625684e8a7370ecc1f9539992760fcc461c9491185211e4648846a72f04dc03e5395832a02a29c9c94911054e4644b8326911322244b58894a71f25b4483538d80d214b29c5c92f12c626029c4c54f270f1d24296538587662faa9c1c93b24c215aa9c0c3b305b54dfe2a385bca6fb151c3e885d70b794dee39787b8a6e702749b95379834a15aa9bbc0a101aa1f029bac09f26e54da601c9368a6e70184061537181aa154c0be536f813e4db60e880aea6d700e40535369898a4d529b3c7490e8a17029b2c7490e8a16e29b1c3730e1218ca499c93309114d86052883d107e25ac4b6886b106a05ac004807ea6bf0cfc14b535d807201fa9adc189268e033c983486f929221ba9acc19505e602a441e896b10d60ecc0b653578fa216f23cdc79b0f4e1c329aad34b014d4d4e3c882f3035a1a649a8d21101514d3e49e890c88d711942358382a69b0cf419d8034a697484434c48e380720b0447153498d92207a44dc91711354bfe02092fea68f00fc0cd80a4a68b025404983a702b54d0e106821107054d0615191fa81c300fc07080aa927b245c49e533989a616ea94ac6c109b12cfe096852a92571d14224892a8fb71d143ed4b37880e1dcc3dc43bf86720ffc1ac83bf009e09fc06a803496430cdc081839d06b12ba619c933895cb2cdc5908ae50fc62ba2590c7eb0fe22cfa58ec07d109321244b5883295c32b84590929516394cfe050809f267b0db41b4822ea5a34b444e54a47946e291c3f88a42a67717642c248f791ee133299cc447077d1d763a1875ca66f299c0b28a2ca66b0ecc0ca8a06a6434c84517526d8e8649b2999c841266301fc41bc95b106d1d863a183a50cd61d82997c7430ec14cb600c802107460e840485321945a0b5451952d389aa16f499085b892f74b4c4bd532b90964ca64b68936a64f1f8497692458e86491297cc0a1013e4be2992d29d06894c8e1d59244a643028404f8441263f04c4112531d8cda4c4298dc443101211ca91bc02d005600640108129246d0ee6198816507714c6619883b8a62f0db41b48224a62b232c989c97d12f52b865908ae0a6231d0c1d4875aa61f15040fd816aa61b0de4239530b84c211c2984c0cf02d523664b688d8a60f05ac982d21b10794bfe97f80a4a4db19c4936530382624c06276852ca5ff121c97ec8471192238297dc019005209b4207810ea5f3112c188837d04494bde473895b10994b0e04f92c291a7234c46a89788473265c11c898c9147258c45152f581d60d1245bc97d116d4bae9758a84a5e7065c84552f18cba0aba977c0a108064a12976c9b113961fac4e952eb94d61fac53e42af855e18d2973c43f25cd4ba6958834490c7218c1a252e785560c42334c7430cd21d6a972c72d0d4e1eda971c44108e54ace39d838b2565)) (q (ReplayFast.packedGroup 6 0x624a92c0b9244a0292925c6830142492a46ac44711a9548e1ce815eaa43014c03e551f80821814a8ed4ff0149546e09d807caa3317142b35517808a02baa8ac3b5076e4902a89c2f90165544697e9466aa1f216c421550d8e560462a85c7c10302161410488d4aa13138c0fd80bcaa0f043c39b8110aa0b1dcc1e15503818a54069a19374a9ff4bf424454fd8d0e1a1438654fb841605f2a7cc0cf031e4c3a07ac02f01960a4419f80f4a9ef0b8c340936b108e23daa7ac2e326d553cea19870d0d0e1362a78c649189953be4768912a9db1c1c29554eb857601faa6dc4e329b504661cf875c8227046400d81128d471a8c26c54e98aaa1c32a73c92d124e182aa72c7af283b1e74a19941d0e19538e0278295005e0442a6fd4df28354c260c79308a9c3508405254dfa8424daaa6ec1a90a064bfaa6dc1fb0171536641e94d7a44652faa6ac50301e1534e0f49470a9a31aec4a1894524a6239c92394cf8016125a152c845107a224491182a4a99b48e492354cb8a06121aa64d4bf109620fc05454c7907a02aaa62c4490ef21f7aa61c5f30c655306305892911e152fe1809230915f24c445754bd818601a41c154bb89da14aaa3fc4e528fd52e643784cca96f0b0425a807f296b512424354b38a7605baa58c5350ad148860aa9220a95f2384a56c847014952ae91e88d68137026c47254a9a47a20caa4ad4952941529e00580b6a90b010ca4254a589e20372a51c06701255286067819302d5527e1c1812b825604bc01a549da44602e2a4dc86f109e02e2a4cc20903020f0446a87030de614542c354978f121a6aa4ac86b28cd524e46b853b116152460338034a91f1e2434c53df88a24f7aa46c3012916212c05d548ba4a619ec18088ed00260b62926c301249a4beaa44c4b1090d5206a4082d8a90f510c04854858d2e49e4a335483862a2da2a40c89311ed51fe029924e8c4b09dc312547d92a624b2a3dc1b528a951e622f88b9119951de41e80a8a8eb14d447b547380da51c617f80c8a8df09d401a546d8a7605b2a35c7890ad951a60d4803f01554c1e0da9306a6af154c9ab54678a06122aa25c04f289551964a586baa8c714d44585461a43614ec0b780111161517e29d93d4a8bb187424b545b892e516635d9457929623a2a2ac0d502f9501e01c80a4a80b053ca0353e38a82258a9e8c05301714ed6178936aa6ff05240a883828c4b183c31285fca6d3014c05d48d391a61e529a0c06d01914c1e06a8110a5f719ec18082daa5671de422483c0a4ab0c1c918522d83f64c3c906c009017147ee33b83070d79262e2ec937e8c5318a4254498980da030a4bec053107a488c05d42a58176002c16c429f854a0a7c192497386725012499c47912652096030882492e3061c9e8496d83964bea115c7e1045525ae020925492c700fc983495b88f24f8a4acc2f126d1255e38b92b292ab1cfc9a04867831e219a4a7c7372459248639f91fa8c431cfc31046238e7e188a30fc73f0c3d121e23c8486891711e4245448588f21212244c4790911147e3a0851e91e71d0490647518e761d423aac73b0ea91d3e39d874e8ea71cec3a947cb8e7a1f2a3e3c73d0f8d1f3639e87cc8f931cf43e4449b88f6126a24cc47b0931125e23d849686830cbc1a04343865e0d0a1a3c32f068d125623d849491ab0ce49da48bf91aa22fa443c8d5110d21f646a887c90d3235443448c992c623ca456c9631159231e46488c6912723244494873919221ca42fc8c910bd214e464885291db25b447649019242240247dc92111f521d649088749253253c494495392e6254a4a4c97312e1249e4b98926917325cc45c487792fa21da48bc9171315231648b88c4928325244c4401592b60052473c95b11cd22c64b588b0904325ac410491192d6250247ac96b12211bbe4ac86ee91e7255437748f192ae1bba266c8f3099923be47884cc91db23bc26648b391ea1332458c8ed09990d964598364915f22c41b248ad915e0d92413c8ad06c9005641380149043208400a54538142027c113545188f212d4302803d287d513e0db80aea463137c91853238e864c8a3b0c8190ec10abe3a382aea5e31d1c9784b3f89ea2cfa18bc745062d19a61d48668a5371d1c94d529f8e8e4a7a96dc80925b51f0605087c0a4571d0c91552098e864822939c74324e548ee3a1923a82ff02840bf417b814205ea0c0c0a10301060e0508182a4df12d493744ab88fa12aa252c47d0949032604f80c88faf1d143eb43c786720f1a1e2c33907891f7e3a287de8fb31d143ec417d814205f227cc47f09f102ce04e80b2815b0274056475f8e861d7a3adc7430eb51d663a187588fbb1d143ee40dd867a03721acc33706b118d63a38634a4031d1c90046398e8e18e2318c7470c6147fe3a391fe8c671d1c31946378e8e18da253c47d094d17f624085fc8187027c06140af813a02ba8fec74923f914a63a485288a631d24298452b8e9214aa297c7490a5d4d8e37f9362a5c3202c9705275813a49d2a26c4fb0b0524564a48914a60f063c06793070155512e1c18151069e043aa24c8d9106950ce2a594329297245c4a554478cf60bac07054458f8a1af2a21c06300ca0e0a9b6c09d26d9510633b86bca87f1224a1ed2790d2d4ec604e81d1276120ee464883a813720fc05240998132005c04d543b8f22) (q (ReplayFast.packedGroup 6 0x74405956ad8f6a1ecc30c56ab83b2044ab54c7150ea15a962bc872f0f6d353e2d8844f0fb90fa639d8397023a22b21f2c3e507d20f646a74c57ad4a33c462983cb18ad33c6b5283cf07aa33c2b53c053106601fa8c3c2eb05ce461ab48c0cf007e5a440b756a598aa33bc1f08cf6ad330ce419b969899eb5a946808cf5079633eab52d6a519ee0f5c67856a587a20f8c67756a38b2e147ab50c127024600d258ec053163a02eab4fc6c709515a760e9969b8f5a1622b4cc1d308d21eb4211522da436488c271922c9e57014c02f8f2aad2f5124411551d80825472b4ac12d00695a4e31684aaad2321bc42180aaad1f014c05b568d8eca58443ca894912fd5a2e2ca88f2ad13017c26f80bead0f0bb4b40558f8e2e563ab42c82f12f15a0e45b896ead03010491f8486acff014c03f567d809e043ab3dc0d3021d52de01e94b692d711e44b55679819e0644b3b5231864e573c9185677aa1259d690c930eace737dc9188ec2ace3014ca4ed49d107959be10e9374acdb0bc434c566b83d216ea906d20d02d559a60d4963724c7498c2b4566791b2532ab32c05f092d598e33b83070d75529e1728301064e225c44a92532446529cacf5661864e225c44a883f2446029c00080b6aadb061cab65573860e55cab2fc18905e202a2b2ec12f024a024ab2dc0412bd15966930856eacaf1f142d25655803602ba9a5d34b0155594e0dd87c0892b017c24a56518aa6082c2dd545fa8be03dc1eb856cac9f1e442b654a18a765282b26c90b0ad9592e25d84e8ac9321cc4875647876623dc44982daac8b121cb21c90b0ad1590610380c2ac7f081c9ba5499a93205f2b1ec1530696043ab1dc2e305ad58e633d82dcac6f00fc0d480a4ac6b016424a5633832e58c602080a4aadf04ec0c380cf01e22154911921b2add48ee14882950cc22542338c671247558be389874cac5b1b1c15b8632ac57051c2e88869124558a62a9817eac4f00d49a682b107051dbe3b7877109b1589621c87c8ac47005c0128298ac430c3c10893c8ac3f0c0c16d561d897a019c314561b83a2160ab0cc7170ea5585e3b59318a7fb10f49fe56158e3615943ca561380da4852b08c7650f91583e8948789225d58363fe844d0d920c5ab05c7e72c1310c422f56078de61bdc2d6852b06f21f6ab02c6c50fb935d6217845e9ae74a543ec4d718de21bf428a4b2188362c8266cc7311641335e075814299ab35c466c8cd70c7a33526b8cd730c9619146b84d739aea19046b952c78fe20e443a892c708bd580e3b687daa75714d49d555bd83f61504ade80b8ac03151c26c48e980020292328c61d0ca220ac47455ff889e1f7aafec5830b1214cc3c095fb916224d434c5339a67216e422787d8abf32214452557baaf65152afbc1bb2beb15342c155f389a6160aaf8c04b03ae02b2a8dc03b2a3557be2a995ed837a5152af5c0392bd3068c05255e78a9a0602419d49d1065059e929883f0cf60bac47680a9014e059c00282dcabcb13349308566abc706d41059454a9f7154ca7d55e1802a2102aefc21301855776383868cabb707b405c55d980b250d601c9434abaf1ea42c055d5a422029aae9c53b11d9574601f80a6ab9f488c44a55cd8bae1612ae5c4e303ea02f2ae4c3012446222c927800b2b3d571e1ce815aa87f11e4302943eab8b154c116535f8bfe4d7aae1c2e500a64bec18095c19122214405b55bf85ca137c92655bd90a623da9b8c21d26e156eea5c816eab730f043bd84d8ab2f0c0cacb55b78ee64ff2adac1370229565e33d88f710e6224cacb55b3806a03fc14c556385ca558aad8c83b00fd088611080c2ab5f002403d55ad90da494cacbd59702d556ae49e88b2ab5319ec45848ef91ce23baad3d329110156961119372ab47168c28d84a698cf0c5463355a1860e02f2acfc67b05ca0b62acec3012b3719ec16c5599830223540be482580ce12a441284a6ab2f003c16c524f89ca493aacac1c5015d564e28194cb121652c2ac8c7890b9615baac7c38b0e9d56361be8312aa9355243e0558b91ba238442d883b2b0f561c078557d80860164258957cab1316142c1872f0ede1c32ac3c00900f956162c184fb090d560e067945cab031de422487d8aaff014c021957daa365124a65557b888e0602a65c043299555e693084ccaaef212cabad3292acd55ce0f684e5017a1aecab8c94b10a155be029952caadb00ec029951b106a20cc43692232a594f869f08092aad719dc29988b0aad304c429755678cee1a5a168c2c905a1559641f9346aac719ec93555618a82557e27088b0aabb0e741ac555ba9fe02aa42fc85f121d55661719246aaaf00bc0658297067e03ba186c30d061e0e0aaaac50b29f9554e11082230705554627a9386a963171ca58554f85fe4852aa6c1c12a9703540c055498436551e26c81810ef60f02aa2c5470b01550e41a883f280d55061418034aa7f227c1a1553d83e254ee2a0935aa9c30da4114545d83e215040b5543583365384a8d48ff80d201ac1c148fb89ba5172377c21b286914262a185450a1223ec377451f89d6147c28488f911fd54e629d81ed293605aaa9bc153288554d60128296aa6719ec17582dd247202a2a98d393109d54be0388382aa53138ca94552d83da4e9e9d380b8aa57033c078552983ea02e2a8fc4af2a3d549e02f84df03da) (ReplayFast.packedGroup 6 0x436c2008103264243ac0d08990aef343fc0d18990a6430d442004a438802040c08480a1013a48dc5218fcd21fe26440d68a4b86a243aa521c4010212040c91b809d2ef23ffcbbd81991fd2290c4cb826902ca0fe44d64a4388020274bbc8109020648dc7ff977b03323fa41aa809f1f5e0e742f385dd04c640243ae900103f628dc5238a4325de10643f593212c1a292abbdc40102062642bbcc4010212040c91b8401020626440ca81972ee30d448bb523789aa33662f1858288035dc40509237211e5dec66c84012f0243fc0d48990aee3028491b908f2ef63364200839d0032049412c815d09d2264425f808f03525dc487f523799b2100404f92372efe408a91bd77b19b210041ce923706f20574bbc85e32f095de666c840100325de291bd77b19b210041ce8019246e0574bc382592ef3264427497792f055e1ebbd8cd908025e04bc2c9912f07063c0cb90beaf0313542f1858525aa09a291bc401013e0df41889781024a063c0cb90bf060248dc51781fb21815e0666c8990aeff063c4c8577b867e04dc2008cd9073a056c1bc837d024a5dec04f8311013e5dfc811803f019e063c17180ef2a1e02aabbfd77d2136063cbbb577d831207b44fd577b8142423c86d819b13215dde1808a0299b35ddc050809d19b15dde20b84012eeb0b8c4cf52378baa48dabb9d773208207c4835577383f607b48a14401873a028404e809f1f7a3ebc7e697752ee6056c7ec837906fa04940c381ed13f6100420b831126415dcebba809d01423f347de839d09aa0064bb9818503263ffc2f1858525de4b5420c87ad248a402428c960d2eee48dc0ae84e92ef312fc0479770aeef02740508fcd013e3ebc800960303f6113c990577393225dd404e80a11f9a027c7d78401082e09444d6899f132e0b540fd977320015dd604e80a11f9a3ef41ce83591fd21bcc1d98191078a281c66cc1dd04be33640f2577389aa094412f89a3258616f2a64c2e32991336608184d5073a074c1ac8cd90e6e1602583c1931f99284e50985610ac62c1a509ca130abe2892bb8c4d500560e742c185850e6e14541ac870708325ab414a576f8cf64d2abb6c47d08fe5b0abb5c9c3137e00d256cc3a5100a2b62b2ec02301854f862258093012a59749f0815305560e0abb4c72908e95d9e3e982150b794bde97b88fa923348ac93880988b4724642d1530f83f64c3c90c9688aecb49b49158090aec710442385761817a573c193575f86a259f23fbc4570f1a1fdabaec1a301515d6e022971caeb30c941c68326aeaf076c9e85755838a02b2ba9c7b30e195d362a3974c81a3034408e816a80af015402b56ddadba05baba8c06d00695d3e2c2858309b21ecc3d0850b27655d362ea85bcae9706f493d573da8fe0c1cb9e4971832207b422a813b12e15ad627196b4ae930c04ba3d7112e7b573c19253d1809a5cf24b8c971048e54c49e8574586020c92ba1c04d2e3f0bd407253e78a760eccb8f800f27cd5d0626886d0ae7f086c06a9546ae7b0bd4056497392e60602b9dc13b08aa093ab9cc06b06255c8622b9720ac3f1a04b0f573780da262425381e90a36168ab9ac5dd09d15cce409826ca1f3468c85a94a121f15cb6b9680baae63019c04a546180be23ea8b6c3b30d025182419c83300f93fd67fa82e722d951ee06a947b0aaa1f04b97d5070a1e04429f6c01727d95cb6428894b0d79058601281610951516626e9459092d5cae449894cae5312ecb93c0670951246648c885301715c9609b85c304d552a602280e4904701642598823295223eab91c88d01515c863c683f28993131c00884c92e3e0ecc438889105b95c7e1d9819902dd08160e2951681b30364102817cae3b073c056571b86a20a42b8cc06d0c515c5e0df9370ae2b0b1413a8290ae27065c0b55711860202eab87c6170c221c321a3c38b068d5c363c8970b8cee4d2ab84c331086622d2b83c39d02120572b81c2a32e055c160278351052e512e017833b04ea512ab81c5eb0c415c0620987bcadff07d4b5353bb8142155c1de93ba892b137c24a56fd8f6a178c0e986ad0b0a185c3089432adf719eca2856f985c6029ab7bc6770cfe5302b7ac67b05d20ecc26688b310de22440b7800f2c715bce03093e126e959ae29d818d02d550ee0d285c70a6a50ea9f3d21b111605b49f382d6a8fb010424346798bd6181433c947d1241568e29a88f52446171ca9481f500a2568a24ad23d2446017c24a80b90a3659aab78c4d30d3e161a24bc059092d5bbe18088e2addb175427456eb85e2029aa26c18528995ba6243890b0acd5b9e46f893d0d295b96098852aa68b024c253812926895b8e0d194ad8ad652b448756e1826e09b2b6fc21313115b7698280a4adb70b7c07255d78a8e175caeb56d9a4c602a266bc38919ad5b5e09088f2aa5f0e2c3a8406f80de54baafac1c52be95b5610e8182ada7151c2dc56d1832a48b2b67c059096201f202bc057115550a602794290531147e2cf851ead9b0f040c056cb88fa1362920c5eb24815b260c49630ad8f01b425356c5868e22844af9618ad8704a49c356c186f20da40af53bba7760602a9ac0172a695afe9588346ad7b013c08a96bb805e0a5ab5cc4df0929540637c86f12a012dae5a18b6b01d62dcab5bc30706495ad60fd93d0ad67069c05256b196e22dcc2418b78ad5f)))) (q (q (ReplayFast.packedGroup 6 0x2766205899e93a702740108fe914160d4c0508fcd13a62894205825b266d274e40d87e12a1a4b4240dca0b06a6027405080211f9a402440d881714263fa44e982311495274e04e80a100423f3404f8faf08023f640c681ed1ffe274ca298a37047e276240dc09d004202847e6900914263fa41a98401144a206c20584691502277453e8a671fb20e5c3888769031a3a363a88795145325244af4a13831606647ec85e51ffd282e04e80a100423f3426a85851ffe064c0cc8a131f790d4e04e802106a60b9480244d789ca5cb21a9d2c706920d4c26b875f0dbe1d7226bc09d0042027c7d78301258e4b5c7de80a11f9a135c96a841b0f561ed48048fff0326282c5108a030fd64b0c51444d78042027404f8faf06024b1c16f84d70d5a0a2c309861120064bb497c840d1d1a4c863719008a5f3288450189ff2c5a287e3228a1ea5db027401082df09ae4b1c96b8fbd01423f346e68337030e064c7ec96fd1ffd4b1e04e809f00423ebc05092c71f994b5e04e802101423f3404f8faf06a24b1e1158fe8a5731c449634e8d95ca4b0c54792d7154527ee29d9713260a02a24e9c4d50f5a57324e7c7ad0b0926ee3b587ca933707d488049978072014caa1807e931b1cdc94349838ed616643e54629897218a21dac72b076904663f087f30fea2a0453e8731023108e611c816a9153033c07b47cd873e0d621dac39f0ebd0c262bc811083cb230c421402183ca027c0108309209a0b9c1d9899f135a0a144dd899a861327ec4c884172ee908e626180b8804327ec4c881e50802006401082e3133e105c142809104563dcc01c80ab107a488c916917904720c04b4781e903da44742ee826a847310044fd899105c6267c20b828d138a2634142899b072607941158e8d003200840488f73007202ac41e922d244651fc8bc917f137626b41da83b704720e6436e846e847326341b487d513a61f344bf898312924a9411c8441087e265c4d1811d06125c2211cc9d3136222a44e7932708be0c04118823925f2268a454c0a1013a1f9c38c960b0f2a08c445449bb81424a8490e844513620c7c4d1422b876626b495092ef13624ae44e741e585c6028404f903513f610040158019004200a44c68991133e105c87581e50ab626ec4d892b9139e1cc42be976b048a436c0e6826b06b24cfc1cd839f051a162c4cd89cb138a192c11585cf123a58ba95cc0a107a226b490e844514870c044d149bb83ca02844fd8991133e105c875833f08a2281c4db80a9108a210c462939313760fda503c737021a4ae24ddc78108a2264420b809f014240d426a84fb0b02170c13090db049607d488085d72615079605089fb1322267c20b90eb067e02740158019004200a40f290ff03c604344db80a9108a23144dd845104c20fdc2af976a937727ec4c880a1013a105c0f2810d136e078c87f90eb1362281c4e7855f0f1a0f444df9109135a09542ef92cd243a0f144cb910113a60de4381859f0a5626ea503c9fb1322028404e841703ca0d3c398883d244602844fd8991082e100404f90350032008414280911eba51fc88386dd0eba44243dd876d25d927ee20080a1003200a40c28a0714864c8487f81a9035a423c875950713f60d2c4c6899f0832102c1ff89cf149626c44d6875d071e10ac3b487e128f24c62990ca07032e5e0c0ca9770a46f290c86d81972281290e0c481a321fd281e0508a0714864c84bbb840b246e06244fd899ea46f028452192372f02281abbbc0a1148648dc5038401131a26c411f9780a64348dc8758189223948de0ca81a121b5290e0c284011486178c1364a4b9362273c4cf89cb0e220ffc963842b1359290e50381850bc60b8c4b6c401073213542c2896d04ce110404e899f08de1ea417e4a2587f24a82503ca070e6e100451292b908165dd2512c0a11432061404f826d04ca15e42ec85e5267a1d74512818f25a24422512d2d12191281e0c2840109aa028400c80290222161c39892d5140e286650c8189031e426a50cd08f0336436a503c18509aa161c2c1802900320444050809f04ca17642f287ff267a1d74503818f25da4422503d2ed219127ee1738a4a8803100408181090142027404f89fb14323f34512822721b6281cbbc4a25814228644fd8401020604240158019004200a491b82592ef6290c87f4a1993f610040818109013a00ac00c802100522864bbd8a251fb248dc12c8fff148726dc2b0976a944b5dec50c89fb0802040c0848195032e289491b9770944b028404f8227140e450250cc9fb0142027c0928231044a1004081844b0212089c5038a190312264250cc09d013e3ebc7ff818d2eed281e26a85d50b0527ee2008103013a027c9908a19140e3ebc0f689fb0316284e1a88fe8940f2864521932114261004081809f03125df44fd97730baa176c8349073140e28943c6977e940f1004081809f25de281c1d9977f86a2413250cca432642100404e8fd914320654bc04a1994864c8450984010206027c4fd97730baa176c8a0914b143228943c6978094331004081978494271004081810909aa02742c1977f1fb245040cb8a1914265e169778a0707665e061a8911caeff13542c1809d013e5dfc7d78fff03da06344fd577f89aa160c04f81892efa28644fd9069047a172c5099773141641cc40085bca643028404e8fcd1486) (q (ReplayFast.packedGroup 6 0xccc77786d32ab23be2bf6c4fb07920614be7979101aa58ce0279632af9f0614be780d52fd7013c1a88116af7b0cc41978c5308063152a74c55729d1390e72194b32f793a5e3098e96afcb5f9424457e982de132c91c4e438c26390abf3c0412f1213ec24597e591c2211cb7c57e38f6a5f8635697df8cea48e2beed4b327ae37f2bedc20728e30cd41988333008211e417196f9108a20f4448882105ae0144a3857d980825be291cc3310666010417192392df15f5e26986acafab0b8c5b3573f813e4ddc0e0973e9d2301047488e6905da5e2c0f280a6afa7084c9e457d1803e00cc14854bd81aa060a9a1d34329795f3e0d1819b1c255f363a4813107055f2e0d081a31d215f2671094b31cd15f1e0d181891c6d5f163da81d326755f0e0c78168a88b1384a2257c1895e1222bc8ce692f2237fabdfc7c517895ef63098eeeaf7704940ad570d86a20a4a292c12d0a4951ee0da947a86131f94184516d833245b2b7fc2f32e1956f627195bcaa5b061ca965539831a54e2a4ac04329294936172924ca9170b94a45538d93124e324fdc19713f533c627196fe87cb0f946785691831e5a42adfc05f2b7d5e3e01d978ea5f30e2c97c402ba41200aabb3c5df2ecd132600984c8ad67010cb5956fb85ca5beaab7c03b2add4e561799394ac7b011cb1e54dd88f2537297dc2e525f5519e021946692af0cbc4ab579f8bf65e7a525c38b14955c56024971493a710c44e9566589be59924ddc43513755c0e3209702868f1c5c1a3569d8bca5a72b0cc38b2c31585e21a9616a6af082c9ab49558c822552a1ed43d0911281e2068a06901b20349914b218e622c82bdcc129260118963448624967f1d2459f46698e4e19a2bdbc86b09115ed619883330d020b726bec32d1afa5c3abd9cc2517fe1fc4613522f809248ba4bbc88512ed5ec625788faa47348e416e57af824a08b2982d30502d15eb60c481951cad5eae2a681bb0b095ea6bc48e30ac770104b1d92392df15e9e22e8326af4b1ed4bc457a3859e0262bd0c1e903055e7e3bd868caf3b1714b2b5791808206a4a6592892f215e6e27d93068a4b04a4292972eaf170bb4bc55799808e024ab19c4fb022e0d4474554b3832e58cc98294b2a60f011c0a79306a9670cd419894b2abc30cd419980412bc258c2bcbc4bb277d195e2f9865723fd5e562a397938bb2160a9ebc041066a0cbcb1b850327ad5c6e027971aaa230104a889636ac770cc419983012c754f5e0d493d710815136a3e944d2c614bfe23c92feaf230cd4197850301ed5e3e19a832f01df04ec077537783824ddabc6d50f01dd5e2e198832f034211541f857898a9a071c2c35593833e564abc3c20b0aa606e40be578585f603929d2c5c70a6a59a297bc0472749494602f84df25ee4942bc1d375246a4e82bc0c1e716cd5dfe97e9468aefb0eac3ae577b8c3a24ca9a2c04500ce12ec9a2577981fa00d2bbbc4fb2d015dd60299528aee314d42b5572d906225bc3ca571385e2256ab84c4d9276711fc9d95453896a0b04a29926eace307a406155e38cea0c1c27287c32e5955260e2854d013a02bc00d801f2a91560e0c39582aa5704ec0c3952aab771ca43ac55b18072506ca1096eaaa8711ec29a84db116154be2d887daa8f3154caf145a383ea138c2e385350b4551be02580aca44f0c049139710a8a756c4470542589da14a299fc25901254cde29a955ea64f12cc47d530f860e4c3a5e5c31517954be652592b12b1d4bbe1d986812b754bb606a817aa5d711f4038946ea5af1b3426c52d18ed21e52967c72106893f167e29424a58f165cb6b52c38e6e0424aae529d89aa4b4c12b85bca5331c4c3258ae5872a1d3a542c3972d51260e21a89829503047c0a14a7d916e227a53bc97512c21d42338c7290ce129ce38e834494e31bcc3af4a6b8cda49c2525c7170685291e40783a52489290e081815a946f040c0ee4a3383a6273a516c7f5144b1c5ca974a138e4a1d62505c09d05f927763b4931893b311343ee49d38fce25b63b287ca919b108c22283c690cb4a7422f402b80560064a869271052d20be25693be9037027c8388315148510062e1939c86a759c4a0343098eca10c444f88a1105e4c4c46689790f96117c2e38794845722841a141199116486c16d82d70996003c0b7402182320f2404e80a100423f3404f822b1f5d04661a98119013a00847f48417133d04664c88353013a02840108fcd10360c2408c840f25aa3fa40c581991fb225b47ff41198612206c04e80a100423f342008119031609b47ec4119a5de0d4c04e80a100423f342008fe90832277453b8a6b14ce0e3c121811902ca10ac804845f145a1eb446788cb1ffe219498981930ac2050c538811b023e29cc94c84ed150a14ac2c589ba8613206c1a98021080202744e983091fd2276420c8fd913ba08fc53543099036027405080211f9a100400c8029032206647de83091ffd27669778353013a02840108fcd1fd210645338165145a1ffc4ec85e7201127663f0950d25d5274e40d809d014200847e68401003200a420792d51fd204440cc85791ffd206e04e80a100423f3404f8faf1416206c3f0950d13a6062c0cc83b31fb23ffc99d900103f64b44512825b1465274e40d87e12a1a282c1a9809d014200847e6809f1f5e3fa44e98fd903da276457292cf148d) (ReplayFast.packedGroup 6 0x1374a3254b182a652c2a32c61d28c95aae20b8296a8cb181433b8489287a24cc46f831b28c9597619e83370e161be42878114ab1b0de4ac656439116567ab1dc441082211b2b19c3e325f150b6a168168a57f4afc161555f866e0cec14b554f85ea553aaacc9650c1724a43054e4b8c3a392aaa7c1d50159553619b833b0df21c2430c8296aa83011c0a580d3022153ae16582c5070552f6286870ca97306fc0c054b3824a0e0aa58c34f2cf94fde17793f6a8e748f447d523583e248d2a38c1d90b054e66302867b05ca4e64002943ca823252c72552b1a56228929ebc53b03325bd29d4c93d210d4e66ab193a92b3d4e0622283129d030b847404e4b8d02392a748c04905963a42982c32703d251ca941c02f052148e61a896aaa46b062c9c05233831a00f409d80cf29a9460e1779410a1bb0874b2e8182a1b3120c2b65097967e00d2843c2e524653be617f96128adf093c483856e9d9b0c0c35e4ebf8cee57ea74dc2ef0f164e6434c48c7918e24fa74bc45d0b92092a14dc2c705353a562a685869d230d3c1484e8b8a8252e4ac14e87a652225a740c45503160ecc1938119112939be0cf8e6e9cf703540df967c9cdf140ca584e6d8a9a05fa734c553297939761a8815a9caf562426c4e51931248d4b094e4b86061aea721c44108d938f60de92ec9c6f11741954e31922224d2716c54d2a9938962e584590495388604f806100924d3270dc06100da1302433c8671c36066c0d490dc9c37219c84390909c270a3caa04e01866e0cec14c4dff80a253ac9f64dfd8b6612aa110c0690441366e10e80c90046060a6c7c7470e9201b42554d8bade21ab26c3c1850342066c86c918326e242b26c0cd81035a06a484b4d81a23e069c84e4d7f8a06590ca654d7d89da143a679c0ab25fa121a677c53b0a6a3d7a435d4cb10d65282629d77f299524960d194b0904b1374b1a47c18d025582376c54111611ba629a86812abd1b4e4208837107a48f426d94390c82125a248c54103e205b21fac33d0672060200ad63b1bd6010423c8333066a005416f80a7107a2084028884511220cc4aa782d6865b08740614015ac7600546f541e5815607941f842038376081cb2e87c082df0b2c048401582de1b5c3718203066a0cc402080152bbe030c0f4820704221f7419683f505da065498280a687eb3a541718e9b2f7e4602196ce251ca2392c71e82ed2f7d005619a8333008211e4028801510825f62101c16f066a0cc4199804108f2080c2f187b503a64efc2c48585095a13ec27784d30a6615342a584870d5a235c90d882100a2030c0f481711af9080e19685ff0406390c1fa951d095a12d425786d309210fd6101832f07ea0d441718bae87eb5f74374432d813e0cd4198804104065f7c356879f065a136429983f52fba38dcb6e86e99c6e063c70943f586620cbc1a8962317b60d761e3844524290cb6198832f1356100c4d74203afb605be04f832d06620cbc020820306ba05bc2ff86e9014a54744228841118a236c24586170c2213ec37682ed2f160fc41fa8d7f08ae1e04a198e810bc21602376c32d1b023a5cbef9433095e136423e8e868dd3398c2ff80410342066c37697e482df0d74101809f06620cbc02086e30dd2029442288c502de0bb4bc583f108ae3a020b7c041014a20f490d8335065a0cc46c097df0d5a1e743d793b309b214cc2a6816f1c491ba6101835d0dc611c4bd686e91c42395c740854d05da069c22b8a6d2e7e37fa374c2032f5a06141ae86e308e21b5c04f81a10336389470097df23023a6c2a693710d5a117426c8e95258a1f14575435d84063a441ae86e88ddb12b41968e011d2e013c25a84af1b1e209474346e98082029442288c506621ba472b82ed2e421b8c74046e98082029442288c52f163a2a1aec1ad2f96395a101c3350662010410185ff06ba1ed430986e9014a547441e88412436236c24584fb124a05a437681e91cde4dd425a8d8a924b1ed4bd446ed89f60cd4198945d02de14cc2c085d51d991ba637492390d021b5c72581891cf51ba62ff87b52fcd0d7610185ff065a0d74be497c71c86547425a84af095a1244a598d870dda38b2248c32d1b361bb475f435d813e0cc41ae97d528e20b8c91c817702ea19d453484d886bf0bfc9d0435d840617fc02097d91082236c24584fb091211e41998335107a2084be78e6927ae1242101d7e306620cbc10197c92f8e0d7ca5993d71bfa0d44171923918a633bc33a84090d59080e10183350666010423c97d9108a20f4448882106ba4f5c24886e92fc11bb602488248dd30cc419786e90812106c1718cee8dd30b8cbde449180a212b41978185034637fc06a804f06a24dc4b3e811725060b8c2538cf309223972101c2032f920d7c369d4b31c610d7e02097c7014a20f490d833506625fa471b420387920cd4199804108f25f64422883d1082210c44d8891122e208446d939300a2121c24484fb2fda080c1ae835f2f2203540df963286bf4f5cbf087810f56386c2e5845d04961fec0f4864b01920bfc194435d86660b8c92386d71df1080e02097d91082236c24397ed09f6122442192612726211444881632c760d7c1ae86e90dda1a3c305892510ee5f843c087ab0da64f5c70d93ab040639b4b8b97909c37386c777c0d5037e5faa101c5cb08ba4eac101824a8da7))) (q (ReplayFast.packedGroup 6 0x244ac7dc7812f1163e61d78182b1ef07c49f155d989625762c7ac0d5297163ce29d818d276d63c63c89180b1df1e24c3554cf8cee137435d8943128a494c47394cf2b3553f6a7e98b2b15700fcc5546b78b2a1adac76c9350d2d23ee3408845107a224491e88fab1d702441b597ba91f70b6400588fab13f1c0c3dc4129825214ba2aec55d090950ae174989e82d350ac0b458e99ff612bc8014db59b6a36cc1c1491390da244c2d258e791b6122ac72cfed03163f7ac71c18f21d93c6e78c8f1b0705625e1039896a11342240ca81ad2121638673b8e7907055f3ebe7909a9b0f068c6c358df824a08a2be1c0cf2f8563760c1817d03720f02c6dc7b530895d4e3d698448f431e84ba958d98dea1a32c6bc3a302b563568dc85032171634e28580d7022163460b4816d001e633e26582dcaa37014ca8d58cd81d25a02643c4170229311e6238c870c8a3222a26c50323a5125624a85d5107a235ca2658cbb132135ab92d4cb11ba498442d850310d6033cc0581e92e4a03c2c64c0670976129ac63c37d06d6056a06dc0db0a296316b1382b50705630e46c98c181d2121ac5fc06709764bdac5ec3b3098512562ea8494b17706547ae4437a8fe47721c9c39300a64da405c82a1086d130e26184c527e15e4e2a381cd2f2562e63c693aab0ab1a04c2a4437823a10dc14058b789c620caa0ac5d5282959ae0f6966ab16b100c08b58b38f6a1ab2c58c6fd0a1d595e272854103f6595a2d0c7c50b41362e3da8d8aaa6f011c04a953701315e86bd08246b15f54343ae8727052d0b6e90b82da8cff0cf433f58ad838e06042039788b157066c05558a9837e5152c2ac04130a9629e19b833b05215cc625d9730b14b13ecaa258a3888e5d32c50d2450eba1ca42c353c5809e557c0128069278923569bb8e2d11aa3a52c11c3373045627e1d99639001e05a2c4ec5ff27d9626e3f192f8b1331f0c9ff87eb0fda305ac4bc1b904c9625633b943eb1271ba40d694c6b1231e04c23588f8f165e2ac46d37f2471622e13e8f92a5fb51a497e9466b1131ba449a5887a3a212bc8dc5885b10a621c2578f7ab10f3e34c42c4b5096246f2c41d5d50d35620633b987fabaa1a5a727ce4d1c9e0e0ac3ac4e130e961f63c4978ab0f747947c9961d238561e639a955c899b1334c3bd2610ad961d63c4867708f2171429a93372bca24d4241986ab0e71c0c3db58718f8a135aa49d493299561be6d28da3070561b62f18584b0d719dc34a483380a620cac34c5e3039a1612c33c34b07050076017801d022d6196ab89444892b151c24a58638cee617ac30d50d052d617e3c581a72695358e3f387e31ac561760d380aab0b7238442393b4abab0104aea58598cee5142c2bc2eb24516156272985386160a9615280a6a8c7138ca31581b814e211441e88912446606c05d528d829e4a32b7fc1ad2dfd61462ae88b0b09f0ecc0ca8119298d613641f88d92899185630a860f0e19612e0d193b6b09306240f88e96a76f1e249db55b5a8ba07c4ada5847808216042c284fb030a33cac22c54d038e161273dc3511cf54f8603093a127c24dd274ac1c11d2955162ea954481eb006c07a57a98bfe5ea2b82c1cb2e09610e0c79561298d6106b8189d30d715dc62e39770b07f01849175503876604620b7c06102de540a6cdc5531b354dc60e09370ad370764b4d583d8cee49aa284c53b0a115dee302977aaf83010430297c0aef70104257977a9cdb06ec736564f8a0614d4b2757c981a65f22c1dc1cd0b1160e60d48789269560de2589438b06b136c37658338582208ac18d2112ac55046a088844849f1174127582f890209dc01a424d8b921174126582d872e1d4a33fc337022914fe33f853f116160ae15b8636b05315340c1545d83125172446c88d2dd5609e30d86bab04b074c2c456f78cfa5bdac11c3990705525629d9494b0430134b8e581f80da12a4c0ed613056e3942c07d80f289d606e005959ab03319dcab0581781ae143ac0ac4e11d7d604e1d9961eb02319dca65927923055a5e01e926f05825a5ab24d80b2c925282c07c0172c8160360618023021e0e64132580b8a76140c0c985688b834e1c2e0571d85ea5c72bf1c2ef2fc5602629d8ebeafc714ecbf158078e921d142df580585de1e4434d42d185a2488404c580391da250ac00c791033215aabffc3fb080a09b2bfec801062d5fee1039652aff34b0c1ac87310b115fde2788514afeb2cfc255416f809205540b757f3887e11babf8c43f06255fbe33b9336a79b13b48fe810e8923062c24893cd2469220e09b8882a79f07c49e7958290fb21f449157ed843a16eabf5c67709ba22c2bf4c67709ba23b2ac5c03d0276532c281819f2b154a26a65928924655f9e40e8470afcb0bbcbf1c7911d7d5f8622187dcafbf04dc15d96bc918f231c1fb47fb8b961fea9f3c19927cd5f7633d9542acb3596446e57db8ef60f12beac18b09230ecc24857cf8a064502be5d1410f224472be4c0d50451194e54286528ff711743c487faaf8f09dc2fe57bf8cf60b9434c57bd88aa5cfabd6c3031d015ea627d96bcaa9f0134aa74e9b88ae3a6aae6c5472b995e46021943eaf1719dc34c577f852e00bc08b573f86060b84193554b837a552aa73c5eb29ce187a498c93112c95bc61a796bcadbb254c4968954ab6b092406595b4a8cb) (q (ReplayFast.packedGroup 6 0x1302ce6c3b321ed672e2d79568b393172c2e491ceb38f1c1c37a850eb38b04942d8822890af215c90a598bb10a465a251cb3f006a128c099852eae1301d40af546f83aa51ba2abd21d078203542ab9546a8a700f4a2954598d025162449c893127d57b6449890eab73154caf6954b043e5b34adc479d8f3a1a7c3d79708ad071774109822127925a0ccc59386813700e404d966491d3138c0d188e8a45b0624916883d2d91670e220846ea9f353e490c96b4b3831cbc94359bf819e010c0c7928b28f94e9628193a4861f0c3c06459bd89e213bc0c0546f85f651bacc5c7030a9e665c2de56838b7616fc2a89996ab1f5a0c98c54038c9657e2992c2ab331543961d990e490f304840ff88790ea10e6e19b839b07054ba61c293252c1132be657917d0f1245da657c78b280532b638b92e92b1d32ae6558d05195a167c6844cabb37a32ac2ca8caeb37b165c2cc8d06b35320d403f50ad8346066c8564d678fd6359ac8dc3d7323551ce2579472b06b11ecc1a563b84a658ea8fdc4e523f555ee06a957ab07f12fcc1f5551826266a2096c12d2aa15d3e0ec974e8cf3182433c55478142551aa8ac3312a295bf617b96fcab0f00ecac355b3809e56caaabc01b2aad56262699588a91b0b94a4659bb8d0223bc99359b98eea1362cdbcd4f13b24f22cdac50129cd66ceb9480450cba5cc2ad1c0d52af6315a474d5a30b4620f447459b1818a58849a159af8cee138435d57eb88f65faa913c001000a489acd6c067245d56ae33b95ab2acd516630e830328b159b633b966cb0a712b4a6e55a189f657f29fcc4e52b41213e9fc884ea84712d4a11552185d6614aa5ad4b52a4166ae133826907460572cd4c5af29751576302867708f24ca446c88ed0aba61aacd3c78931e166960219894ae4b010cb9252638a0606a49319468a67f4dd4030933eb347120c5db4265829e072c132526583524994a3459a1aa1a043aa2bd46128ae667e30e867709ba1aeacced2810e661c1c287599ba0c612bc8365999a00a63a49cc9002a7534ea442256abad560a52ccbc6c9089a1f62ccad95b0625664e7088ea71db63b2c6e68ed70c0a4bf2cc8cff105d64662cc7c70723f966362258318b317112cbe64d678fc61fa46b35989a3ae467428190c8b30f0dd4385852ab30b0e84bf958e78082639c05554af808252bc2455983808e51eab16c07f07270e4ca905565aaca212aa76d6c700da12a44c49215026253b4b1659818a9a07042c146cb8d960adcc82597f8b8613a2cbec8472bd152e62ab94b8ac6758ccbc4564f8356593acbdc3af2c3d606e1788301303565e62a980a12d9565de911924ea8130c0c17193f108ba5022cbac89b064d51c62ea9470b2e7070c8855971865a087486e996f80d64e049e4596d8cee460ab29c20b2ca565ae394875eb2d308742de584b85e25d744228843127a4984a4784cb309562d61728301291e3a1cbd354c1931213a42d796c68a5b17542a38221013e4e8436486c30b7214b4b0046918baa151c3da81d90b0917b62f686910ece5302c58c47117655b7601c80aaad9b070c9e843f180c2032208cc3b3023223041f8563383b20354c5a8e2cabf31fc4b195443868657e41614e298cb21d6499786f506d618ca636c661241131ae39f85eb2db9315e28880d5296202846348c5724920124a218c6b0212052c1c194eb04ea0a5c01a8733276531ae28880d52492541c73d850f09de5b32634c6f13161315e38586f90a1d0f960cb8e2887bf06540d3901a879b315c1f283df18d20f3463543df87be0f4c6365967809e0d4414c4127824a049c0614fc79fd63edc0c98fc6b2cb1f8c5fe5963b132306acb0c6850bf9657e1759854b2bb12bc92847d18a8e1f42cadd2150896030acacc1970149655e2e5824eb2ab13d409680dcb2a71ca43ae53f185c65d72449c87311264fc20b3c83f2dd6001c0b3595180c20dcc1b8994f86264852ca6c06d0951652e436816ab2930ce419e8207036a05eaca3c6f90e160cdc19e99458a1e045aca1c005248d495e0239256b2830dcc1b382d3327a375ac9fc7b5304964f619d8337009a0be4148442585ee1092c9dc2e330a95d4604f833b067a11f4ba8591583766452c9cc6832c0164de0db9516884b0ce419b87b503a61092444d2470606222419259219b6207b4c90593585c63762c99c71d06130c241a1592b860664aac98c3031e1964be1818efab25b0bdc210592b860237e2c94c0532e21649e02287090df20cec19b82f505320a441678618b24b0ce419b8be397ba2f8c1eb8bfcb247573c9fb5491813a5242c8fc339067a391cc8f8f08a9230114a48592183d20ce419e8db11b6607d40c185531ba557161b8837506720cf40bd95c507e9524619d833d08fa524286ec55321b9647e2a98182b23b071cc8a591b8e3a4b42c8cc2fd1761645e0679538b22b15341fa591382220e7408b589385ce624a84bc06d08fa027cb638161212d64460c48f5cb17b20f4b2d516da4360ba4c5e916ca97303541de94b8b21f01b4196590da66e20f2c85c2f3311d642629595dd8e065772c83d4bb0b0d64162fb8632b207067c7f9590183b2161aa39d895307a0004a398934af3f00ccbcf84d8b1ff08749e457f9873a5fe2c7ec21d0191639ec738840afdb154cbf6487992c221e2993c059264d244e0f895830a82) (ReplayFast.packedGroup 6 0x1dac1708c5098b31fa463e4c518bfa10a40818a3716cd1dae96190171fda318462c8c6318aa314462f87690fc646043b5896f241e316a7f6d0e31fda432a871c2e522f93fb636f8feca1974604844cb7d16fe1f8c5bd5017873a1cac40c875c9fdb0b8c7f6500b8cce0ed263acc7519460f6c62f4c5b903a316a652c7150e36328a51bc25d146d040e901810298df0e5415082c28207040c637826324ea5fe2637c10324ea571a521c3952d51040e0818b212a26204c3de41038bfa67f4081847104ba4b0c5b9847104ba098c5be950d16ee157c8eb846b8fde1f94652410388520cdc1f2837b08d6040c93d8a42987b324c61e8599194d31366379089192531166228c4c9fa32de45bd864b16c93f1e7e3864d29e13f1e64c864f1891290e1ce833707ca0dec235815a8207040c0f0442987ca11042ab839d0852134c521817e9ddb461c80b82ef1fd93a3e170917c9bb72ed45e08649177910a61ce8429148709745214c8b8c7618d466a442997da155c1f2844102f658a42fe99fd08522cfc61b4b6396ee2d8c2cc8b7e8853155c1f2844102fe05ec976854d003658a40b18b3f085131f63a68b7592f626ea43cd9f918f910a61ce83590e6a1cac387855725aa17f41f28441085267f4961815b0462322c43c82850d5921e65bd8b7716ea2d8c5be8b650fde0e5443c4c8b8882098c23280af16e62ddc5be82fd1f8d17f62fe8bed84c65f9a2fec18507ca11042ab92c30bfa11c45f692ed191654847e24dd59baa45f40d2819921c537568be91510316443a66ec35701fa041c19b9779305e133c268976d09f1322e0c285fd073a545c0af4bedab8e17f60c283e5088267f42ab92c3073a17f41ac92d52ff21bdc5c58bed02f658a400d80af23fa1ea48bc900b034e432a5f6c185171b5fe49d18c429717061464599ec8f7740940d3904e8bfb155ccfe8c7f07ca0dec22084650bfa54340c292ed25861eec94e85bf2eda2e345c58bed1826313e3b792a6982706145f599ed02ca43fa5f6c56317da0f745f48c0f8fde475a5f6c563230243b43f7816517d12e36a868be7182e306c2de8551254e30641ee8cdc8f77061497687bb0392304a3ddc7a923fa1bdc38187bb171a2f9c6048b8f183205942b283dd21d92e365c5859917da309c0b283dd21d52e2e5c58b91172a15843f491d68f53303c3d48b950b2a2e32609cfd122f117f60c292c3066e162439885fd04ee313a2fed2c32792053c2fe93c08f53165c2cc8c128bfb061496185890e62320caf9833709aa1dc42a494332ef21ee4b8785fd00e6128427443e5873a11b4c1186f106b2155c12b825d25da098c23799fd258667fc74786f106b238d4c038195033237541f2874924ea16243d48ddb05fa0bbc6554dd59baa49d47764c7fb3fa155c961839d087e5fcc236982304c6095c12e87490de2601c1ac92ed2a4231fc1f2c1c907c954864098588a3db0b9cc2742b5887e0ad4c114d7b873a03f46bd508987b6316a7e3c5bf186e67ec2af91ec992b1f8c64a4e93804200d26dec27505290f966de8fc707ca3a4a7e3c1ad032a38ea6dec37f06f637446da81991b79320e26785829887310c64190890352638a641cc431f8d320627286772a4131ee63d8c810fde320a877c1a9215143862cf96d6981f306c607859f171d30d6b5890f722d644b482d99cd18693f4e87098e51fa54386d0390ef03424382d03c19503124482d02da0522e245f2d02c78d0f16468a61ac1ed1869680e2c492b70a96160ad00c5bf186e45e2cffc749300e31fe61b8ece988b3114321864f18953116622864518fd13e627c877f0e1967f63a28443304547b63f791ec993b021c25093c900e531366408c4d0c8e3272c14c4412791480e0819202a5b3079cc1481dc99970ba47f24c4fa866160a621cc43189e3ecc0cc8fbe989f064496c4c43834e42221ecc3d91883310c62783db18810f662df8fd119560fbc1ec8ccab3f716fc61b8c5f18ea0f6c8bc59f9988a192c6404cd599b633526bdc3590dee037266fc1a7216533763f1918099b7336c31f864d0c92337a66dccdb0c86191c66e4cdb99b6193c6bd4c8d993a19046264c7798de31d43f48c7685670acc64659f18aca158c57f4c8d85725de2645c5650ac630222abc39d087a11b412b825d33e210f42ab94552439155e2678556987f5de4267945521fd30e621e83c0986f30dc61c8c8b0b3e325261cc5990b2e323261bcc39186e165461f59f780d6030acfac0fd020e4b0cbbc976b13722654cf9c56122ed67c61ce843d06b21bcc1e059efb3da2ddc2af8b72b3db2df4605856118315de60839778b3bb0ab4cee476b8ed64c4c1819624872700f4271899729ba02944208837107a488c01c8392b307053ccc159eb8af613a2cf4c6c9062565f634584d8921f65f448759e78bb61b9a9d5c78927555a7e036969f2c2562de0fa98b6b3cb1b8c8be46d38da654729c6c5d50a8e084cbe9974d271a5836b069544b3c7151c24a54ff807a53fc9b559e18026567acefc1f527f167761548034b3b71dd43eb4d8b83b2362aaebc5470f52575c2c299d989f6061497f59d788f21ba2b34c5032cd167561558318a6070104981983ca4b3027c92c572583265c92297c989018601a4297499baee6436c4cd9034b3a70e94c5059d18bea1864379868ca8af0c2ca2b59cf88fa))))) (q (q (q (ReplayFast.packedGroup 6 0x57cc1182c92a6d10a6042839d0851040e042839d020602142f9846104ae098c2ab840b081a0fe4207808f011a4fd46de817b33fa0ab4c1145fd97862f041dc8c0f177517ce042839d1cb9155e042839d08d2397227ccbc317622f0438892d089ab0d4404244a1999a0b5465f449f8a9a152406e427b873a021413d842984c6397213dc085081a103c2c49707010a102c024827b05670b146de427b810a103420783f9066e67f413d825708c248842348e6d055b601c156427b810a103420784290b11041e19b839d010a103c1fc840d0816041ccfe82b304f63972214c39d0212056a1ecc2cf27da48ba13dd7d704c6095c230922108d205fc13d82ac8567041ccfe8085081e102cbeb840d07f2548c131825708c211a40bf827b30460ab63a187490f52390478882b305590ee65c599ee86b7140c87f42c78a06423a159c2b3058e05945bb87ef16f90b1e5f587ef17cd0ace5c787ef17250ab65bd8be902ca2e420fecfbd160e3ffa083c085081607f40838dbc84f75f5c2de4107873a041c024815c84bb06a4b1b950f01f107f6162808502530e74081c35102b9022e0208087adf20b8ca064085873a02141bb846d04c6095c12e80870116040c162815c82074b0c2c482a9055a037c08380fd020604a45c58e9324f600b47ff8c3f032a67d2094c02133ba5db450a89fd144e286c50b8ca50abe0484b514103858e0ed2045c085073a022a043c39d010a021c045c377102611ba043c39d010a0ddc23788190aae022c0818beb0aae2fa4043855717360e74042837708da098c2ab8be7073a02141bb846f08da08c42b287e104f6290a081c08b073a02141bb846d010e11bc3f082570252159438d83dd0ed2040c4ba896f12c222dc14181fd073a02141bb846d04ae2e42141c433077107f652196a906b64c640b28b8082530e74042837708da098c60c839d010a0ddc23682571726021c045833108662ea42ab839d010a0ddc236825704ba098c961858902524bb460941298aae0e74042837708da095c12e826325861624118846f053a0d643878735171a15843f0817b0036008c06180af183a308c32592990e7604a41ca895d115607f43dd8fb081174b0c605839d010a0ddc236825d04c64b0c2c48c09010e0e74042837708de1f84236825d04ae155c9618563011632c46af843302ca0f743b4931921da22fc976897906b21c3c081408b810e158c1ce808506ee11bc3f0846d04ae155c961871101160e54141864b0c8a0acc53b810285674b0c1ce8ac51586356c6ae873505660d62147c599087625b2141c7e10ac61c44572895f12922f94081c3dd25a1022e6548cc9086605941ee87692b1e4b42043c39d010a0ddc236825d25862dcc1ce808506ee11b412e826302061e04045808708de1f841188ca516ee2dec2af874d04f7259c48f85d282531d3448e85ce8207022c04380850aae0e741bb846d04ae11bc12e826325862df44008b771876316a045c39d010a0ddc40c846e810f18ec1da8087073a02141bb846d04ba3f42043c63b073a02141bb846f0fc211b412e825704c608c41bf855725861cd4141828d051e0d6407e83b500424bac4048813186e337415c808b010e3102045da0122f24e1c2a785bc810f311c63a8c4d148624742e84085825218ec1da81290852040c51b8d7b0bfa021c31d927f01160214047828b04f60f641f286491446288401a43e5943a271401a43d9941e284401a4087825210a40818a370bfa021c7e8427784ee323464c427784ee312431e8c4a84ef19143258c96810f10a40818a3704ee4b0c5f68589025218ec6bd85fd07ca11041bd8c7f33fa155c14687710942135427c8087279201cc24f9a0118ea0f643228c73193e0f6c62e44f9873a1cd41ac82832586337226aca21143e27fa250c735066e4a7c2f994c308fa128424e86bf1c26135427c4771873a1cd41ac8bed04ee04a431d8429020628dc2fe8c452546530c36a8471029e30d463d8b7b0c9e2d9213bc81525aa04a42148103146e35ec2fe83e508820dec63f92c3102611c413b92b70d4e1dc42c187bc84ef008431d839d029e0b4c7e38879339e041c39892c3066e09dc6274129873a04a43988b6d16c610a40818a370bfa4b0c61dcb730e2a2dea5b6c80f0eb92d8e0948815187610a40818a370bfa0f9422099fd0aae2ddc5b18c5116d909de2c184e90a9650ccd0187b9305e09dc64e9960902b098c40a8470987717f42148103146e2dea3b5c96f25a104a6961855733fa0f9422085fd0852040c51b876b051a2fb480b812918e230ec64d8c851932323c2cc8ca518b104a680b8bed0852040c51b85fd07ca1104cfe85572586317c0948c77187a11ae2358c951921317e389871f1911316e5b68b6316f6314662c8b7e8253405c2ab99fd18fe0f942fe842902061dac5f68c350252314261ecc3d194d31462148103146e4b0c5f685890ed60b7c2fe83e5073a04dc19f815b08ca314261ecc3d192631646514c51a212402486491d7019e00fcbc69468986b10a40818a37258616242fe83e5073a057c23299ef23ad04a6961837b04fe008466e814f00ce11c4142827f146e0a342208c37025216fc8ec86df05f904a6220837b25865b0c094870709e64a741f893b919ba18e40438673186930de2c58129186d1dae2ab8c7f0bfa10a40818a3733fa) (q (ReplayFast.packedGroup 6 0xaec039836706e60b4c32e9729117e2e045bc8b6d307a51cc49f8de9113a5ada5c0c37306e20d9c1ba8f1b1d663b1430284af180522fe78a8df5117e3b02039c08705761c1437c837106ce199437286e1059e01cc7908dab170211bc3dc842988523a725c0cb811bba4dac422889b32560c925c0c04d05ea3802359c4570f1634b2039c0870cba19b433786e50dc201cc254805105760dcc1b883190d65268e18384e52e8d1ace1b887050fb264ac1928bd517a62f6444b86b326525d1c6fb8dfb0fc65efa039c087059e0dcc1b8831906ea0cf4039992b134e268c1438bac96f3379c45f8e9e96db37dc45f8ec28cbb19749b14b63a84260da583c0492abd2b0e23d8ebe94ef0cdc19e925694871a5c2ff85fc94435fac41e48bf80be137c183974690f3158c3ca431186720cdc6628339066e0f441f18cc0810f021c058831090cf421c99597108dff1e449c2431186221b6c04386dd10ce021c36e86db0e0a1be4ba187b90dfd219e1b3837305a61be43ad870506e25d0c23787b910ce0b045d38ba9173a1fc477348679b5a10a46c845b7934e5d1c028934c862316dc36d80870dae1b7437c87090c3202d4022870506e60dc41b399272a9a0c4423787b905761bfc43384291e3a3ad4302830117a1219e8b3917d0c0a287237fc36706e211bc78b84291d3116de04386db0dae1b74a8b94a90b6e37ec6fb8df50e121be430c8de7117e18140e7841117ee11746f045b786ce1be436e875b2952545c36b8045013a4dcc9d086ff00c258ec3648f1d269a26cc4ea808b8fd62732043c8670dba1b5c04586db10f216dc53b82bb1486021c1808325112e225441f925324462882043cdfb1bc2117404380411bcd29de36d86d7143e219a521cddf1b6236dcc908a3788ba529a2dbc5b70576287a2dbc8790b6e37245218a771bf63bfc70e81a9146d29de5218a77108a5bacae880411c0d29de49e889b064a29dc1808df294ef1e249484a43a77e3b4c256895b1d4516de38286f906e20d9c19b833d008e053c0878185039a072c3db846f0b6e28dc6ef84291b7528de180972290f337646fb8f1d060221e473b8a1f05760c9444b8895107e488cae89673317e386250fc0492a9921e6180845d2cc207a40f681f5323d219e36e86d701161b6c43c8dd91e26219cb778df690f321e450f8d831b0a28a68438935127e488c44588471443489cb754a1f943e28846d84a1f943e375c510d3a92769287e1608a1d8602421c743832490f3283c43c897986e60dc41b3837530de18146c9487980a621e46eb93b5108a20f449e867b12f1283e6fa86051bcd25e690d92230d321e0443c8f17291e1e2c7788e99323a3914b5a8f050baa151c2c281d303b239c4a968e1690f31814b778dbe81171b5c36d837306ce21e404588f985a65532045c7090db60dcc43c97510c6a1be430c83670dba1d6c04f806127424d3436489c913aa271c4e6863d2a9a3c5c6eb8eaf05761fac04548798092005c47c836706e61b6c16986f90e12186436e875b242a1b1c48e82c110f2360a48ecba7174a18f45d148f98db63b4a45fcdfb1bce379430288be8dff1b74a48837106ea4dcc37f8205276214b411446ff8df21c2430c951729520d9cb1d86ff06ea02741b8833d008a01849d0962705fe1d6c1b994910c6a1c143db88f912f2283c72c8eb5123a3aa2507c60527322ca44ffc643165525e678b8e711de224763c4845d15cd23e69d082ff2a2e095427484ad1da64e6475148bf8e0a1be41b8836706720cdc1e4878b08de1ee46b48d550796358243ccda70cf60d9c1b983750db60dc4c3787090df2364c30c8605008250f42568cdb19161b1cb0948678dae369a2fec04d2abd17ce5f083cb17d516de6fd8de50853115cc92427b8b6e113c09887db0e0614c2094cc1718321f8c60d410383124442042c085025210a40818085081a103c2f9814f04f6162439a85150a92161213dc5f3029e1444042827b085217cc234840b2eb6103420785fd07720b8c7ff4815808248fc245480585ca40521f8c3f108e520062af8c0e855b1d1415647bb8aa663d23b8cc051842123c60846fd8fc62eaa375c43f08e5155e1ca864f0ea5144e3f18bc489f3110c402847287b30f647eb99031f71041e43381071f9e3efc0c38fda89ab3f247f981931f7109ee081900b0aad040e0819707010a102c08181090e6e09ec1ce83370566056c23092210dfa144a159c04905650fe6172900e82bf19ecc5a410389aa0e74081815a820f041c9578fb4820f067c0c68fb282070214206840f04c60ee408382e5010a057c081827b081610340598ff3176a668c5de410782be09ec08380852b8e098c206840f30420ee480743d987b242cc0cd912887b3068c0d4909884bb00fc12e415f873a2004131815f010a103c206840b07f213e440082630ee2040c08384d507b21bac5b88b7d16f22decb5886930c9246ba375c1a303520bc485144f997862d9c2b28bb687e3110421f83f087f30e7404283c9081e0fe420581030ee2200427c82f102062004131808504f6041c20691a30f765ac227cc2631bb62f045de8bc309f21f8c98d8bc489f32f0427c8a292c5d141e4b2895f125223e430686eb0a0d200608184e88f7709ec083808522a2066c1a890ce8ee3040c2abc72b0e8602141ce8337076a1d74234846302b6) (ReplayFast.packedGroup 6 0x3944382870b0ab2084c2d585b50d3617f46d58d890cbb19746ca469b9cfa397c32e8e228bfb01cc2748371010e0dcc1899215002e02bc9e4836701ca58ec0c281e90e12394431c83750bfa0b4c34d82c117322e745d28ba11756115412286b5168e3a74aa781568d373c547608e450cbb11ec26e95968bfb198c33785fc8b6f01cc1b8808706e60c4c90a8017015e4f241b380e52c761c14384868d013e215c0bb81850a6607a472899510df20dd46d38f191c8e3b0c181868109ba56b44728943264e1af478986e51e3a511478482130a8e16acc7087b709d2359c22e866b1a550c662a38228862300e45b180a686131904b3f40898d52629a039c37306e2021c18c87050df20d9c1ba8309011218ecc95869b00e63c6c37187d90eb616dc79040738d36021c039830901120c44b94865d32560dcc1b883190d66221c6e198551d3d221e31d86f906ce187465c8ce91db21b8c354875b1a7e192c6a346b3810e0c24044992b06e60dc418c86b30d360c24188972900e664f4761469b80e60c24044869b06211ace30e8bd28d371a3c31d8a1e8cbb0c241889729011201cc1b98371010e0c646f4992b010e37e430e8ce9160e17fc3548df7333e55d44a143118612022431d807306e60dc404383190e0a1be41b383110cba37dc6c286e305821f643ad8dfb325632fc5508cbb09ce1fa465b465d86120224039837306e2021c18c865d058264ac5cc465d86220c24044863b06e60dc404383190e0a1be41b38dab1b4e0c1c37187d90eb636b42dbcaa109ce2f3c5ea87e917b10c4618480890c76021c18885b70cba36ac4bc8d830ce719dc34b8935127e488c423924f0002029a32ec2c100a6268c6ee992b11c516de6fc8d85141e36c49b58429a422559a188c309011218ec34780730e121be430c85fc861337b404393630caa01cc583808726c61b8432a8073061236ac6d388bf0bfa360a184c3710e0a021c9b186e50fb21b84039837306ce0dd41888f1b1e4210a46ee936b107a488c422893d325619ec9b4968f291e138c0f4830888534d8c32a85fc811301cc043837306e20d9c1ba808908521b943718f151bea61bc789830709ca51fc029884b10a220fc994889b064e4dac6eb85fd009a17fcc53869b249a0bd41e88e9888530224039837306e2021c18c83670cba139c359867308de37b42148dab060e16da214c6f90e0a1ee418884291e411ace1b9837106321be41b383750dc23c546fa986f0eb63c5cc9580530d022f3c5ea87e909ad19ce0448073010e37b43398da706223c62339c673141636aa339cedf06230c1c1888887064d19760448073010e1be41b3865d1bf237d46c286e11bee19dc3598db10072029c422893d0d2e17fc3ae86728d670dcc1b8831932565d0c6fb8dfb0e0a1be41b8836708de1ee43598de48cbb021cc95808906e60dc404383190cba36ac6d186e11b4e16dc505c8bf2e86360a45fd95f1b2519760448073010e19743708311064e3b7c443d47f1096214441f932912964dac443867723f622fc5218dde917f1f9cbc548879e3a376422b804d22fa0bd4c53465d810e3c54373994130aa3aba2dbcda71b5a1c1437c837106ce364423787b90d650c4602983710e0a1f641b9836706ea225c44a9329244651fcb4780bb1e363c840f484c509c6523c184cf0d2e9a3bea044c07500e6021c0248b07314e1aa4044954d06e60dc418c87050df20d9c19c83370dca198423787b906120c4465a8d131a3e34a469683870e3a1972188c339066e0c441c688871a3a348c6a68d4907961c5c2db4887871a0ce419b88871a8e348468d82a307a21c74a21488786720cdc3f895f923020f446884311996632ecafc8cbc86130c2418f83111d3a0c1c6f2430986e21c143ec8339066e0c246b68d531ade35646b58cd3072a1c4432ec3d70b6f0a8ca21430986122ff41508339066e16dc6a88d57070e1c741eb94428b6f1c4463787e3110e25a4572430986720cdc6618cc7199e33441eb989a811301cc5838049314e1aa42ff82f5010e02246fc8df71bce62046d84089810e02246ee8dd90d025724c764089810e28a478c9855233101ce043837306ce0aec32e807305a65ca445f85b7010e19741b3837300e60b4cb94804906e20c6418480892e8664ac54f8edf0c3a3a7c6f498551b850c262db837300e6021c1b883193256021c32e86f914161b9c1848b6d19c634d4699828916f12db65b68b810c8633ac1448d40970333a41448d3e96db18fc3248d4686130f2419c83371032202c401881708420a245c08b6d0c7e34646948d4b1a9234f41c2872106112db66938d431a7635145b68d16970334546928d391a6e34bc5b6c3853265282e3719311154116de043865d06ce0dcc03982d32e520aec1b883190df2282c37193110b6e22fcc958aa195422db46718d350d522de631e8d3096db18fc3218ceb0d523502550cd3319d2351c35486491a7d16de1b38a0b0dc601cc37c9311010e0dcc32e82d32e52012415d84e701120d9c1b8846f0e0a1f641b98319325622fc54f85b71e423a7422b93fe8b6f18747638de90a3213942db4a9f953e2a849a64a0b810e19741b3837300e60b4c024837106321c2437c833d16da022430c875f1c02282c143992b154a2a74550863d1da52db6043837306e20c645b68289010e64ac5d64b6d810e))) (q (ReplayFast.packedGroup 6 0x32363909442991728647f84c898732102c2374c878e8e0adc1c14c85a62e390a63fc19f034a3eda63ec67b108a20f444899e1116131ee285850d27f531d61788301303631ce33d800500020b6490b971098e34e84155978298c7532482c4c3f819e4c3a61ecc3f187923e615588f898c309bc9e34c5f85ee53f262ec54b0ede161a00ec351003a30824e7c35105ee109a2f2c5e5139d18de0c781a921fe317c0cd818f21b618dc7ae82f1277e12b425f910312b643c231bc19b031e436c0d3818521d601cc71a8c5d22090ae631b929b0572485262fc19b031e436c01f81a7030a312c62f90eb18c2178c81a910509d24e3488084ad0bc65bac17888451082226c41b88db18c60b0488186db21e2441c23c84870cee1384ad04c638656020422896e098c31ed4c3684d31c6a38ccb7e4c5f831e069c8758185031e00fc0cd90db1896014c71a8e3321e2317488296eb28a620f48819223249e1b6c8834c5d8f6a5bf4269986c98b750cc72b44a58e921d1c2524c518f6a1eb43734c4fa892508a626d6eb244a493a625c18f035243fa624d0bf032e423a623c36d06d208b2622c0ed0689310638a859518b130fe61f8d010fc633fa61fc7eb0fce342a61ecd0f1a061fc46864c3b990e044261bc39907420a5a61ad5992509308617b9966983b12bc5fb47b1871632b23d1c72f0a1d1e5e3cb87a327651e7e3cf87b127651a5646e926111be24f40d587910ada132c34a4c138a6a1e24a8c4c118e620d6242dc0cf0a76140ca6588d711ba486c42d926128bd303e3b7937a98070ddc1b482d28a87150c9ea4bf78cf60b94a1f4bed8b665b9243dc2a70d6a24820ffc433263207fc43d88bc97d710b495c4be98a6a1384af24a338a8e28ca5f2c55302f919ce1788672811351fc428894b0d020c2c27280890d752f860e0854d26ee55ec1164bd38ed20a0a5e8d94b10952f3e0e395e69747035c5d14bab9bc6363c7304ba3809e07641a8850b022d2e862a784d89737139c60b4b998bae575a2f6c7190bd92e4e160973c9723656c1144b8d80a6514a254c301273101c6038862f09512e2e30e8303299d2e06a0896f896f35cac923484980a659fc424924e96db5a840ad4b638cf6460a583c2e332865be2550c79129592a7ea6094ec94870cbc2178a29a42622fa510c7111d19287e12b97ba941f0e4411a8d74941708fc95c48fd8e2a438447e87508eb70e943ad497d86a2013cbbf48d38486158c469960a92f3112ca4f48f9889652ca45fc71d07c60d0a443c7292ef9051e08f81468f9b1cac3e6485782ea2ba2099c1332d29102620495b68e17001405542d1822204541a881e285930b24032806305a10b26049809505924882382c13b16a91ace2bc850e8d371a0426e88f68cbb04140ab43718cee139447b433b86720cf42a996d486330dcc1b388f88613096c0614073861202c4370831900e60b8c6eb430980e60c24051837086131284184807305be0cec19b869b0cca197414c469b80e60b7c19d83370522197602682e51bb10c2603982df06e60d9c1698308894301cc16f8049314e0b3c18c807305be0b8ca548dd6863301cc171831886e30bc4c9a43198c760c641b882e500e50dc603982df06e60d9c6ec830929520b4a18cc37106e618ec36b831326c602c46ee8dbf06325ca49d08dc332ba36c218cc63b0dae02c46ee83030dc6377c1b386f90eb60dc438287d900e60b7c1b9831306720cdc1698d8305260b0435384a119761f8c65e43098e121be419b86190525022601e84b528fe212c42688d9106e0c24244408792fa4daa039c31900e6021c044463986264f22044c36706e61b84ca882d301120dcc1b88017329d0226044955e8bfb00e4c19431986323b622dbc04131290c660398371010e0dcc18993a10632394490a93c9002e07a42db85fd0c7219746ce992f276a211449e889b210e17fc34d465d8a76065c0398371010e0dcc18993a10cf61acc32e8daa8d67021c01c93b526aa21144fd87891122003c9238ec51e4256c43728f148c7301cc1b8808706e60c4c9d08d831bba370c6e784dd08f614ec75f99bb0f121c2a2fec08700e60c641b8837306264e8472893c90b6e17f490a80170e1218e438283390d6637746e18db3060643745e987df1ba618745ec87c50e17375c3728dde8d670dcc728867b06721acc6d58d891b3a36346ca90dd27e211ecc868d9e8d670dcc728867b06e20d9c1ba8339276a211441e893d1136421c2ff869b325e0c0c72790dd1d8a550cc98469b86760cdc9e383248bfb0dcc1b8836706ea084c1038e3f1c9a36246da8e391c5e138429a847b29ed16de0398371010e0dcc1898e5127421c14384868d0632027c1b3837510ae14cc2a685b71c9a36246da8e2f14424ed22dbc31900e60dc4043837306264f2438287090d1a027c42b85b70a9a0dd42a38229277e14cc0f49215002e39449d08337067a17f412b810f1b92258c70645fd8cf60cec19b85fd2d321b9c331866f052d17f619c833705fa0f346c88dbb22f23a249da9835107916de1b8854d06ea151c11481e906720cdc0e98577039a094c17e8cf51b7645e471393e31c050c66039809f010e1c24382837306e20dd4ca883130d1a48549e48857002e02bc0bb85b70bfa4dbc18c45fd80e60dc4043837306264f2490a8017015e05dc0c2853303d2) (q (ReplayFast.packedGroup 6 0x34962f880a703be2652691c5f1014e156c0ef9989142934864dc801f0062344c61d8d211a26133c240847f23ae3bac77387a1320134868ce82df245234640c48d1d10864e4c6898d210abe265420e89d09a43062409b80272ce2092268fc21d19e9347623e91c320e60b7c8ce8d1ba9b248a267ac4cf19e9346616f919d245220f491180a708fa44fc68c94bf208134660538e831d0a11f489f919d003e346425684b127c23dc268cc0a708fa44fc16f919d2452210446d8d1922c25f048ae8d13106e01042678033003e00c4b40848909f617fcc1f8f7100b260dc03e82bb026e5aac14b8c3b0832429c2c394dd22a9346617b8d129a2f19144e64b3b85762cea68ad22b0122673a58ec0391639344e0538471230226cc22a914a986b17c48044a0d803e03921f6c4cf006228341f68c3515cd17c62f880a7003e03940579763136517c62f8974323013366281956e8be311542f843d387a629a41f58ace87a70f4c1eb8a8292e7007c0728411015d187e00f97848be3029c8a5440f88fa470a1fac7370a290e4e30e89c8814f467405383f5072619ac27440a78726029cce784e887eb0e4c1fa840f201225cc31d89cd0be2259c48f861f0eab00cc00f802700625daa30fc03d0462174c2b0855f0dc21b6c8f491eb05e25c2a2f8c7150e990fd64b9847d014e622c1c983f504622bb457f84c10c76336458285f10cde29522f8c47d238600f423f83950eaa25744b38861123e174c2e8858b09b6121c29488d715fa48f4aa185970b2a125c51d8b0b0be20a8c227861f0d5e1f7266cc033003e32f6936950d0cce0a5a4b9c0a71f250e4e0538f9308fa029c2f185dd12e64674c4583f50462007c018839304aa09640888d128727475c01380c3099e00c47728ee923be41cc8048393030a065c0be910892e7178c1fa81c91a250fd61fa885b201120060c8880087eb13ec053847f08fa46748e18f9300b20fd4288850f197a06140e58972997b11f4053988b0082121c470883b003e00c49cb950687eb3b9c77584d1099e00b42f183f503a65d3c68743f588fa029c8ce988b09f6010424388e1108e3b9c77584d1099e12040169181197a343cc3683f50a1a507405582f323d132f623e80a7233a622ccec4973a30211f4020988b090e238442382e70155216e00f81c926da1442053c85b0bc6029c00f8027201246748eb80af0392513c12f82612192442404984ad2e49216e8ce80a710b640240e493b10a21216e27484ad014e133c00f90092c3602bc0e4944f039e475c0c290c922124604400c04310b5125600f80272ec9103e27d84cf2c360724cc440a7a33a029c2078495039614446894495881e007c013849504be139c0494495814e103c0c2801f004e13a425f84952eca13a425680410066007c0138031197a02ac42088db28fa5dac4e888011399125605392c9197a2682053c40f030a133c01385e3277e06ec0e981cd095a25cc2c08cd9014e030caef81e9197a432488493e323bd029e020918108fa32f4055883d247a41cc8e184cf0066007c013803100be137cb5c80a7092a5dac2cb91de99b31e048c08073099e00b475b90b70f3a00fc8da82f32edd25ce20781cd08fe145439b87330afe4efc25685e30066007c8ce897305be0a624b9c4cf308d103e267801f006225cc8c08d1530da178c66c8d0f029e043c207928c9a2b265468890c90352475a689d9891371344600f847f0062053cb974d0f899e11fc28885150e5e61b266cc4cf19b125ce4ca83f58792133c018847d034e06540d68d0f12e644240be81e907ea469c8e4805f09be029e02082ed293a029a1fac031099e0654884818107ea61b42f187730b061cbc77593b29a1f06b40ca84cf004e590487d9111277e178c256858309f65a1a4b9c4cf006241dc816903b0bc655ec4b94d0d941a2afc1ee8ae68473003c005921b244608e2685c09f0aa265f20a2c11f072e05143a84d0386da4c32680c6f7313d33fe2ec928c99eb00c40be8405030533ae0dc820b2c5133a628a954499bb1604086858499b7044cc0b810e99af184c801423983da08e2669c52b32f24e1a668c503199f014ca5b4ccd8582265a664c05f2f6132a629a85c52dd1312e62592f3216531fe6548c7f034206940ce8fbe998f140cb2c9466998b136c24b480fac9a519a3adc80f0eb5330e2a8970e99833d4c25890bc997f0c0482f4cbd85da460265dc4b505c653fa4d1c4e30a6a5232446c2f113460c1c000888c99731aac40587bc996f1374a2d48f9874e23e21b1c59526264a3c4b683632d1521e6388876510f132d6220825308d932ce0758c9299630e8498d4cad8fc61d94b0a4345872e039c38b83449953360463f8fb503563f6a552caa90fe22a92653ce91005e52c218bc7fd062d31fe65390ad18fe3faa653cd811fa932962a9996889df13bc2874ca3888210fc9e44c9f8e2a1d4a64ec7110fde1d42431c38901ce1c741f688629937047c66b45a5a9de169264cc57d10224b222fcc57f0bf110260ba84470811215e2028856992f0e8423749dd82765b12480c5470b090d1695883448a4327740d8887511790d963a083651202148264ad9b91ae500660148019021d312684886371f9d06ce0d88637036507f60fe8637189107fe0b281fe91ff23fc0644c93871229ca648c5652121323e07680e913c5) (ReplayFast.packedGroup 6 0x350a531c72f0a291b4670387a08c6b007c05744f98da2312c368802d09f211c405384cf006229e4bb18ad889f31b4401383a50dd6485431a866d0cb2198401691990066007c23884f92e820b9465f929314c5312e4b984708da318d400f86d10cd6312c4b980af261613a2625cc4b005a1b4417e80330c6a198400f866d2525312e31a86d10cda347a368c02d0da2351253cd99113411b4601686d114f21ef400f936d05f929e63688635005a007c53c8261186f02bc17e4a79814e00cc00f8d41088611bc2748663186d1b462678031081610441fd84130302118431a80a7099e007c23f80310db65c74c3686d11a82352c3ec84d50de66512368c4cf30da029c00f80310bba098c3ee810f09aa289c51187e3145518d601680a7099e007c018863512e649cc8cc8c4b14f2352420583fb08260604c368d1104c6043c3684d11899e61b42748d4b09aa3444ce74d4b944e288c3f78a1a9a9300b46a2cd4523312a0e0cb91a094f3104420a826105ca29fc54187ef14f1312e01691990c6a312c2088d44989700b48cc92730c6a029c6258d4585ca2682625c973099e00c456cc40b07f6104c0c0801f006227344e889950fc6322c4ea810f14bf0e8c98d4a4f8b6224aa368c4d513291916240847d14bd18d601691990dce1b4436497f3074a2b6431a916b05de0bf44d04635805a1b9c36886c92fe60e9456c8645090211f4697863505fa312c5274ad988e2029c00f80af26da4c2c3de8d408da3120423e8d2f0c6a00b4373864509a21b4456c8d451a8f345c4e44d45805a007c26886e7090211f469786350da2110c2379199014e00cc8b5878b13a21db495b8c369997310c4ca4645890211f415786450dcd312e7fa82eb1995135662584d49a87043c28a4d419a82350c59387e31645350e3f487ef1681350659c8b3d0fca2c7a184c027061134fe39785169a7b120423e86c7240134ee0b290e69a7334e45a087ed164534e63f987e7164d296e52d8b390fea2c8a69bc48f23111ace39786b29a6b2cf43f38b389a67029c52d87f10fce353c59e4d31814e2b9c57187e30fde2bac6a78ada997f0c0c65f4d2988ae117488c4d278fe22732016c6e1005929763f78ada94b71fc43f98b1e8f3f27d43f889e68c3f573c194402da32e120423e863b0c3e349c52d86ab0d4e1e7c694802d0c96192457a82af14a51e7e2408033003e11f459882af052900b652d86a70d5601cc30f863b09a21204019801f005a34a43258a5d0e8a1db4a72879f254e0a6252fc6c50c61297603980a714be1fac3f48d2d14ba120423e87470c6a1e7c697c36b24ed297e240847d166a0abc52f4d2d890211f456f82af14a134a63538073014e120423e8b290e8e18c431a86c50f3e0dac1bb8b2f08de1fac56e4a5b9a4e187c31d848108fa296c69486d70c6134a60538b311666193c3f78af514bb139c58d4a5b9a4e187c31d80a71392120423e8631090211f415786c514b629743f18a5e9a4f18ec240847d1a4e18d41b5932e9a4f187c4e445ad8b5a14a2691c7451a2b1db49d94af795c618f456e48bf870a22fa322d98525b65d0230fc61f0c8a271c31e89cc93ff134465883a10dd61b4231fc63f13fe2bca31fc63f15ed1916535861f0c7600cc00f8d150c8219145958d2192a20a5a68ac63b003e009c52c863f0c7a294c68a8a5a8c3f1aa430f8d1f1a2d187e30b861f0cd21a9c354861b090211fc6909741252e26844d382d5135d348605386c913aa2744548c7e3139929be4e889cd0fe226ca30fc6690d4e1aa430d80a714de0b84690861f05c6348a53dcaa5152129be53d8a8314fe29bc3f784e714f1349668e8a5c9a2f345c4ce4d2388fa3fbc30e8ff69a4311f48b2861d22dd347e019801f24752bde31e8af69a37346c5994a7b94fe190c53d4a4f94fe29ec3228a4e9a3b29443f88a5a9a372cc43f88ade9a330b04689c2e3062130d60fa9524814f30d405382e3134133d61718d1a9877137c63a497590da494ca1548a3876663422f8c3a10dd5103e29489bc814f17c4053900884930c1c33b84d6814f344c26780311146029c27d98ad1a26228c05384fb3312133c00f803131ea06fc1ff8116814f09246898d1d1146347c68c82df233a48a442192611082236c053801f28fa12b42078975124a3c3c78893e092eb3bfc78193e0881f467416f92291082236ca3e84ad0492228c68e8d13014e007cc8e8eeb27c109268ce847d3116344c68e88a31a3e103c7d18dad1b5e33d40f48d1905be467491488432726210446d801f00625a0427d89751f36068ca6585c71eb234841244975890211fc3d09788881f344c2078d1905be46749148841106e010400f803109625764b679681026e13ec61d90c89147228c2078d1d233a344c16f80a7003e25d4b4089b509f6348c7b384bf222a5c4c17b91169a47228c2078d1905be46749148841106e0104689801f00625764b6790951a4304dc61d49759caa394c25684b127c23d9a451cd1905be4674914884111b6009c23e8189114613eca3e84ad12ea622c4ca81052f3125d616f919d2452210446d88a309f651f42568d1903123494cf58994914734640c48d1d05be467491488432726344c6908d231a4a0f242678027018626544dc81e9083a105c20884050b0227444d589b3135e170c38d8385323609244ba88a325e9)))) (q (q (ReplayFast.packedGroup 6 0x106c36887eb15a20f3c03987a322ce120423f87a12d5a1d1c7588b2f0c7a2cd23d1c7a314c60eea3d1c031055e061426782330302294453684d48da3029c20d84f9117a0abc0c28233005a2b341e780730da2283453f847f0f4624a2506c2af030a120400f847f0062349c2bc87a1156e045c58280ed1c111b461578185005a007c01887bd1a4e15e455b8117160a03b48544233855e061427c802d014e007c0188233117a293c20d877308065a9408b83bb160a2adc07683e1141a1b448544a4f814e13e411988bd055e0614016801f00622b8c57587e315ce1dcc20196a5155a045c38b83d50f7a4b941e48ade917b3504a0b423389f2029c240847f252e24ac11988bd14b62b8c52e8ae6917b0abc0c2802d099e007c01884030e5e045c2c187bd080e02b426a978707b108ce15781850a0e481a0d9cabf030a133c23f81650506439c87988bd0846161c43a81b30466253c4f3418f814e063c27c8a6e86ab120423f920506aa4a5a283c4cf00620604527817c883734d43f887eb16810fd61fa8586831f18ec1578185005a029c267803108360fb419b8731080606046918a6d0a0e1fac6a08a5109aa063c2bc89f9161603a48584a51830a18d2283c3370e62348c157818509f200b4053801f15d61fa456d8a87015a0a1420c8a510f7a0e542ad8579051a2b5456e8c9f0e2a141a543c4f9014e0cdc3988d2315d61fa456d8031055e0614267802d0806060426a85e3191529b60168403055e061427c80a7003e2aac3de8419150e02b4cc887eb14d92aae4d983370e62348c0188185099e060400f87eb1a822b442bc8111150e34ec5988a4c950f0cdc3988d23003e10640569991150d0fb6157818509f2029c00f803107da045c3978a630af22aac6a08d158e8a1db403993b295572b6c3f48ea31d4e34545754a63855e061400f8031022e1ffe397847f0a1d0fb615784f9005a11fc1dd8aad07161c5c1ea87bd079258644af88a1188a34fc56a43d5814e13e41578073030a1ffc57587e915b615e456a80ed0da242a41ea83ed157d1ffe3b68745030a133c240847f00621e849d9872f15aa160c07687ff215205f41ea9205157d0eee053847f0fd6298c1578185005a007c55587bd07762a9469b80af07b134de1578185099e00c455d81812f0e24aa1ddc2af030a007c31f802d216a1ef41578185099e007c01881810776101c05683d91f725e1c1759603150d2aee0c2801f0c7d2aae1578185014e133c2c18d371a8a42a422c83e1079e426455d8aab0bb224aa6a2c185099e00c455287ff02fa48146a28d3b155603b45624d3b879e34ea6a2ca3101da28ea69bc48108fe1b44552874500e61e82552cb0b01da2aea368c48108fe3824368441b855e061427c80a70902007c23f803115c6106c5528579160a349c55b811707c203b47048e071a6d349e05382af09f22b8c20d8579160a061401684cf090211fc01883370806060456683cf1a4e063c4fa80e91c1234de3d090a8831f1cc419b8185090211fcaae87a127a238ac704818f1b81349e0c2801f0062349c08844038e621dcc20187b89a4f106c0c284cf0062060456683cf14fe439c0b28a45166309646944a7f803e29fa552c47f0f4600b43de82af030a007c5068773125229fe20c80ad1a8924a60c2801f0062045c4944a0d805a1ef415781850066007c01887b725ca1cc408b8929080e0a62494c185099e007c01881810c7f02bc26a441b830a133c00f80311a822c7c3a2876d00e64ecc39787310b06045c5828ab70ac20b5607690b2855f00b405384cf090200cc00f847f132a28346318d4b08360abc16a857d0afe35043a2876d00e61e8495b892905310b5631d89cd0fe22ae422b8956855f352c6318a0d132a13e401680a709020abc30c86f30e5a18fc69a9997154a0c7c692828914fe0b5456692b30892071c1e3463f805a029c15784810c321cb469342af8836352c6318a0d132a13e405384810066007c23e829705320abc31f87f11662296c68d8b2d0c7a178c22e912c96631fd4240847d055e15f420e8d37163618f422b916a8c7f106c019801f0532318c5068995005a029c267863f0afa15fc20e89299a52586c17e463f890211f400f841b00660a5c1578d4b16622cac2f58ab70e42318c0538a5b167222fc45284e7125218fc306441b98c6106c6a5c02d0066007c53598611a93120439386610c31106e5068995005a029c4e687f113a2029c2be841b0e624b046a04d45b32229fa6a0cd41164e1fac58f4d418fea1fb459e4d3796321fd45954d2798c634463f889d095bf2b742408033003e11f4556829714964bc44528adf125218f42f5860c941b2834631c4f9136529e6019801f0cc219b4b554a0d932a029c0168a0d340a29e420b8d1d08ba583c0e582f51a2200cc00f802723321e247f990b318c6511c90a85ff052e0ea4336931d055654041694d1d9a4e029a688c47d23221e248c545ad88fe11f42d64a79814e1fc427c8a791a3e34741908a7e94f300cc00f8a790cd24b7c14c4a79814e1fc43c08a7f1a6a312c18e8aa4941b26544e8802d0f7a107453c802d0f7a10745064c4b889a1b249e94ad9804e030c90a86c91a9d197e1d4847f08fa4cbcb61926d0cbe2c5457c8d371665289e394850e9447029c267801f08fe00c451385870fe2288c443950d0e52) (q (ReplayFast.packedGroup 6 0xe7c0868a7906b108ce14081091a3a00b418e827b09ce34f416a85ad089a1b24ccb8d4f0fba1bcc3b187790b165df498e8305046610bc1aa8a55160627ac57e832f15890d562418a59165227c45878acb065f0e34151811f091e0cc41b2430594a62bb457989e915de2b0457a838d05461c6c08f874109d60cc4215924085ab2bec597848316150a0668e80a70fe60a0454d8a6b063e295a157c2d5163209ee13d82ae85ab17fc019801f1a410a0668e8a6b0212347418e828105be0abc273802d05aa2a7418d8a5885ab0c1424182d4863b11fc39482591446143a182c31d15290b5618e8a96855f19a468f4281821234740168033003e11fc013803109ce0a045118a01142209ec1f28483144e2852140cd1d09ce26d412c802d134226e424189c704f71aa46a4425988fe15ec51342339482120c51d41af880a4aca090c0c30629042605387f108a2007c018818507ce06bc06f828114b6106c2838109021e27d4a83811106aa08fc566842b0242291422785b12c0a08ca090c47f02ca14842ad850e82130614053828114b6106c283845101be0f9c3f8847d04b2291411a82af085e0424bdc8ab704f62c4c197838514e62b343a08121113e1de449588ab10ee665c2c58201060a29ea157c23501be0f9c0c2801f0062045c58283550aca2b3421581650a410a060c2801f00620a04443950d022d0a060c2801f00626682119cd1b04661cfc0c280a714b6106c283845101be0f9c3f8848108fe156c2869297159a0cc4215827b021227d41c7823f0a4205945228d332aa21b245898a7b023e0a9c140427b81be0f9c0c2801f00622adc087838514e6227c45b8bd3148a09662278259338908ce39f80a70836296c22887f108fe143c92487372c0e665c55b8b1314f60cbc1c28a73085a0a9c44f88ab02422914227952e835f06bc15782d5014e1fc4288823304f62ada119c0a714b6106c22883e70fe2120423f847d065e0e14539889f07761e7cbdc8b130a2a1d04379999714f610b418f8d2525e20e9c68d8233054e22aa1ddc0a70fe2296c20d847f047e1454b038b13023e218a16ac185014e296c20d87f1005a133c23e8587160a159485d86351f7e33d456c9024855f06bc15782d50c7654340c283bb0a220f9c05386590cc212543c487870aca2ac45818b01070a29cc2f5860b1149125600f80af1f7d0fd60168aff0cc2120c58c42d5855e06bca86818507761444016847d092a0fd416a8fc12a2e330216ac4af096a3eeca8b8f4e855f06bca86818507761444016847d055e0b5485d90cd095e0fd424ac495339d0fd61f380a70fe62bc45578aed15f648ac1c28a730b5a27a44538aef047e20b464d42d5830a00b423e99f10aca065c58584e70a0e2bb484684af21250abe0d781850776144423e82af33e215940cb8b0b0cb219ac28385ad16062bb4846848f15f90abe0c283bb217d06be0d7950d1a3909ee0c284cf08fe0fd20d7c185014e1fc422884cf090211fc23e81af0b0a161c1dd841b156e0cbc1c280e70f3e5ee458985150e821bccccb8a7b085a0c7c69292f1074e346c1538a290467046c090815b04b229120d7c0a70066007c0d78511031e0eac0d9ca6b315d06be3f88ab701da1444582418f991e2ac407389ea805b029c01682af030a063c11981b304f60b541dd9199035e2d043c490b30a222a920d7c02d031e029c16a8c631a924664157818504f60eec0d984cf006211f43f38ab9165a0e141f084f913ee08fc0739099215e4b3c45388751576058c0be8207035e30ec81044f9831e0b54019801f0756197cc5743ed9a722bac57387e515b50b5616a818f0e4a09ec3a182af030a133c240801f08fe00c4c5080af06ce4ecc3d0877303020f561ea86371fca06447e443d5a152422c0ca8fb885ab063c392827b055e061401684d1003e1ef43db93bb0c7d09ee0d9818f055e061400f803104f508ce0d9818f055e061400f8031046609ee08b8887021d08ce27c827b04662ab4573818f055e061401680a7090211fc1dd9a0508464a5c3948ad50aca0b5213dc18f055e061401684cf0e4a1db469187b706ce6282119c18f055e061401684cf003e00c40d98233110e161c08b827b055e061400f81b30062063c1198887022e133c2c38ab9161203b485985611646141c55d423384660abc0c2818f0366007c018810f077600b413dc27b23310eee267847f0b0e1ca428a427b814e1e2415783e722e234dc22e912884670abc0c281b3003e00c408784f913ee2ae411f80e707c242a484c842312565e1c99d8aba836754340c7c9cd031e0f540d986d107760cdc3988d228367063c68880a6831f0f5401882af030a133c1198181031e13e401680a7090211f45718abf0e760cc41f68ae71a1a466432287110f061e243f78d1b15b606cc51c8d31089e09ec2d886af0d922b5c3ed8a7b0de60a9c30c8add15ee17ac490918f235224b428e895287db13e457183d5031e01cc691872d0e622b741f6864b0c7a34b2368c3d5055e061400f803114da045c3978ea31a450f5601882af030a133c119818109f2029c3688ae315d61f8c57387a312520f5453184d487ab13e43688929155a2b8c0538aeb0fc62b9c45e82af030a007c0188579022e0f52494c0a709f21b443d18ae315d61f8c5738a6d150d1e8e52882ae8da3029c1578233031e) (ReplayFast.packedGroup 6 0x29d4587863d1dd91b4626786cf841616f2354c0e902361194234921c8cf32c4458b8b0d16262a645878a3d0d6a18f42cc91f882eb042407486e30236206432f84650dba4f4c0ba465f89021c3c38887190c322caa0bac4cf01d2046c404851b0b7211a440c83a104621b8c240847d25e211fc2cb91790ba605d49fe86f3249261a428a45d3899e16048e7879123b505d6267811b08fe05d450387370b0a143a2cbc14713f216544f741478cbe03a43f0814712ba259c989891f0b2e2c6c5938a9b0eca19b22cbc0e90fc216542cb85d3149a158c65a8a2a8cbf2cf42ca8b1e82eb05d40dd81b50a2117ae4f989f913de197c4fa4175806259f46874147872e1d4208dc23101d21b74240807308fe009c135811b103e1d1422781470b16577c3e7820b33aa1c3438783c701d21f840ba8679139a1d444b3891f0ba2270a0a3c0e90dba08c408d881f04d617ac4de84e90dc6042424094c52bfe1bcc30c8c4b02ea19e40a387110e322caa33cc397071e2b8a0a3c23102ea03a43f081470ea227320a3c23108fa259c41681470ce301d4260417593ce27d44f289e107a22faa08dc23109d203a43f0810900e61344267848108fe11f43a183a90ce2200c2c081750efe1c34387872b02360de4bb393870d5226e4019801f004e00c44ea869b2ed5046e27499cf00e601d4135823101d21f8416294eb2f9a046c33c46a9962e27b456b8afd156603ac1f192e88d3716542af91ce8cf300cc00f8027006226cc4ea898f2ed626f41c785952c5505d6135826d088e05d41e383a914e1197e38880e90fc2197c4c089610e9a289431e89e3051627c232fc76501d21f8414789db0cda278432f93250d5e27b42ca87c68cdb1ad4b1246698066007c013803113665dac122898e821304244e8866901d220244ea46698212274407486d90fc219b421e86650c76120423e92f10eca19a4cea89c9138e269c43d86b527165892336c10907421994336863b090211f49788073026a1f8440e880913aa19e45998b39165a2b3c591962f12ba2184989887b1376260c554859514924c9458a46798c7619b43328109074204d440e880913aa1f843b2848108fa4bc40398033003e009c01889c9139a271c4d7976b086a58bc4ae8861262621ec3e5828f134e16544cc9325137919a6013921532b61b6c9e94661b32a0c5232fc2ab331917ae23f847d27b10426336863b02120a144d989d1135657e44e641098cca19b431d848108fa4bc408487e113a227244e689c71366268438883910d2617acaac874e86c3023cce742a181d21f84240847d06c20a841518659134e27244ea92010d5e584232cc48108fa0a8415189a70d9e2722322ca3507ae28c21cfc199073d18fe269933886cb0bcc1b245218a424f8231ac2311b0d182e29096f28bcb1134cf44239831208e22ebc03d2d9d0d8e3f283628b830b84c0945b183a617922d7c723188916b623f8ba08acb175c519456188f61a6a2abc4b328b114fe1cb8a808a434cfc274451d8a8e51c218ec03f06390a3e3f2828e8a0f107464c44f98746287a091c1231af5125638a8556885f1c943ad441b89e62fb21fac4432ff903a63c080e887db0624ada43e982a260321f2c03f30850f7690d93e6877719dc33c439f911645b21b2c03f30bd0d6601f983886ab01ac9e2433188f25782197c5d70fa103be01d80ee863b0bccc31431b89c214fa182c187279d0a0623d97e883670694712413593a203a605381b301d200cc00f8027006227343f7976a81d3139c08480e90502133c23f8027006211f409a83a119621bac6818473088210f452680c9030617044cd4135836604240748135133a26d452f89cd0e220e543278305263611c41cc898f0ea60c6c4af88a1079226ac4d08c930822039c4ca43058c9e4c6c238839907920c1495a8a8a860b4c6c1b5844333d10a7613d825989ce07fe4e389b5090626e20d9c1b30211063e0fd90da81d304240ff84cf074a0c7412c82610b0e0c1409a832f01d104d614089d481d311841e482610062096413184cf04b605f41d28743004e16b409a8383053a4b2c4d7950d0062007c08884cf02fa063c51889e3140a2ac40b280e91921063e1988031003e044405784cf02fa0d640c783650aca27ac51d8afd07120474649843306a90d96624816513310d661988a1513fa275c50b84330712047465983558e82484a182c2610062007c1318111015e133c12d817d0b86310c182432f8df21d7218ec1ff0ec213a216ac47f0e52145a141c28314020f74534428387de0f6c5044109821226ca0ffc1091366029c4e687ef050200cc00f802700625dac05387ef060a061411884cf0062096c131817d133227544c781ff05aa26ba0ffc11d08860cc43b483dd08660a0c0ff88bb0b160fa4bf096050d92272415389a6860b1d54130899485ab110c96542af8b5e08a2140c28113a22a440534281850206ce1d28033003e06ca140c7c3021200b405383ed04b22b5413d84e715ba120c5694109805a029c22881090f861f9c1f6841b09ce096413d8af91612120c59641098212274212cc01f08fe00c4443872932a609641cf8d42846719acadd4109814e120423e87f3021234741408233143634e4367999704f62c6c379877916324c745648a57055e0f441c682a30c8219ac57883f5110e27bc03c8c8d156a))) (q (ReplayFast.packedGroup 6 0x271c4e689ab12aa24c4b0c4145828a27520a3ca471399051627d8145028e270c0168121011e12040ba89cd072a096439686a70c3218ec3318655136a272424a82a312ba25944308885058612c403c8623131e1ad41d182630dd6269a12cc4fb028a051c4e18259005905d614e802c828f00b4053808f0fd2273413d842f0cd607fa0a2c813011d04d61628146824313ec4ce8121011e0fd44ea881325c204d4053802d139a07fc3f484e7138504864ce808f090211f403992f110264b844ff80a7139a05140908d22828b2754ba087e925ce0c244e141358cca1a9c3734121811e1cc43968033003e4b6c2098298811f04d4047801f004e048404a81450cd627320a2c135139a04840478033003e05d41da8296826b023c4ce8395051e05143a5813508a2207c32c808f063e269c69e8d47024201d40198031003e009cbb589d1257e3272147c74b026a26cc147863b0dbe0e4c09a428f811e04d43a5848108fa1b743188d47026a04841ca89d10e221f8403a8ae512ba2594989888505420b0a0a2c08f003e009c09084e70129048609a838b011e00cc00f802700621f844ce89d107a6269c69e89c9028a205c40188191a925dac4ea89b3138e0c841c6871913420a3c4c0892f12aa1abc16a83e707a204844ca42d5851e25fc4a488a10eca234c16a8994851f0a3c1cb89d285ab1e54907855b13720b5406f810d14e626aa0a2c08f133a27441e989a706c21f841c58033003e009c01889cd072a1c443a7895f12ce25a44a4891f254a0e4c4d98145132a0f9c507899908960f6cbb59349103e090c2b187950b9e1d8c2c587de87b70f9c3f087110e9e25a4952895f129211fc40389d50eca10c465696090f2a282c4dc819f131e1ec44a789aa828b023c4ce838b06c227441e989a7072626cc19089a10fc2273438883950e9e25749898027028a270c40389d50eca10c43e486af07b60f44090c9af10ae04821edc9c3100e27541e989a71a7a27243f08711072a1d3c4ae93130eca10c43e486b113a6061419089a112be252423b87950f2614d499b8935120a559c2b485ff280613ec4d584170dca139c0ff916a828b023c4ce838b06c227441e989a7072626cc19089a10fc2273438883950e9e257c4a485c32692207c1ed81af0b8626cc4e689af0ed210ac90792b9028a56344dc82310cd20dac32e43db87920f4495989ae87271f844e689d10e22023c4ce83950e9e25749898033003e009c0188809103a2754bb5828f13320b144dd89af072626841ed83ef07920fac4ca8cb5073226aa1edc7650e220e543a7895f12924ad49078879135626e450389948727007c1c943d38fc200cc00f802700620c7c4d98809103a20644ea976b139a10e41ca87110ea22574989828f12da0e5e162899886c30e2c240847d0c760d844e486dd0c610e4e1fd8857186d0e2e371813486c3023c4ce86411a2e35244e342c58b16165429889bc8507098c92142198082556a0c0c717023505d6393801f004e0254048866708e9051e2cc8998828b009c330410990024412047c08f13a103a6ba181e0811f0424240847d25e201cc074808f09ce205c2f085e70bb627344e489b5003e11f43218ed723b2465c8de91d1228a662c24784930b461484ccd40eba70e04c42de408f828e03a4371810902ea0a0c074814706c219a440483a1011e133c013803101d611b4220995b087a16f40c1899b133103ae0a383610cd203a423181090dc61b74047848108fa4bc440c880903020e2c03a865f07421f8403984cf0066007c0138031058a0e4c90a85eb072e10341fe82990c324a043788581022a53ac0ef81832f9a086407589d5137a1a6c4dc40eb963e2c3457f8ab501d605121cbc9c3048226521c9c0e908c60c4a1c5c809103201cc1d084d1099e0e2c236841107f616143bf82df0902007c23f803105120a14087851133261ce21c5c46305f906061d084cf003e009c05780e512e658ec23680c30b7a10fc21e86a903020a24142899b0cf2191451f8a4d0b2a45e21b0c08f01d21b7437181090576007c23e9145229244d489391472ef651ccb6d8fd8850703a43f0848108fa4bc44e489b3131e0e8440c880905a6197c4e689d505560e5c3a887650cda269a0bac147011e03a436e8109090211f497884510cd211f48a29149072644d20a3c4e902120d8208dc38b2d7e2892047c4e9021211f408d808f0981046e11880e90dba1b8c084848108fa4bc4267802702360e8440c880908ca11a432f8283018616f4cea86a9028e45e42cb8b17161a166451e41478212046c1d084cf01d2202414185bd0d521b7423280270186675413381750dc6206432f84690462120423e92f1028e0f4c33c828914e90f4e32f80e908d20e8411885970ba6281c1e9885b05f90f4e1e98a64828f007c16f82e307b6039440289e5028e2b1a141c11b074203a423481750302202426884cf0efe206436e86e30212120423e92f100e6007c23f8031196a02bc2c2828326ca1c34a838cca85070e840748469196a197c23282310a620bf414193d321c645e453a814713bd14c623f847d026214c20c0c4cf0062060c65a818082eb03a408d846908ca05d41e0466d92f619b2354c47f08fa14a20bac0e9023611a40ba880910321b8c084848108fa4bc400f847f0de61864354944f0da214a417e8b111626) (q (ReplayFast.packedGroup 6 0x1d2e17b98b28e7714ecc00473980365aea39bd66711c91a6e343869a8e5b1a14be3472b8f8a14a63408ecc89e713cc294472997a24972393c54b081d1c56095822c8e2720fc9298b068e234f8c85845918b2222c2387c1ad31711c362a694988df3214418099748dd707149d146d982fa006caca40db81b65662354c2e10d511b461ee890485af017c16b46b3a996535c46b46b18cbe212a354c1ed0766062cc6846a3836e53ea34dc551081d19e623885eb17dd19b617b970c8cd31544345840e8ccf0aec9f6466581624782112c38106f608949b3466182763ef232fc86d24a66342182c45506091976022809d2b4a49d403093a106264f4c1b582b1099e024232cc12d0305195622e972c8c8b1a3420746438f224de2320c78d183118f60de863181aa55ec21e46238b7a5f342dc4619827662da2fcd255060e648a2f8c3032b3d17ae22a94188ba717c4c1484728b9f11549cd45a38322436a2cbc4650ab1007e00f8d0a8aff007c3514569803e31722b1c01f18b514c600f8c948a2f007c607412b803e04aa26cc01f12f1134600f98c48267007c09944cf803e2db2264c01f2b71128e00f9778892b007c92c4493803e128a247c01f2495120600f993888ff007c710447d803e53ca23bc01f25ad11d600f934c88cb007c3b74463803e5802225c01f2c4d10f600f95468873007cad943bf803e0efa218c01f2529103e00f84d8881b007c9054287803e0a1a01ac01f006910260cb90da87fb113c2da817487eb15242a5970f2fad0fbe17083030d0253421f5c0251d210f9e7e2942e85af59d4a6d417186020ecc2a081fb2a12212c436925305ae05c21edc5030ad10b5e00782d687a7526ca3643cf8766033ca1643cb8efa0f121cbc4c927ad0e56aa988fe871706d4976436189b611ec19ac6810606600ca22433386660cd441043098a764d6a16ac1d72be202742a682a1803e0354025954b02fa55ec1168c47024a04bca8383bf021d0a3e3f387eb184503e62bd8579084d03ce07c800301e50a2e02f84df2a72000ca93426391aa1ed474a4259803e5604c9c892a83ff007c22698c482eb007ca0999b90fb5051e01f86370155051604f8314826b00e499996dc8243068c61a411b8f2a5a145394105a28e476c0fa906e814f5134862408f86da4f72045d14702764312019c53b291900c61b7837b08dd00b61768ffa804f1da42159318803f007c013808b02ea022c0198027006200b2045c28f003d00ce273801e806307fc1b08027014e022c047872d05a9009e00f8811011d007e09089b30066007c01380312ed6041404783090fea098a082c105011e05142bf89b9090211fc05387a50f32046c4d58385026a0f2c4d7833908124a5c386899913aa1d243a189bd11fa273209ac08f020a1e643d287ad02690516082808f099e26542c1872f0716029c3d68799023626ac1f0813580e6096208dc08f020a1e643d287ad0242120423f83370e1a0dbc608811b0cd204d42bf826d1ccd04d664181cd1ccd046e2678b2116490416047801f020a0394057841d099e00cc23f8027006211f4bb586ab19720b144e687e10ffa046c4d58135144a1dcc204895d0bf226642de928f13724b1c207411b820a023c00f80af01ca0b143fe89d5024226cc20e8cb9139a1f8435580330062009cbb58731164205143df898f13721d8c1ca8a84820b0a84053811b028e023c240847d10161ff41b0839725e20a2c090808f099e11fc09a840904d616f408291fd139a27544cc89b9079e26f209ac033003e009c018976b139a27544d7813513562dd4512428b8242023c590826b05161024019801f004e00c4bb589cd13aa26bc09a89c713921c4c31e8c58872f0e5c15080a7011e1204019801f07a61cc414a86a70dca18621e9c3972fa10f3e1c888fc872f023c0a3841d257905160868144872b10c44ae9313026a1f2a150c121072a26cc15089c2872b023c392838a858b1074964411b82360b141c5c30913850b1605382c5011e202c4e642c58236051c04782c5014e0e2c0398395030a1e04240847f0f561e6c72d8db91cf20b8c020976e872b046c16280a7071601cc047839513424af4047439585c636e47ea879707270bbc8a342c58e960b121c5c08f028e048433481051642270c4d987e1011e0e4411e89b913565aa44cc895f081222844d783cb1495046e0478725023627344e180a702421fd44d9411b828e046c04787311355046e04787a703ce1c944e680df0fc21c3c08d4361824226ca162c121011e345445e4147828e01cc0198031003e009cbb582c50612029c04784cf090211fc3cd8d2326ca275409a8ece861304844d9808f0fda0b5668a89d4858b04844d9808f0f4e1c9405382a18fea27320a3c08f099e00c4acc814684b300cc018801f004e5dac04784cf090211fc691870d13aa4d9409a9178828f09640a3429d8dca1b843de42598242023c019801f004e00c41349505135e26cc4ca976b079e1ffccf989b8828f3f144ca4121811e204c047807302421cbc69189d504b2023c05387e9028d096612c89c2851f023c23f86b284b3023c23f86b302410416082825884f7204c2384121824226e212cc72f028b11fc2bf851682430484047814504b20fd2131c72513990966357808f0eda1d1415d848108fe01cc362870d13921cb439287311a2e) (ReplayFast.packedGroup 6 0x22b211dc5030475218e0df8862946707142c24a3180c2030c111921527a663ac1894a2b8a823d72433c30110ce421a514d95525d5289e03c8b42944b154c2074a1585822852511c5350669287e180830320e128761818a0e943756340644a0f941e431a50bc3b319c1285601d88488db307142a686d887d3030c00b83e894235ef47b94a0985c21a045044a0f82764522506d305048d197e7de85031ffd18c68ea94dd218d0b762a681c10c6105a61d981ed0cbe212caed800b001205a416e4a0bab1a201a504c5412c8d07fe3a281fe8c8719ec3214a059f7a51e47e64a0183a65e523bec6810ef927fe1e597db2d9525d60c581ed2bb625d442549fd8f4a449a4fcc20b1cd927de22283c08c87063429d82e90c8527d6c0e84aa93e756340368d8f013e0c4c1b582b709562cfc268477d861651123bdc77b0ef9255620f839d04d90f061e0877b12a927c609d90b88fc70bcc93346438fc6190a31ec5530c7927be8b3839721e11f8e1d995ec872f0ba41cb477d8efa103a11dc0cf008614ec0c687e328ce525411d928a90c70d4443149edb2da0c1c49f889d27ed26ee0e98547267617649b287a08f2f0dfc3cb405b80b626ea4f5c04929d602424f4d3b11fe1279eaea956288c313b42c0444785e22052091c1230e7109962308423088e09924f2d2793009278e1728e8e93c3541c277811090232044b99405b908a016c41e49df88ae25ea4eec7892325276e3c5917493af5b9ca3349d583521e24a3483591086132cc3b47dd8c0a1f724e1c14d052521fe23384610705129e253816110fd16ee23489c2837306e4134412d8bbe151c1059653025a16ea4e8c6050431270e0a789c29367466c152c30709ca1a041718713054a212c4d949cd83d2660a4e4c9c919be45a24e4c1ad21dd271e25794cb295651824dac1c11369270e0e5826c8f4b04ec858405b9136252c911805a81b707142a695f50b0a1e9406d49bda24e597c87849bb85e257424dcc9b922cd1c5638a937693735b4441e93948173063c05c47158a9a028402781c12af61c524dad4552af65504116486790ce24d400596429367000492749afac9e242ca65437188f20dc4a3f49ab830e59da4d3c47906e2677a4d0c84b017920262718808933b06d4133499980da3944c0e97f525d5202601c880882371c7408d4995aad214ba4c7c2e32e89263659f93cd022d22be33b990c911b14d40d185c72db1158e62397ba8a17138c63a443b8a1a142c2b1405b85e219dc18384e50ce6223492791fb24aa4fe4bac86bb05465c0c02d843b115d0dc64298370930711541778b63127e22749d7498188ba25ee18182e30e264e42451c2e71145217e0c683db10be48ca4bcd84925565b224b9c0ab33ae20f24b4d9d731791f5e02096e28eef676c3eb8777081d12f625e99ac92cf0bb40ca80ab108a22442e049658a6a257623c833589c20cd227fc4ff01ed05fe0dc817e8b0f1604130858692ab216c90e80a1081d201604f829b00d20a1a1e9c18d07a51d4629d88048e2f64743a841418e2e0502469c2e5171511fe90488d282df11fc0b74259a59a096213dc41304f51cb6308872c87fb027421886dd0d920ff49e442d1809e0b424a8c2e514391e76039879c828305044ee4385870a290a4a7c47929250eee39f83ba899302842644949adbe5a0a498c12b045d24ae49581ad03323f2a3e6c73901fe1f322e9c3a10ba524be22693c892573f9c874819722e924a603080c332b6027c024836d0702049c0958279290d248639c967c805b00b41718fe68a272f042898bc2829b160466e898c810b05340429715244123f6be791268a9f153c66148d392a249c414948c1a7fe6264cb187f5184922f6103817c914b03fc00d9282910f12d4a7f4881851e0f8c8c0408f811e635a037c07100dd21fecaa8034851f5ecc147996517f521ee13399c304d91bf65d486fd174d113e227817490f30104679446b88d62df2187c21b061d17cec4c97b287c72f8c2f983d107c62f6a43bc5232e1d218e06a804f2b46045a037d7cd00de129a0b8c2e102e1216e3be83c0903b1fcc1e8918088b301b4b0989890d8e37f2056c04b037a02b21f9d37f022506ce3c681b308b207a4c7c83f2835f06bc0c148198a764d82407c1ab317120260298120900f2e440614805831a07b427185c7246a220443f886d24464832401c0470f291ffe1b5846c8ffb0c040fa97608fc7519c48583da8fbb140c40747d183521f423e7c3b30f9d1f6e027835103960524b3d47d18b8a14d46bf47cf85c20664b90950311811c360d68197205d0f7e31b83df203d06ee0dd870c8f970eccc6796908f93153424a42098092053c98381b528f6082462b47c78a7231aa1e9c4df00be0f4a3d3c5410f4d1efe2388b86831f07d40c747ab807e61723d3c3b32d211e8ea6c96f88717081c1c544ff89fe14144a9424b88ba172c125479fb2b257a486d43d383da0f4a37cc6f92e211e6617b87988f37117419394d304951e661a894288f2f0df41b5806501ba112a3cac0a101aa00d2248c5c709211e1e05391988f0713dc06e477f804605ea3bccfff1fe2140c7de4773832e3d723b7c26911f209b23b6c4d111fd1da61a881cb2cf91d8e0d1819b219d1d6ecca92148eab053c73d47538a1a55523a8cba31dde52e4a5e474f8d061d36050854d081d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1744b6938b0c4129c62ea9757038a036c28b420fb366083a31ed46f0c79216e18a8c3082fb06f406a817d10b638f2537c315169510a6171808685e710a405441a183420bcc536c78b269529a6272830b19020bac6394a65b1661d4c6c5435ba1e60d6c8484a6396a6139c5ac4a5faba6212caed4a5da67a21ea25ec049097a083a52dc4bf2f45083e25d806731925ca4b98820f012529660e78c6694af0c1c33b91fb0d325d64193960b262a274a06cc1c90bba082c2a981b701b266aa35dc6770d7525562338954854306f41504a558fb65c1205cc4e30171294e257946490bf14ec42f48a3832a228a528c4dd1c9506ce0d281b28543028415047cb85ce1f2a1f7c4dd07dd24a61ba89289257156c4954a4d8bba592a504c4ad2dd920460a781cd19fe28244084a4988ca1eda51ec1b504d1196610585530cb128decf384e88cb3594432c85bc9413178c2a393651479204699d88110dcd063e0f49377031d1ffe17980aa887f10fc3ff494d879208c40f68b85190a2f2230fd5ad109502eebab861f20ae41b482680bb1e8a22748379513038a5eb481a489d8cee0bbca2840bba0da013404e86af295249d405880bb05be408c837999b3349187ebab889d0c3e3e348bd88e7a8fe1154428889b2e7d062e22a81ed0316213a30fc89d2eae013430f894d038a5d54a8982df11cd2536bab894c91cf239c5c98f8e929b187c0448f732f5a3d72473c30711ce2e347b9461f9ef2459ca3f82c1060e115430f489daeae013404e86af2952081405880bb05be25348de889d22f525361838a39129a12bc8b988e7237d25369288a09237d239e17793f71d0e60f2427c84f27f122762fc91e0890b431488291991f1e12d4ab642499ffe018c7d78249113a121235ec6e12005121637086e31e5a400c804830728fe0b0422e861e84933ebc44e88e7090a1af4372894d00a609224a6cf351e623ce433b830730ca677a35ec89d0d7a3cb2242d6ed095a12e424286bd80a6401480194531fe112162728f351e663ca433b8485060e212c4a186bd27f21f0c0f4974c8e2b02842a687152f3e38b2242c60526522364242986a91cf227479587af1e5a40147fd8ff1060e495433b8371109a135c4738a4d2d7122767d78a490dc213945248a372e521b9430d900520120c1c33b86bb129a227417297a6946f29248028ffb060e19dc02f84d70f8628dc80087c5149f1b948044a37a00a5d3437281e9146e4022526c7c30a66146c2cd90010baa16e2525c5e12ea529267d780490d5e3fc452497290c361a04ab98fcd014202ea524d003148f3fecc749250948b0c1c92a9571333d290e3578145060e2a4a504c677287e49ac0009977126912162428781314926d63728f3882d3062c0b44659ab02196249bc54d13690ca62ea8900841f663c8ff40bbb1925ca425d81612dda124a031c20f2282018c107832920d20134ba180b1289e24dc7c4917723a643fc02980ba926f0134a27974309ca12fcb9a919322ee43fc8e7830708f22822194cfff041f018c1078fd9126e0ca228bc5d5282a145c4804937a0821b94cd997570dc2451c183893728fe212c994914b223a25161c9988e926f3dc47b4839308ae24dcc4743299fb241043578329128a3db489a9127060e12c45e5494586525bb493a9517040a061486d9135213630fc8a14329897e12b427386e50dc219ac7b69127228e452c18383290cee076c23880533195212689a882f8962449a107c82f041d1ebe7968ff109623fea107d3bd00c621247d786e1041e3cb402986e5049340148009009060e19dcc38420f9e5a014c16d86e50dc2083c3e18249200913c60e987b530d90b6e25c93be83775eacafb87af0a2a13c40dd40bb8cee139418582e907660b6c05d4849a7623ebcbcb93b11ff612fc37096ed0dca4ec4802900120120c1c33b9445128625144a6828111ce214cb5c859d2d11018e03188492281262e04981610819212603191d100c621244c58f89096a464a4c5c84900c63ffc35781c91316621c8c9484980c621247ff91d120d23e2451fd39f1725212603191d11092545c0e786af0392262c03191b900c6137430e925107de413a424cfff00c7018c7ec8849147e4514520cf6d096a449a51fd275040a436ca8b81db095a5bb482083072136450cb3c911c9093451451f8fd9109257c416f8a41207e3cfc01e989505f24112520c2df060e2e4c7b5939905f23dba424d0411eda0b0450a8849007a426251fd1451fb202c493a9345147e52a416f913524a251cc8224a3fa24a494481f4063a77a28fc0319002865300f4a3f884b11b229041b840638652018c1f5cff1096a3cb2031c4ad039a178cbcb928d029e29dc97b98e90132099c0318dc1088253aa194cfaf06523fc479682c1007a2122194c1cd0bc65e5c946814f14ee114413381e908823ebc0a7804709ca0c1c92893f92ec2371442882df11360ca415d940507d6521a520c5332b0928fe51f8a411e5a400c25a8ff09483400c7d78f2d142a3ef251fd0032f2e28fcc748ff0947f3ebcbcb92511ff5262e04e804500ce12ecc9b84a6878756041e1898a947b1b8c2f185472f8a4cec43d932d0f3928ee0588ffe841f17542a3974d0b72083c980938714023404aa249e993d2449a51cd1671d0243c251ac161100528ce2a68a32915b4eac8c042a7854e) (q (ReplayFast.packedGroup 6 0x2e3436d9002849b04ec0fa97752a62093216bc4b109be00f406796b503f60b5c42598c31065186625a8618820b1acc7bc86b31f1e1acc08286bf19ea3dea35fc6bf0d6604143fe8f890b523db44c197348ffb1afc35981050aa91afe35981051ef61afc3598f508d7f1acc08280430d7e3e247c585030dba3e4c3c48ca90db6621235fc05f0d7e1acc0828f8b0ffa3db49df89838db613023fed52910962144436889b2b063d7417283012f4e5d5c7c985e101b51ca6067818703da1ca235fcf2d0d671acc8cc81050d661ff408286b30d7e27a48c48ff1224e464c26f80452e3a64dc4f746bf8d7e1ff661d91888d7f46248588ff109be017ca8b86bf2326645c87881c31306459a35fd4a92a2e08c405a89b68d67041435986bf19ea42e235fc6b3020a1afc67a91bf226a0bc436d91bd2e26181425692fd277e46e235fc1050d661afc8df9347108a24f43fe49ffa372612c9be47fd8db6558c8de46bf99ea1ace08286b3218a1b6c86190b9095e12a2359c1050db61afc3fe91d323c246fc25786b28ffb04143fe86bf008652a4a8b86db13fe140c28886dd058a302c3c491c3183a47924ffc6db310e12a48e847fda00a1b6cc7484a920051bfe22e87fc8d7f1bfc35f8fbd2762426a35fc6ff016a08c44ff9517295208140ed908f15265dcc11386be93ff3ef437fc04313fe1bfc36d93b1228a451c60e913493ff02d411886ff2a2e52a44dbc20503b62a4c113899b0d7f08c436e97630d7d1bfe8028ffb00861b6c60e90028d7f17ac5c345a384be4d12174c19d0b45041617481050d7e3de2366cf670f163d6a35fcf8f30ae211449e8441aac61b6c7c6410585d204148589199007e5bac422889b0092263c15d9730820b0ba408297970a221afc862944d05c6110235fc0492e620aecbcb961d30ae0bc4422893d0d7e110428190c30c0a2542220c0492e6226dc5db827908811afeb0e956323a10416174961d0d7e451c8f090c5268e066c422884311364e4c082944d25fe52bc326898e820b12ec36e91e92dda451c05a91db020a3a5a35fc2e92c3a197e246985705e2211449e889b0602558c8a286dd2f4e61ea28cd857108a24f463a956309c64762174c51905d2156c7c78f2d013a01342d48f6d289e5d0c7ae86dd1ee61ef44ff86fe8b53057c36e8f9285d314647c48f2d009a4db428c8f2d06023e3cbab8f73013a02d47b6845505d2118c53886cd129a3d72174cf6d08aa0ba47c584e30ff9146628c855b0b52197c7f845a98ab616a432f90048b53156cb0e85a90cbf097c54a45a98ab6400c7de865f153114662d485191fe22a6c8c945a9a3a62a6c802451980565874540402bae5258742d48fff2f2e1b742a385d520121b1435f96cb00561462540ca8104be5e5c7ff4a81a68a400c800860515012a6e12f8a8a9217242cac84a998c0a010c24588df127a558a540c4e310cd29360e6854d01aa636ca8544bd949a12f21fac5e30f6a0bdc21281d3304a61b46b883f494ef053c52d44ef8e5e13ba4bec54714ea10c4b69476985821da212fc0452a2e2a0412f964a87975f6c1e5840e91170c04a81476985ca1da20b2c88b24460c0497d81652d1d087e1d9821e92db1bdcc39493183d2228a44bc2e52e9121ee33d82eb26a91da618088968eab00f4029807f106a20fca7a44938bc60b74a5c896c888312ecb9a849284cb053c02781cb0fb60d443b499470226336c0118c690e5e09944f54019829e178c0e6928d04ce1b74220801905fa329c43d4019839a29dc0a7804f31a60d443b48755003200bc49884630d1226ea490c03d03960d444be892109f604dca5a4a97973635e244bc325112e225444c9253244620dc913967e952b16a425d86209527175404e84810a8e545c9a281db15231b742188a730b72340427695449517545c0eb93448a334b4c28c422d845a0b72542c45515092a1e25d81610925165e2cb840e89276324249972884c71534050840f0ea6098a542c30112991efe5c785e10bd61efa540c4bb2945241e04e81d70a2d16a604e964b2e5263242d486bf2d951d1e91595bb022919a60f18fc516dd18be4f182fd0c5e1b742f5462f8dba62c2292c2eb05de3c9a252c30103ea138c29a80bd2916212a10fc3012b824bea0a5c18d31e6241c1254071897601c425298c901aa06fcae2963d029614941c1821f17c9187e30f80bc8aab1b6c26096ec8a4b011cb9498c90e8e18bc292852b07061554abd4403808e5ca4c6487470c5a07641a8898d00e60ef2116c54d323a08b4201866894ff225c192414b808e052caa095071af929ee1fd8c3894f30bf44f18bb28d9b17542a386cd263e5d3253ad41533820ca2539c5d50a8e4f6cba646f985ca1be22b7d9bd0a2910f622e87890add100e2ea9364877b07645d187a1065108b6050854d038203549bb8e2d2af610f411683bd2f5e0e0463d896d02263a542f084028cd317540508668946b4d3cac8498b92764984c7943d387660f4a334c66912db15340508c7b33011aee23186bf2e5118f606582d08c4313a436e85e885434ab405441f3aa2e012c04e99b30976019c4c5417d8976019c51a40ad815a06f493a946f2a2e18f406a81bd00960a844f096c12f5e05f202ec677060e139422a82ef0bf24fdcbb08897112a07d40f993292446244434c988f2ace493c35d91fb0c06) (ReplayFast.packedGroup 6 0xde01586db0a3100ae00c80b700560724c5f8036805700ac04380b712161b6c93a81050242057e2618f6c82430b94180867b03da04845c6968f23a2212c29d818d2b5904862d48f88820b3d745c691028173132405b4087805600de3598f2c805700640198fd90032587480186052ac612a443389511276138c3278941200200ac3fd883880672a2c54a401980321da48c48c3b010d006600c80b90459006600c80b91ef62e3436d91bc8033021c019868f008200dc05b81c9016a02e487e830123da45cc00c8264817333d4043c0b70066072444780b70066072401b8fcd010e3ffc29d8ffb00be137ca464087806602dc0e48ff11ff6017c23c80371f9a37246e694bf0cf656fc42595bd07664ca48008fe9077a558c3129002806f02dc0198105006e51e48dd84e323120104b7c830105c620f404392231ef6273405e4037816e00cc05c8121020a03540da80a102be4664341840f0f4600dc01c89e1029e3de20afccf5020904862f199150926293476d4105816e00cc0e4888f017302dc01994790172041428591ba820b137c63a80b9816e00cc0e48dcd1b92124c7ff8ffb00be51e44d19000806700cc05c8105024208b40b8805f09be02dc0af919921e207b414595db2326212c348886d24a6228c8b3415f8082549c1e94121820a00cc61d9189226a43f4b648845107a224411c82eb2b39041605c8033091e04148cc8cf5237d0416019815f187644d205cc0b902e202e40198121020a02d44cd925d109620fc3b496c907a71b5c8824121817200cc05b80b502ce0484116c6d7237d04863b480410dae017c26f91db0242474a0b3c0a1045a1534341840e817300cc1e98167224e450c89a805f2fb2489405c4167816a0f4c4cd803302ce0416082918882cf137c92e884b107e615c0b390f087a700cc0af850b22850cbe36d914482bf02dc34780b5045a00cc61d89fe806700cc0af81718dae451a0afc171016e49d40af8033016e553c19791b921fa45cc0f6818d0c310cbe36b910523a60f4c8be41718066223a0afc03302e202dc24784c9200900ce05b8171065e132493a815f226a450486d84df00be00ca0afc32f016e49d437c91b902be4df237cc0b709be017caa786dd0bd61be2197cfd9065e3ffc0af88398dba4022197cffb00be137c7ec868f02e202dc05a822d1f9a497c42882e5060225d444d97a71fd24024197851c82e325c441c80b7016a225c8a39143015a51bc86d81712239225e44b80b72a9e5d2c4be9173237646e43a890fc92fb02d44cd80b72a9e4974425886d24a625f48bc86a9220125f605b954f0162474c8be8491220925c641c888f8dae401241cc88f112e20e48dd9135094a46e241cc05f111e225c05b89711072268c8a0497180be137c8e795bf291a0ebc299853b2a96440241cc05f09be225ca94884b121620e425290fe92175d2c05b485390a617b244bd275016d223e8008fd9111e12947ff488fa0023fec02f8fd92a52212c271868f016e02d41168fcd10731504a4547fd896a33323b4c6d723311d56a0091808e0b1e2486c94968db30b043aa46b1a38a12d47be44098346102230cc30105c20ecc44786b1017917b623c9474816f1b5c05b44858bda5dc2082d1bb245a43f205bc0b7233202dc85880b7020a12149da884511361b6c8cb82c1131d12160828485016e1864b9a86db095a1da48cb4619820a00ec24280b700a6449c7f887a50c32464c0cf86db232e0b0403d88392726655c0fd4619813a041405b8a712eae43c44b89166890b1b6c05b8105232a138c8cb8053049b0b0444b41fb8dba467205bc0b7218a1b6c0fd80b7020a00f4029824d0bba478425a8485200a53748e9854705826134cd44485820a1b6c05b81fb049a478425a85dd007a014c04e82c100fe20d446c94cb12fa474a126c6db016e0414029824d228e1ff48f0424d8db607ec05b810500ea40148a391e1013a121425a957f14e2474a0fdc0b7218a1b6c05b8105049a07ec80291db29f2478488284b529ba474c2f195f709f6333a1c2c2c1199e265c27d95f70c6d07ee8ed803d09c6478425a82c12cfe5a9c41a81e903f6236488294cb0db2474a126c03d228e476c30c91e0816f02dc08286db171a430a06cc90b090d02de12681050db603643828983007a014c05b91d10a0620cc35f40b7add620f4911884511220bc47688ed506024becace80b7075e27e431b838522051c1608280d90db609345c68053228a50d40cd9347095a210cb76926123a21b74281959123c9036636d824d020a01d438289b7171a140c801973501b21b74256910323ca532c29d81930f1259324dbcb8d0bba400c8e8809d12fb07444be47058db6041403a8159136e156c28185110e0a12d4abf84c28e0b1c148a249b78db6093408289b724de12d4470883b2a36130a4dbc105200647448a2809d2eae29c48bd89712205260ec2d926e90670bc44ea424d849a041436d8b8d23b110f62e5843c89ff12d4ac5424d849a041402986db13460eda261cb8d22890ede5c691d0849b0414419824c870b0bc4b75884511360a7c0fb81f9019e210442c883d243622441808c75098621ec1399759064e0edc1c284ff104d20ce5c6850b0db647623fec4b5286909360828b8d049a1b6c861424d820a2e3435986db277a47645c69145049a1afe36e91e48d67))) (q (ReplayFast.packedGroup 6 0x148c231868d0de6119467440978032025c099c1451035025e14f9729097605840248067027e037c09985f7320a47fc1b584cf012d04ce14f98c9097605840248067006a13d406f814502c2206c0998cd3094d0516024829f2e5212ec033813f01be028c05a86af070a066c2208315091e64ec65f86e1028a025c32b91ff05962a1c8cb86f50ebe290c55186491389051614f86af01be04fc22086e101460e140cd848f32761abc02480b5232a2a1c2b181f50289123eb9484bb0dc202d435783150092019c2239979094e00841838a0303be077417b874b2e2a530a223c685320a47fcc638096888364ec02d40f38a06519c9af80f2828b05141838a2e870b04fc1c2993b224d0ede01f81a929a90e1609f914886630b7c167989d245d0a7e14f803f0f450a7e14f813f226907ee18581fa853f00640cd82a529924702145c4b52a3508ae9a3883d2446677a09ec483096e03c407b88eb027a08aa0fdc4e52aca4da20fcc7c518f107de4569178834f12c4cf1413f83f6014c01f81a7027e00640fb8c4d23a907de09f8a6903f658dc41e9223027e00640d381f723d61b9420241f78d1e20cc281805a827f069c0fb81fb00a604fc8e986d723aa07e48e7947f10a2252c37191d70efa47520fcc0a10bba154c1058a252bc616f20fbc28b03f658dc41e922303ee476c36b843683ef07ecb1b883d2446138cc94413f876e18dc0d381fb00a608c401f801900b611e4b188331108a20f442088431136488c90d885924c251fc8f383851dc2475488382f10b16140c06793a7301620cc078882103f207dc2e8813f053e4f9202dc0192332016c8cd43b7876e20f491181a703f61b5c3708405a8fe47548cd8cd123c50ede31b81a72c6e58c48c941a7834e4efa145d735034f0a2c0d38019233229a48cd4385a3ba53e4883428b834e12b40fd83b70bc60a2c1c281fa851700ac14584050972479c61d91c0880b00ac8f1428b895a0a2a1dbc4ad29ba00ac8ea828b89ca0c1c1db41a78d1e12b40fd80df051600648cd863107ea45fc0d396b3132e4bfca8e883d05820af4282923d23c6539c25c96652381100e36b91e2876f00fc9b48b1d109620fc46c98c12c610a2e25686e103f664ec50a919683f707ec20183b7051612b425f84bb231249448cb428b88060a2c3719735076e1b5c0fd86e1123246548ce9197060e1f142028441180e30943248c1e88835f844ec92c517922f5c3f88bd4880b1b8c37089192e6a1b5c353840517ae2f645ea87f12fc22f22202c6d7016a0c521dbc28b0dae0eda201c28b054a0f6e36b8f9087a757fc40f428b80320a2c1dbc1fb23350a2e0fd919903f6016e7528ea100b5093600c919a849700647c8422daf6212bc39b41fbb27607ea112c4af0fa107ee01581fb1f2200ac8ea979719ea47020fdc02b035253742569637108649840fd97350dc647748f585350b8a0f6a0fdd5110a0600ac8f388330c0a47ac37291e2838706b455041b3864e274ca204171880a43740ef4165860624f444d88912ace0c9492385ff18c1052e04f876c800b0b040a580051111052e18182c1064a222444c800b2661048641b88592b0d0416cb68e872f79004e171803909c214d4a7b96f90026533205cc45d08aa1e4a05bd1cf2eea4502043c68f195e63c48eb407189c61bfa01bc67b2bf500ce0e1951680331b5c0159199016e00cc0e48ff100321b6c8cb98bf1ef20b94b774033805646640198ff10056449c178803721e226f4422883d1122048201bc02b016e449c05a81672326612c0fd4033806600ac8939199016e49d48c980b921e207b40a581fa806700ac8939199016e02d48ca84e303ea00cc7f880371ef220241a991930312059c87840378056449c8cc80331fe2465400c80b7016a12ecc64851b11d2464c0b390f1080626e2019c02b232a138c00c80331ef2014c36d824d232d00ae36b8019005602dc01b98bf039240147c786db23c212d436c40378dae00dc0388105008200ac8a38f8f23a657a442088370db6478425a816480e31b5c0158105006e01048a391d3034657a4421939300e244140f6824b02e101c601b802b228e010408291d32bd2210c9c98845118a02dc00c8087016a03542a9807122fa0b8c0d981718dba47a2082c087006e00ac2ea85470db60414b7684ad309a20d436b816580823e3c8f082c12cfd041605a80b702ce00642a382250baa1b6c051804731925ca435d86dd0dae148c3168029004201cc36291e9228e18bc3d0874725a62b82043c0370056021c08286d7228e3e3c8ed880923a5041601b802b016e02d40b386d7228e476c9169104810f1b5c00c802b3192146c25d8037016e02d48a391db245a23a4882816723a500de36b80b7010e00ac36d888f006e451c7c791e1007a0b0425a967f106a553c264886d24a645f43549104810f1b6c01580370dae451c7c791db23c200f416084b519e100de00c8033111d00ae00c80b7010e62fc01586db006e51e408280412dd620f4422893d05e2110433d956302ca222c7698ed722f60a2c116948f0dba05c2145d793077a13ec344862d2f8e17fc223422d876e3e220b8d1e5171a3e4a043c087005600dc36d80412dd620f49118845112224f417880b708820c04ab192fb2b3a130cb4783af047207a47349102824308e4ace4087803201d401586db0cbd) (q (ReplayFast.packedGroup 6 0x252c9cf8a5682bf057cc9b80971f150036cb68935122247ec911947f127649843c883070cee139403380f300be01349d1944f030a00341cb815fa2063d7416c910081e7449c12584e500be451403380f31eda51fc1b8884b0a764ca486d996d2d9a4472079c04d0ab6545c25f82cf14b65d0c0c2921f026e4474be583972f7e436c49c974b10b2236c079909a80bf08b40af805f148a092a02fc05f09be019c145824d28ae12b425997351ef24654a8b8185039e0a048b3428b80ce072402f84df003212bc05e822b0516545cc9b81cf220e20048bf428b80322e347c840bd895e02f4bd8415f845a0064033815f03920a2c8e090b9231219dc30289d7290a1e4416f83af22e50a2e03381c904be0a2c5c68a3f04990ebe0e780b2851700640338f911ef23d4433b8605273e52120afc22d0c76019c89a912705164d140af428b845a006431d806703e6057a116c067016208b400c91e6845b019c145805f0662451c0e490c5045a4662145c33105150e160f985a2866302c4033428b80ce46fc8a3825f1f1e02248cc42818c3a14d433b87912fd60a0448288e5128615ac35b849a83f71714320409b88f211ec892406780b6026c7ec81fb2002019c252900483f7016c0fd8ff0847314ecabc98f283f7016c0fd8fbd01363f6403390050ab608e40d2818d1fd23f342a987bb31520ebc0f488632b863cb211cc05b03f63ef404d8fd900ce006480384e5200a19dc05a830713da05147f48fcd037e520a0fdc47900b6026c7ec80670032401c27290050cee067c0fd9003047222c448293b7149d08e629c853700b607ec801809b1fb2019c00c9007200a19dc281819f1b8e372c37290090f12275c304860312a6257cac8890d122e1fecc16843c83f7016c04d8fd900ce006480384e5200a1814a3388df11ae23844a5923d107633241458ffb1e5a12ecb93861b2cc5026e02d809b200608e47f880670032401c8028677171a3cb41988fbd140a62fc29d81fb1ff50cc602d8067200a3fc404d90030c0a0064803850328ce1a541c28fe8813708e42ee805b1fe2019c00c9007200a19dc1988f2d06e2026c299853b0f861b3c7e64405aaee51fa198c23905b31774152c4bf09d108e602d8ff108f2019c00c9007200a19dc8009463126a08e480182a51e5a12fc372900931de0cc4c3e42a580b640040338019200e40147f8853506e108e602d80670032401c802867709ca3fc423c853511da2394a3188d724de18146648f2d28ce3fecc5f8fbc80cf1b5c02d86bd00b608e431d8ff1148e016c11c82d91e5a0a9480080490d0218ec18384e509765c9c03384bd1fb205147e680a1144a05f422342d980b602247f842a580b614d411c82a520061b7c7f8895d20110a9602d82d9054a08e47f8838580b6156c0448f2d097a09947fd89c71f790b6602d82d926410d4e30e83ee85b30a9429a823900b61f142e28fe90f1a1fdc4c38985271e488c47a947f2cae3cb47e6880f0ace5e6c7de42a584720a9402d8ff0854b139402d8fd933be1a04429423980b6401a0fdc47b09ca23bc66441c38cee51120dbc53508f219dc0db41118222044c0699866817f1a0452f400da446139429a93370ad600342cc80be836f55e4b2741a7a4324fe20a2c145001a0044a9c41338e0204ca0b0c4b1091105160f695d31341050e09d85031861034618082e108aa48c205ec55d11c9026e029830709ad025e0db96550d45016e152805a80e302a4908966c80b7006404d91c100b602f404b807123c61b8425c91e70dca5bb48f5984b23a901c612680710582014c02d80bd012e12d4a5b899709f606140d1941523a9026e126805b00e200e4a9384b1017a025c0d384df08f63b7440d91d5220e596c0d18a25108e547497f809b132e19d447b84fd0a021f1a038c0bd1f21016e05e8f91049a02f404b805b1dbe431c771881b229203448ea8547039a118cbc9986d0ea61e04038895923cd034605e809700b6431c8a49479220e065c06891e70dc21ff48f140d1817a025c02d90c7229251e4883803932b2210c9308845127a14ec0cb82f1171a478c068870502c1034617880bd012e016c863914928f2441c01c9959108220dc41e921b108a24f441f853b032e3b840298edd0b1605144cb951d00fa131415d82bf0bfe03440a1948f124221a48bf89230ba2070a05ec2a506a607ec020802b05c65be467a8301108a20f48e088912446019cc5f98c92292572c11c91dd05b2149c29184c50cea334c05e81ed220d0d4e0fd802b00b664ec863423984de08e44019106853f1b5c863424b80324522115c019218d07ee00c89b2828b00e4029805b106a212cb16413f8a6a5e7204bc2a5049600648ee84e300e30c04214405b80320e140cd805b09c607d41a9805b00320e14038822b1f21016e00c807100b60a947c8405b80320e1402d8097268e4894202409780b6014c00c8385012e50d425684b52dda476204bc019012e466a02dc6e1053e12e400c83850276051441e8841244620dca8d805b2dda10da02dc05b027e01c406f8159003214445aa85030906029c33991d4828b00649a38384812f00640fd838480e30a7c0a280972c3a1b841c2807123ce4754c2581618dca47aa099c4650d1901c606f829f012e5ca4313961d0dc204cc0b086e5070a05148f391eb23ba0bc40384161b192) (ReplayFast.packedGroup 6 0x1e0a042c00d20ea003435786e320ee0c5404282f705f2413c4ef8fb0810b0c0c5d64067801a019c370907480cf60fc7c4405d801a41a202dc4b9303d014e02d805d05be49f4029405d80ba0c8403382df0d5e52a41718dcf1ba24e84370900d0092148425d8ffd305618746388ba480cf003416f806680b7003416f8f8900b6019ea5482e31f61016e02d805d85c60b7ca5483f880b70b8c3578c7105be018435794a90dc24e846e78dd132b6403402480912e623ff4c15861d17f202141d186e307e1014e1718f2e8033019c207400d8492003402d830b01a200648ea805d22ee02d47c4805328fe213441b954f27a25b3485f818521fe00ec09d951b03da55bc03d884f2326120c1908404816b003402d805d058e45da02ec05b0616034400c800d23aa0c1c27280b7239e092417785f927ee08b48dc889503d207b491190ff26d257bc2d18f8880b702d4006805b01b6018c11882492eae07cc05b80d10d1e0174a548205151612fcbd182df01e65bb409b818b22f1017612480db016a003402d80632eae05a418380d1013a02dc347805d28fe214444d93f722f229c40c7405d8492036c0f9863b001a02d402d975700c603447b9805d1ef1063e05a800d00b6036c031823102d20564124975705020c1c06881f30c76006418a8a3900ba3dcc09d8b4a82d3092406d80b5001a016c031830701a207cc31d9757016e1a3c16e8a3900ba45e4372890681b7006412493bd22925d5c8bf8455016a0c0418a80db129a441a06dc0b501a2006418a830101b63e4412493bd22925d5c8bf8455016e47742ea809d0d1e071416e8a330a2e204c0ac8a0f185d036e068801904925d5c8bf82ef277a452405b91dd013a151c20786750baa592c10291c1220e137c0b440b781a2006406d82490392162c05a80b705aa083c883818f03ea014cbab821f22fd083e06d8249016e57c416f81c90b1602d416a818f03ea138c068800d00b6018c116975722ce097c87540b781b609240e481f50b16034400c800d23aa450405b830710a2226caa793f722ed07d606d82490096162c0688019001a07240fa9517041e075c0ea91b923aa45042fc917683eb092406d858b01a2006400680b51f123de47c8833105aa28ac4d340db84920a2c0fa85e10456292c06d422b851607d4124822b0dca07ca115c1f50492034400c9107045647042d186e51f2209345c691e284571504145824904560064394824b2762093416b8f9083eb003402d80b5075e07d403143af875e092c0fac28b04925d5c2f581f5294e03421d7c249277a0a2a1b8d78b24f2121a198c019001a016c05a80631f210a2e145830b8032003402d80b500c64752145c019001a4754124822b01a20034cef830710a20a2c44d90ff27ee5b348bb42c784920bd4a54422d88aa08b2145c0cf1355092600c800d00b602d412490068457003485f805b1f7a08ac9de97570503034485881f3213642ac31d805c84bf15041b8422d860e5d820a2ca5d04cd03460a280b101a107ce006805b016a069e05d806281a3051400680d11f1e474c9de9757228e45f400c88e723cd03460688145034e4ef454591be834f00348e940d1828a00348e993bd2eae451c068917c828b016c802800d00b602d412481438dae401a078c7070dea184462f40bf94921194c6c4089827603c2033c63f011e16e2015c68f0462156c3de84710bd6507c3aa400d801a019c01580bf2a9e050c0d3814521e23d74875808913da440c3709104828b00340d3830709ca1a040a241a780ce02fcaa780190056003404e80b5220e45fc3a891dd034e0be434d83c5062a0b841808a16834f006400680670056441c05f954f22fe07b40a18f9100a6087c8f3414380ce02fcaa780190056003405a83150286441c542917e8287019c05f954f01620064a8b818529520b7c0f9802b001a1394340830b01e614ec0f6861e81e743c487590fd220a51cc02e40bf8056003411880670ab602fc0749516817f156c28880190056003411880b502b203cc05f90f1211e3d74163813b060e216a05fc0f3001a07b405f8009034e59aa05fc00d01e61394a9c8011017d03ce00c802b001a09348638f9119b2441a075c7030aa2023c07585b8811f15443ba840e80bf1c1c34685ac8057003403396cd00be00ac11880b50032459c1268315197e11544f68bc92332023c17c8b4b29521e947bc40ada18604ec7c6405fae96019a015c0672d9a5d2c02f80b500560c54006855b0a220c045e687870a06431c08290aa80bf02d403396cd001a08c4056855b0a22019c17c94a9016a00ac18a830100be3dcc7a882e10a06339202fc301001a08c403382f9295205642ad8511016a00ac18a814321560b8437090c71726430a006c05f001a03cc8a381cf8dc24512079c067001a0cc4079910502bf0134a2740f3801a03cc198919908f2019c0e4855b0f0e431428884e50d5e02d429d8193019e0c2c9778a5922f903ce006805f01e6100c8f040f38db6019c00680b123cd003602f801901e600348f180672e86019c0e4822b003245fc3c8855b049a1444281829d18150036033974301e600340af81cf09ca017c033855b1ee645eca54825f0dca0b7c8b980871585073e183867709ca006405a947f109623b418a89a482bf003403380f300be14ec29a815f28fe212c42893291136)))) (q (q (ReplayFast.packedGroup 6 0x62449aa45df86f21f622e6d6ed0dce12e453944619a021182109c2131291126623c884111b620f401c84dd30a2522201bc789006d0a9e39f82a68427177cb6f822127125d9cbe9821333ee173418942a3807a12c4412849928724fbc2438489054666d22efd5df0bbe084c2df87d30b9a5ce4be945cd8dba252203ec03926d62114420889b106e0c9c9ef807c86c7157c2ca836312361732385c4b523391c06934914a8dff58c4a1094228df3013436fc09f13311b662699641040e008c9e48183088a6372367c6dd047a178427442af80da2624b63995b02620aba362c03f12cd160604f879d0b011af625684d68d6f119c0e5937f0d46179c13646b3873e2302354c45d0462027c1788bf5177611c46818ca308260e0c0ba83a502511a8e23381cb26fe0d2cc4b826d022605e492492152d4a233234ac09f08c61b0cb0985548d230b9433d898b291d19ce17885c72eba27044574449a1ba08746528449279267dc18946678dca0f4a32fc37d00d21d6a32bd0dd2b023292247c0b1091d18e60e383c08b63087486e997313ee4f222b6c2eb26a24a42033c067001632da271c7d9044624ba26bcc1b09ce301a267d26b24225be2253c013049111f625894dc88d30ecc2d443d383a6178c3738c510b625734234854b09d20e7c1e98268878b67dc9e497f104d10e7e0e9876104da48acbb4969c870b01d40ac4173ab1a0304403875b02e60ac401a4357889a05d2182ca0b24290bd603689f485ab1d6c03482290c7108f60298f98847704ec18241d7896a0b1a04ec09d013e120a0d3c52104761572082c44729960a0206cc55b0146069a05dc10503ae018c05d83c92d9a4f44aa78185047a036416a847b09c60dcc09d853b0f12172c22e92a885ab10dc09d8503087a021206cc67706ae135c16a824b08f2010c11d80cf0a0663cc11c86050c12036448484dd10b204f211ec0bb04920e042b1803d27a20614aa782f5009a075c03186af013a14ec1c2823b10be140ca95957d2b1617fc302885d10aa2164256889b24362424a50856d0dca08f434982f90656199c2534385aa9e10da082c1d700c604141f841d7894a057c0eb4301adf6126a0ebd74307e2018ccb68935073e158a0dbcc4f24dd018e051806300ba5d5c1f893a3038a5eb42b140bba9520b7c03a86770176014c0eb81b70702521421b41b783ae01d405d80530d5e0e140db84ad097e5d0c1e2830111a60a021e2c605088e60441e241d780ea02ec02995170d5e0e140ea81bd0702130c1f8856308f21374bf141b780ea02ec0299517030a52a416f81b72e6a13a42ed84a5070210dc042850308f906de0eb80750176014c3578385008a12941c084c3086e036cb8e84dd036e0fc20ebc5ff0d5e0e14022809d0462133c16383810986159c46940bbaa2e1abc1c280a30ab6075c0e28063017612fcb76864e899f12fc1678a5b245e487c267839d2a69193e33b8381098610dc06d856308f21374745464585ca0012320d5bb1426551220ac583082a1602317c2ef0f16115c463988e80230044bf7462d8c0a2794937462580ba120c1c09511086d187e487892488fb28d4c3e40f181e229945d1861708f910fe21f97f08c33027c23145f985c600122d6c2e502c916a633d8b630a76224a263c011098e05aa006c00d0e190f7e00683de8b3300345d54567801a666a2b1c00d20691576006903a8a9f00347a54201801a080229cc00d20b9149e00690448a4300348164519801a40a2285c00d20351416006901c89ef003480f44f5801a414a272c00d205d138e006903089bf003481c44d7801a3cf2264c00d2065131600690368987003483144bd801a3d1a25bc00d1e8112a60069046894b0034820449b801a40fa247c00d1e45120e0068fae88f700348104447801a409a220c00d205510de00690228853003483d4405801a42121fcc00d20e10fc6006904c87df003482543c5801a41421d7c00d20910e56006903c8703003482b4373801a41821abc00d1e850cc600690648617003483c4307801a3d22180c00d20a90be6006906685af003484042d5801a3cea163c00d20d90ace006907c8517003483f4281801a416a12fc00d208509360069082849700347a64249801a3d12116c00d1bdd08ae0068df0843f00346f6420f801a37aa0fad1ed29a6228a0f9c6f70e720d5c06e41ed87020df41bc836d2b1a0e520c7c2fd1955062e3e284e10b92244a0bcc023002e043a0b4c4fd0a0220c20adc9fb03d6545207ec87110de2244421870b2c7103ce26d95a8811300ec04440db801a41aa038c2f100e102de006906e810b0034839406785c62de452840539f12019c029805d00c2027c024868f0d5e4e84c1f995b05fe31c4ac68313012a0244b98837f06d60ac4256844b010a128c07d8297015e17fc05b896b2342234c8c540b79fe602d69cc900c810b027c030995b27420dfc1b5844b18e202440ad963f0f2e1c0c38384f70c89019e7c4805300ce021405a93a105fe3bdc8d191ef1dea1abc0248521095a12ec8e3982b0c3a2efc30e83ef11f645f491482f5201d02d604280610d5e4e84638995b2b1a0c4c9d082b705620dcc1bf806132b64dd404f804913d61cb401a80b505ee02dc068c6a1081d02de4f5817909ee048c06e854f280a5f2205ac04906e60dfc14882b30d3a1cd407e840f29d2) (q (ReplayFast.packedGroup 6 0x20f4137946932ce3d6227bc2f70dc63de416c85650dae1ab411e868709ee1b642b58f391f5a01042ae456d85c625ca2b5c56b047915963718f7905b21b5c11e85651e6e259479c45658dc61b5c7bc823d09ee1a741ee80730c2e18442b2856b92ca3e422b2c0411b5e3eb4a74855d85c6675c3b994c689ef092c4b2854e8887025c7c5413f89c204fa219d6811ef10f7e232925a87bb027c20743d79eb226047ab43c388ba3e4a1dbc3c1043611149e443af8f6a1b8c04f80970bc6074c3bb86e1327e56ec2354359808202ac8f68845107a0bfc448921b12624f220d2cf891f1e06947b9434787663a6a16cc0a30321084e7288a2905e906467bc8f2d032202c47c741918492084c7c492751ea2010cba18f732a923d740c882ef0cf60ecc74d8f930dca3e3436784ad287d084e0d297431ee506960d28f2d035a1e442b641a58f220694486893d2f7d069612481a50b8613a42568791013e0bbc16c97bf126a0f747ae8a25301e3e2ca1d8f6c834b092439d82131eba0694c078f6c85b319d48c1893911b63de417794cb27463d440c2974b08d23d72109c2490f221cec2b58f5d0a6a16c47c5420b85c60c0c2e6417f823a027c31d809702fe01b405882b31eda082c51298fd05fe1b2cca684ad012e0b64171821285b3238c0028fe28417025c1598a4104150ace25d94c0841702c404b8f6d04164d0417f821305c6238a109c0971fb1082e0f4809721b6082c2048fd884170b0404b88191fb105fe04b9134823b02c42418097094a0fe437194090109033e0588483070212d42fc83f8812f0d1c04b86d70426033c124821307f2084c04b82010426025c058848301a312d42fc40cf819e034410980970bba156cb2586e30dae196421b80850ac6099450f87cf07e1033e10980970162120c2ee80d130a613a204bc213019e51e404b8483023a0f0c0bf838105e2034410983d70a064bf44198605051505fe0679357023a084c04b848328f203441e182f1086e0fe41c082c703524c0a08ec213019e025c24180b7019e084c1c09479042604740bf843701a2084c2818833010905fe109935707f1047602082f101a21abc33b96ff0dca17742a9820b0b7a51e406882132b0205fc675835909ed033e1098563023a084c1c08213019e072424183c3276a210446d8845127a49bc16382130392120c17880d10db60fe4c3e81938dca021208ec213019e072424183c305e203440cb853b07020104055883d1082236c12482130702072424198bf09865facbe083f9020b1b6c16340cf842602dc068853b042608c42c582d907ae033c1d7810509064ed4178969112c6210421988590702140cb3483b71066047443e85d0820b03440c9853b04265cd405d84ad020a1b6c1fc410585020acc08285030dba2374145926128d50ebe068821307be120cba196fb032608541d743df84264ed442088db24de0e021ebc213086d0b66109843707ae084c12482d9058d0f5e06882130702140c54c421585de11a2100c6e1058d05fe8c0958102fd04b6372855c81a3080410980d1277a120a068c0d10426085405b812d07231b94163412d8c760804068856504260e44bcb86dd102204b4261838107be547a1c8c391042609221c8c0d105c6084c37282c711c61b7450f434784260e0210ac6e301a10806109805c81a3084c02e82130a8e1764068809d090602c4b0d81d10b0a1cbcb5781c90a2e104c13482150a624a1c2dc40d187ae0bacb7684430142034405185d90a8e08c44cf89bf05fa0f240e98a0130da264411984070832104c31b89cb135a26a44d88391068e10ac3fa8864823b04741004443ae6a176422185df0db6190406886bb0b0e1cb429184ad0a8e103c344867507ae028c10980730d8226ec12c82eb05fa0614394934b0f02611c61e83728bbf1cb42a3840f08861a242ec80d10bbe11843608a728e5b151c22185d9086216e22efc5d903a6280412c83752601110e2ec80d10886151c00c840f0e5a1a3437a85df07a61ee2396c6f308ca177e1949545039a4a1a2e6c71314fd161e02080391ef110162a38405003114862a3801909721012221c5d90a8e006406882db080b03ac02f85cd0bbe4e1a12cc54726ca09621ebc21301a202da1e1c213016d0966a0a84ed2b110346be2825913f2084c1e183d70a42120434d840509ea0b8c26f87d90766110c0684521af8a084c1f882132f8a09644fc83c307ae1b5c173840509be115c1d98abd14ce110c64b8c8925750f5e1e197c504b227e4109974d07ae1b5c27a840509be115c99a83b304a62af21ebc3c32f8a09644fc85d90a8e084c240840509ea0b8c26f83b3032a034439499d318ed096612c98a307810f0ebe282130d5e0c541eb869b0b0e148412c83c304165d322c3c54707ae103cbe285d926ca460417183030d42339c3ce86e1065233b432087290fde1fcc695452193f2084c35783150b0e15741d9819506061b142908c648b0f0b9c4fc854704261abc18a83d7081e161c1d9819501a21ca4c3686a518a91ca62a382532e9a110c29840d18a8e17649b280d119f233dc3f9879d19f503462a380d08b0f084c2b143d7af8a151c109872907e20b9c18184570e5a298454792dd0b0e0ca45538a0707ae2a22396c30308ae2a349508a8e8e5302842ae9181032a0c0c3628a030a430734290470d85e2) (ReplayFast.packedGroup 6 0x544cad80c3242a66c40f489f31f4205ac2128f7e84970f5c7b68f5d032204f40548131009e0d440c7c5c727e220f4421921b27260fb2054cf79000e064417180e3047a11e40548f9f1f2e3d5429a946924c620f42e286e91f561b747d4413d800e3e22054c0071f1206447a882e328d2210c9308c53095a20f40d48503015211e433d86e5027a4cdc9d595431f0e5c647d6413d81c620cc7d140a99ea2064400382e301c602a47b698ab108a210c49e92612ac63e547378f9c81533d440c88041000e0b8c33d80a90156211441e8841127a486c46d818f027a01b44c4964103d2558c7ca94a11ec1063e0c8800701c65f041f28f94827b558c7c040a98cf63d440c88041000e0b8c0d486371f2a081cbc88c1d13121ac2003c18f1ea202a40038f6d0262092c0c880e31ef204f41e18f5c827b04c4777400780e6001c06286db2c4202a40c881311ef2161c09e988c8153001c098823d01520b0c7b640a9813e04c446a83cb0322001c17199111eba02a442193930dba08c416c823d05fa064417180e30bd611c467b83b3230261248bc42c3818a1b7404f85e32c420734c1d80730ad21ee4378873107e5001e0c7819105c604c4071823d000e3e7c7d48f550d023de423c9229107a558402784bd1ec5001e0c885872df20b0c098818f1eae10cc003804f097a3d940718fa1107a60d402d8f84858710cc7bc82f31ef218240c88587000e18ec2ad82e3060e3db4105897b245221ec1c6845508ba211444892472c3e09c4968897705850c1e7bc84790322161c003843305c604c407185e3060e0b6c0e995fd09c213747bf42f383220b8cc3f400783220b8c26682f3000e16dc7bc4007899a10cc0c8818f05c604c4071823d1f3a3d4c18184e1099e3db424785e307a607347b08f752bfa001c8f644cf8262133a179c191031e04c425693bf1eda0bcc7a984cf92f6115422e8f7504963e9a179c4ad277e3db40c882e301c60c0c389820b12f6250c326864708aa117417999af22f23e8c5259910899b10cc0c882e31f4a3de42c384ce831f13dc0c882e301c608f416c83d7099a14947b6818f03d23e3c0c88637007e0b8c055883d243628ac9848f6509c20c0c63e418f8bc64f24cfb83c50a5e17940e9818e8a4b064417198f71eb913360c882e3007e080c7b6819b0156211444d893d09ee3e442668a4b142113de7bc86dd01c614947b684f71f15149611e93bf0db612b4260961305fe3e3c9cc8f8c89ef064401f82e3315663dc4228f5d127a13363a68675032204c411e8f8f1f26068494898fb1ee506e610381b8897b58cc16e44b7b362588406286b687cb550c7ce41a5847a0692183c203096e4efc256847901c619dc18386e507ca45e48ef98bb14d90f9633b85e302621384afe8185039a4d2c7a883e50d990c1e2db867708f2038c7ce8f61060e55840ca883d0ffd12de23c80e3047a0b6479a8f311e6e3c9c792852509c21504ad584b70c0a1e2c4da8f32896f11e411e82d91e6a3cdc292981487873e2c4bc8f9284971784b4d4131832213ec7bc83c305e25a047bc8131078606442c3848d04965bac422894b07ae136cc428f910dca1cacc4544338cee3e42098c1311ef50c1e7bb98951ee904c60c8824b01c608f425b83071f3e01b417884332d8e13b40984433832213ec21944b7897a12da219c4ad086512f625e8f78826314ac0988a1a897b09240c884e109f60b8c18186810e265a044a184ad304e653225bc24b1f21123e1c59641040e65ba245c53509c219dc23c80410bda5fbc266884711ae02ac349848a87af038c7c5424b9ef21b6c124819105c613ec0719681095a62146c7994d2d8e661c276852b06da0de409886c711fd04f66c7823d1b52369460e8d96821b1bccc6c40e385b2038c79640bd89ba294c00080bc81ef1754372840481c70f0c175824901c63de4256968109f60f0c2c380f70c32042eaa286750f024d5207bc4f70dca153a071c4f70dca0f0c04b8f6d01c6092cb76984b0979038e2a783c3047a0b642ea8619096e19d4422893d0d321a5c3c085ff2a8a240407b80e3021604340ec942681ef025c7b684f70db612dc422889b05760cac22e820b1f59038e04f80971eda175427b86db0a8e00641e186190cea12dc422893d0d321e04aa280731202061427d884111b63de4a3e858709da1a5c38c88432726216444d848f07ae03dc04b8f6d09ee18ec1e18f911f264e1cc85845d091a2834071813c81ef061427d80971eda175416c858707ae03dc45480cb1eba08740e38ca52b024b622a7c3c3012e3db47c9984b1f1113de7bc83c31f1a60c4c2b44b78786615c7bc448f86da0de41be85310c45110e2ea821d194a67dc2f293c8884b21cc2b043db8ef60f1a1e1c23d1f1d08e626e8238847b08f47b686e307860b64796897b07b5019e34083030c3a019a11ec6d7047a1094371824a884b08f42a7848f084a277c25b4353895e0d4a11ec2d91e5a10947b986d7088608f410193bf0dc2386c7bc84c11b1e030c2f184ad31760bb443c84fb0b02106c17a444385b23cb404b8f79084a3e2c02086d708f23e44c498f72884b109422144d385ee03c41fa442589ee13c426985490a9610943a58d992e1d13de36b84f70ad63de227bc6e31f5a08f427b86a70dc60bdc7bc84e105b23ce429a847906060b8c34099d72902))) (q (ReplayFast.packedGroup 6 0x75e145824d0c0a0dca0ddc1a90376172c145824d06e6275c26587dc837706a4663838081b306140d180d881c7027404b80e3090606ec36d86e50dc20b5c2939409049906ee0c981bb01c6612c24140e38db6038a0ddc22f013906a60c281a901b3545c241409d8376027406c8381086e083c24186db016202dc02181d6841f140c0d486d7016e20cc178808531ce18141c841bb813a036c06c81bb0dae02da0ddc43700160e040dd80072c3a168c16386050c4906ee28180430dba02143c4822d195104b63c4837281b3002c02e80db01b210dc1c083f9016e140c05d84830352122a06cc0db086e02c4241803f03520e042b683f8813b002c02e402d8dba0212005c38101b2002c01681bb016e083c2528227013a12fc9df409d844e027400383f901b6178c020867726aa1e04bd593b5107a11e427095611162142c299986d03a6139418e812c844f178c0208479013a089c9da83f9107a19dcc2c935506161e04ab097ab0989089e02080072f2e0fe42618a53058d083e06c800b037602dc36d820f000e4ed442088db24de0b1a107c4a500825e5c0ebc4c3183a0b1a0ddc48301b24ef4252402d85be0b8c24196af07265d5c1ca400b8162120c17180b1090600b400380d9086e12942f1936b108a210444888370dc20b1c0eb82c12d024d7427d800b07ea57dc1f887cb0ac500b6370802d01b21292016c2c70bc61b5cbcb84370162120c04e83f5037600b41078a51128620fc1718146841f10a426f82e30f4e13d2016c0b10906132401683ef0f4e0cc206cc437046203640ac820f000e04ec50f8a6e841f0364003813b046205641c0809d01b6083c113899b0ac615040c38c2926b6120c0ed823b07e108b636d81d6841f1d343418205816e001cb7d810481b30e0404e80d901b6083c05b8205045a120a102c0430462081454586db0ac60b1c2b395830c0a5eda116c19b2c62211449e95630209083e06d823101621a0c241874d133654ec2b140d981b202c424183f901c31b8c12540d98702027406c80e1090666cc10283f90c9e02da070c09d0702036431d807508f2066cb188845107a226c48b822d041e0fe405b80db0cee0c6c178807109c222c407087190a7a180c47888850dca021422e97a70b921f141958c6f0ff1036606c8483033609261fc80b7058e0bc498140d981b20fe204ec09d070108be04b84a4813b025c25285d5045e027424180b10492123413382a52a2e03640ed83f904e317542a38a9084cf151c117809d00c6092424684830162175436e84310b7229cc53a81db08c1092611784830baa0924138826700c509c62d182a505f1099e36d82c7049308bc24180b1016e08bc24182492df6001a124c5a3098508be21b8249045e1b843729347108a226c05b808505e2287cbd3422f886e0924504822f07f22e64125c9810109092621b86d70db64d1c11ec845127a0b1cab180b6845f066ca8e821b858e181405b420b85d6066c09d803b2a665f0cb488543001609cc13881ef03d6151403d8953070e209a032c5e3012e01941bb837d039a053ca0282670552200c11741b5893e160a0d9c7250ebd064638386f50a29018e01383f90322018c2414191829606441fc80072dda12b42fc419183220b1a0d2c6770e19064600383f90dc202dc05d8483007219dc17893550f02052c2ea85472dda12b4c23838082970174013c0cf07f2038c24182f10cee001c9da8845127a1a5c448894b0296009c2f785f082971cf439f83030d71009e1fc80e3090625ec0718483019e001c9da83f90cee0bc49a98845112224f434b85ff00724d54347855b029608c40d1802682b721849898190804f120c181961f248e082c18a8bad16d209bc15d82fd082e5aac5e3804f117e077c44f8163116e009a0a5c15b019e0fe4071848305e219dc00393b5108a24f434b8891113600e49aa87890f1e4d4c0a5961f0856069445c89270a6e0c0cb0f88e32eb2009c306845f032e13f446896d9123e17420d2c14b07f2033c33b80e30906001c9da82f1108a24f434b894b113600e49aa897f125a0c0c0c8415b87f2038c2418007019e0bc433b9353276a211444897b5113600e49aa87890f0a1e3c41888c9119622ec0ad41918cee06cc193832509ba61020adc3032c3e491c4bd97590856009c007827102b6117a0a5c3f901c6129c24140cf816e1b8400380cf058d038e1fc80bb016202da054c4b5007257a40d186d2800f092407180a9034a06fc0034131b2b6112c90a40e38152069406a81310296644c08b833701c5052e02780a881c7069409880a901c6052c10d821701aa027c377806b242a013c225414b81aa030c9e492ed002e01a419c84453226052a09ec48f3292081c0da83e93361038e0d28191027a02a417180e3047a1d2437d87451b52363c6d0867b1b2e550c49a883d291e4fc46d78f6d0bce081c1c581b504d229ec65541a5832204f417180e3047a1dcc0d28da91b1e368433d8d972a8651da0d2c24b000f001c0d2424b827a038c67781910ee602a4098824b03960b0c0278351022e044c01180cb067a0544cad80c3242a66c49e98a5503d227cc2ff82d91f22138417984791ef10bce09e80e319de064417195aa85b308f47b18fa91f0610940b542c381c63d7c6cf80a90496072c09e8cef03221dcc098804f06a2045c08980230196) (q (ReplayFast.packedGroup 6 0x42e4411829e82fb002c04b8e0f1c162624c8794c1216207a48478a19095a4bfca8e86010c0e14249b0417580160bc4ad888e31df242e20b7c66b097e12e40b790bf001642c423c84b92172025c84d86e50db61b8427386572192431c862908f0cee08e20b7c00d001608842a385d50aaa1b9400c80eb09c643243709301118210540324167801612e4a6040e9a746002c04b80e88297002c024860a81d316c40744145812e077c097c0db01c504b605391a2823b16c40054105801659bc04b80071fe23f647ff8fbd2b16033c3d740e3b2e2002a070c221270d036e00580db0aa61b0c1ee40dbb1fe002a06cc00d0016154c19d821d0baa5d3423197ed277211dc3448d9b0c720962068c32d0015033ec87800a8177025c86d8039081214ec05588451082210c49e88db24c2451c9379145019e1c1405d40cf812e00e420480ab1082236c8a3926f106e211449e809d0146532ca7f8879213617fc27d80cf226a0c442eb8021057604dc1a882fd29c6229416840cf8016025c8a2806d0c524524c3e80bb8dca452a04ec58b0ab600cc04e809722920c0c47181ce813f002c2ea8e1b09d10196005800d04425bb42ea854709721b9400c8461270d00ce01680330016003430c85d5012e027c05d911d03b20ca423287ad0d1a10142fb82b3329a001c29080648177002c02f8619021a025c28a9545282a02ec0ee405f801a1c0c02f40bb8016003430c85d508ca1eb434684050bee653429086e6814300342ea85470141027e00685d50a8e49d404f81db01430ca453a87ad0031027e00580970cba001c93a86190cea45f405b82e500b60282019c00d0016186433a809721b600b41e483b307960e4c04f803301be0ba405b89892c2607a417f83ce816f003400586190baa03ac202868d00be064453995450fa60c5a04fc00b012e001c32e99188067025c1c985d5273a003400583b3079218640868675012e02dc3c084650f7200cc0ca86e5013d02de005800d0c3219d42ea8547012e611c04f805b01ed027e04f92751fc63f8444e8fde8067003400580750c3219d42a385d526ca025c019809f24ea0bf462a8cfb08ca1a3438485f50bf607b4027843905320a540358c03073500ce00685d52dda1b94290402d805a027401940a1a2fa5144890409fa1425144851409d80161a54042c00b001a1aec2964065812e01768a296fb228d00ce019805d2285018e00582e706b1017600586db277e1b7436b84ad23be017490a82ff00c60b8c8bc80652816001a031c00d0016017490a82ff0186083436e91df2c4205d49df84ad0bc61b5c06286db00c6001c032c00b00ca3c1c0b7406580164e64785816e80c7018c78396fb1e15018e039887f0d65017600593bf0db6386a019c00b0dae00cc7ee90150db64efc33d82e5202612b4a28939906be001a019c6dd23be4ef48ab867b2e864e8c8bc818521be3a6a016d1cf012e4502014c67b2e864e8c88f8185068d008618897df0bad003604f800b801a1b8400686d7058e02c424183810082002c1fc84dd0c3a2e02005c00b04020032005c00b0dae0032005c3f9005a01742618033005a1abc31d800d0162120c347800b019e04740238a8731925ca40be802900c60df4a5d84a501b600840c7856280c7002c00680b10c661c1cce391fd05a100ce016800b006662fc26140338d5e052a016c02d001a02c424184c32f2e001c0688380805b0034058848301c21292006c00d0016087c115805d016e0e04019848300c600b404e82c7010a025c2f181cd029e019436e8493251a05143ed887e810b1814178800b094a059c40a98830ac613ec3c086dd2a8a02144bc80da813b1b6c016c00d00ba02dc1c080330906018c0058047008208ac10f83f90cee00b42618a53058e12fc05d80db013a158c2a68e2d038255eca6282c90a9a002c0e0957b01aa38b49bb80a10cee02ec1788047126e2f8462397af0dca4d542869953025e340c08780850f020efc61e40bb85e2002c04b84a50dca4d54042878103420ca40ec83f0813b19dc23c800b2ac220f4b2f8a77094900b605b83f90cee00341c080330906017403182f108f2002cbcb9857108a20f449e983d058e00b438a80db2ac2158a031c007001a02dc1c08033090611e402e800b05e24ed4422883d112202741fc80630cee036cab0856332f638b204ec205070100ce02e9275001500b62ea82a4804f12ec003400d8016003424181c9016e129405d83f92e96158c348802c801b00cc25280b705d6156c0058381004e62fc1048a77013a159c00689d1058d009e1c080b7000e009c9da884111b649bc082409d84ca002a019c3810082068c17180ab047a02dcc2581928017002c02e809d0066018c36b86dd000e038c04b81a701b204ec0cf81a909fe14e41b9812d32ae569cbdf41a9833e0a048f0828b0a0610f20d3c09d0066018c36b800701c6111c28c96fb08f5036612f83010a4d00ce01986d7023a0272019c0e3013a025c01986dd034e111c28285190882036405d848305e24c0c23d41a7835200cc36e80e3070202dc1fc80bb0492120a019c43701c602740dd812d0066075c3c480b6825b04b429c40338352519c4708847016e027404b820f0f12669c0d380332c62120a107c5270f1212a20ddc1a9012e06ec12f852709361f7430284cb13ad06ee0dd821b0701) (ReplayFast.packedGroup 6 0x3f4a1e917b0bfe0f4c52a99b107421dba01fc00b001e465c23c82032206025c8ec85410dc61b5c8f2833523c500ee006800f1dae3b4c01d803f23c2098c8cb91032d92211441e8891243601c48bd97d50b82476424091e280e3003417b80f0807f00fc178803b009e0364422883d010a486c8f1807102ca0d448bd40d985e248a48cb4085801a19ec01f803b009e003c76b8ed3107a210c90d939300e245ec0ec8351010a440c777854d297231ea042c00b001a162c4c6921b001e3b5c769945d309260d406591e5237a045c2f0806d2d2610ea038c00f07925f5416e9102807f002c00682f10076003c2ad8ed71da647642a3861926e2440c0c4965f108a24f444d894b1122231403891e30d161a2463d83bd2a8a45ec3c085ce8077028c118812123b200ec8f082f1218657444208859106e20f490d88451122252c44d893d033600fc007855b1daa3b4403891e3010a03640038159015a440ca9593c309f61c8c10594152a8a0ecc0ee87ad083a255c23f8c2c80e30bc4ab380710606587c0ad97bd0e325e9c3b5403b8016003c2a384950076001c0248a308243430c090953d2205048600590c30336003c3a68675024247843e491e3232e0c0cb18884512961b8ca2291e482431a3c090804902d6465a090c2f1218657440a591e3108206ec27d800f0e9a19d40cd855b1daa3b4400380ad0242465c10f998a8297002c17890c32ba2210c9c98845113606ec27d819b232e5a04256814b0dba62148f2806d042d06ee005800f0e9a19d42a690c3033608c42ad8ed71daa3b4476981f10036005c024800702b202b48cb95d908f258c48de883d10864e4c10d91e105e2087c8f18689061e06ec8bd83c108aa5e820ddca4b038e5e240dd8c2a843f002c178963110864e4c422889b127a20f423c84e12ace01c418d88b10c061824506853d08aa195210dc00b001e1d3433a97a50f9245ec8f184552e7613842c8824683e3002c00790c30336465cb188845113607c48f097a50f9245ecbde91e283e3002c861819b232e58c44219393108a226c2c5800f1dae3b4c34782f102d6001c05695d9237a01b40f884ad212e1b748f282178b921e6a0f8c00d033658c44208859106e00fc051951d286a02042ff80090576555c077982f067e509c1498a4b2f1206ee0dd87a082d7002c861819b046258c442193930146003c76b8ed300c24dd40a5817532b607a425689eb29d63a5ca8e97bb073a47942ff8a4b284d003e8e8821f228a0514801800f23b205ac86193a5232d05ae10f9145028a400c8e8816b23c20bc4bae8843272620f490d800f23b2223427d85c70a6a1f8c8bd8eef009e0d441f6910282d70514801800f23b2087c8a291d102d617a436a919712d2478a0b5c21f228a47440a2900302d6478c0f8940923c907c60b591e3043e45148e8800f23b2051480186730dc647820b5c00b043e45148e8800f23b2171c0a290031dae3b4c36b86dd23c2031435491e4801f003c8f08403043e451400791e10dc647948e881452812400a007c00b043e45148e881452006068c178984b2eba4794422883d0bb6224490d86dd23c61124881853b2fd646f4b09898905fe07a40b5800f2b3d051610f914523a202c40a2811d01d2440caa7818d22f64784177811d08d2440a0a2d1d903e25d2c10f914523a2465c0a284ad02960854c4241f1843e45148e885c701624784881821703e249ec10d421f8016025c8ec82272006603c881821f0cc9089e8e89197044e0b8c005809723b21b8c8f285c5008214d476b9263218604f48818197015620f436b99d723c5089e005919708f24744113917b012e476429a8ed71da64784178822b23c612dc86192630b8a1afa115c2f1044e45ec04b91d90a6a5fbc2708ebf107a1e249da946923ca001c86185e70b75089e0058ed7035a089c861813d2206018c8cb422785da025c8ec87ab108a210c49e92610e1e479437191e132da1b748f1421fa3a20724861974322f6465c00582ef0da2593a10bd1d1220645140f885c7042e400c321917b2a9e086e8619649232d085e2e381f10a76061405182f12db20a840ef89fb09f604dc31e4215953e002a00cc00d0baa151c00c420fa436131c37640fd832a0ecc07e816c83272ddc0c98b428413477c8e497ef2399081654b87eb1ac90806006800b08ca15dc3dc810d07b907b60cc821483af0db4a7041cf801a1f7c3ba872683771c0c37b87b9166e2f3a0d4c0390c3d069e5a18b5904862d420d0c00b06da0de410b88fe833f2dc45138b6481e714d40794193848a2dba0c7c78d0f1245f20bac00b00d2085c061414d8b8a450a0a2d0c323b2564c8cb403b801a002c34d809704421b8c271803b0a8e175430c84432e9a4d9400c85810f3a1a14350807304460964980814d078e0774728842106d64b8a01dc09700ea05640b7803b01c605140838b430276283c8a09145306605fa0b7c1751f7a03a4b76816f02fa063c8638007218612b405886452189063e00581751f7a03a434a817d8016025c042865c82df05d47de80e902de5bb20bac097213605d4861816f2dda1b8437290bf218a612c86441758016025c84d8175000e59bc84790b12d92211449e817d2ac643120bec00b012e426c0ba80072cde423c85896c9108a252c36b82b3218e294485c417580720b040ba90c502fa))))) (q (q (q (ReplayFast.packedGroup 6 0x25447c8006819f1af414f40859b92373408182030e9e098c7ec8fbd019e021405083fc820737246e68fcd0206178c2b885e10baa3f6411d82e7201240043a9900703163ef2081c103020a3f62081c2310dc2055c01d82c11b9a1b5c10a86e306ea08cc80481030aea0b820abc0270429041604b85e30dae0fac20140cf8e9e08c47f48455033a033c2ea857b0bc24004803900908e20f040fc40a18572036c08281c7014101d603a815682bb01d40ae409380ea0b4a003c093000d025604a80068123024400340998132001a0aac155000d054e0a9800685970b2c00342cf859e001a046c08d000d10c625f8006829f053c0034045808a001a023c047000d0126024800680c3018400340a9834602a21c8c36f072110ae11887be87b71f841ed41d1846207421cfc66b073d0d7e2ea835e822319fc08843af8d1e2512006c6d7001906660cc85a882e305c40f3406f852a01ba06ac55b0f0d034e06a80d286eb0ebc19b4187830e4f0a042c37501090ede1db835688531b8c333431989420c6202dc6db00b510962ba84ee856b02c466b406980d20ad2049c061012502560308094812301840484423812e087486d4415812e0d62207c2951d79103603684aa881308c433c43a1874211ca1f8c08b01b20bc44ad89fc84bf0434aee8514813f18ec04f8075146e1304115811d24ea08841f8804d04be0a1a12cc06d04b10fd636183f4880b4f4c350869d13850fae1f5824488071b5c14a837305ea0594a5d40cf8dae0a542a680cf02ea0dcc1fed4bb05e90fe6273821487eb093c122806d0d8e0966255841b04b10c761fa831d04b10fd6361824e87e7093c361833a87e301b4caa849f09561b2c12c400f896a003a14bc04f02d60a5c1a882fc875f023c1d743b5876a56ec9158c6d14d61f3408a43ef8c3a35da1f6c2071339018e0ca8062815357ac4219261107a02a42429542849b138412643eb88360bd21f4c2d9053d0f960ec87ad06510f7e173839487bb0ef421143db884654342f9423784620f7411b8bf507b62d621eecb87168a0f6e17c924287af0594115839505864f4c1bf836b031203fc17643cf855216fa1e5d133227e4574b4b9160840b301c6b1820481a7008c069830a878b151c2794271a76a20a471b413d82de4302006c00d04e1002e09e800a837306e400543c38d46002a1e0d9b700150b5616a800a855f0abc0054173801600340b94305860a002a17ac2f500150efe006877a877b00341ed43b7876e002a1d7c4e300150e6e1d7800a80b7016c00543958eb6002a109c00d0426002a1c8c6b700150e361e2800a871712dc0054387801a134a1aec35d00150e0600683de86fb1be40054379801a1a6a1b9c58100150d7e006840481ef003407b40eb801a03aa047c00d011d02fe00680be826700340994359932a002a0fac1f5001505c60b8800a86af00341e54355801a165a19ec00d0a2d0cee0068462867328340054337801a1dda198d81d00150cb636f800a863b1164005431b87fa002a18bc8bd00150c56402800a861f66c4005430d8716002a185c807001507fe00681fe803f007c0054309801a15fa183c00d18f50c06006853085f3328c005412b801a04aa179c00d09b10bb600684d085d7590400542e9801a128a173c49500150b86006879c85b35a7c00542d78a5e002a168d9f700150b26bf6800a824f049c00542c7b29a002a161d95b00150886110800a85735c5c00542b3b12e002a155c35500150aa6aa9800a854b5b1c00542a1861a002a14fd81f00150a566c7800a85175fec00542879ca2002a140d343001509ce70d800a84cf18d400542038406002a132d5490015097e00692ea84b30034b65424fac26002a126d7370015092e00684748493003423242459312002a062c0c50015031e063800a847b442c00540c98192002a035c06b001501a6034800a847700342074239801a1032060c0c1001508be006828680c301840054035801a00d2116d3c90015030e061800a84574854005421d843a002a111c2230015081e103800a841b083400542118422002a036c06d0015089e0cd824e84372d445f780791739082e160820a842f021c65791e88417194499340e1801603844ca41f1a2823f648a4801322850776884914b23ae0c2480441d188e217ac33441cd8572002a0ddc2c1123905ae0b5800a8343002c9808221284904c6005800d0261062600582972a6a09d43ad417d80160dac1a495350eb505ae6de93ed0eb5059632f800a82b7448c8a9846922bd056689d913708d2446a0a5c00b00d60aac90a4143977a2e5c5e0864b007504861b5837708e5040e00585f30ba61bf207ec00d0016113c1ab93c881e327c489a40d98cc23f62056c0ab0f3e040a042d58d034101f689384af226900fe05d9140800b00ec170814300ea0fac002403b801a002c007803b200649d401f954922f6440c03e81d1228a0f2c1d9808502b202b45a74085801649f4030817d1252201a03ec03b2746400a01fc03b2e86400a01dc00b001e00ec8a2809704064efc2f191d9220612b401f90c30c6e01c48f086e30dae47948f183af0d8a45ea038c00b05e24f8c0f4937501864f24003805105fe01f201fc00b0076451476b8ed3001e178c8cb803f23c20bc49df8e1b018607a4cad9215008207341019103012e47642a084ad0cf6) (q (ReplayFast.packedGroup 6 0x4422111c67b072e088cba190aa8447253c200980a8267136c0af813321fd085e17f822a825b136c0e4815f025a0d6c099c54108f24e8cba181852dea45da096c1c90cf6140caa189352ac6523c0a286e5219104669de81c931aa027c33d93bd053e01349d18119025a04cc030800501860b0c0c6d3d304a20242099d451028904b608c974301061b9401e84790cf6025c0968487095a13a410b91b92382170c5f4412d88f219ec46f88d7127a0824a4789db2f7d046633d86db01aa514401d40d58dba031493e93a3009a07240af8061000a030c1068251012208bc3c1820a813f5d0c06a927504ca4ef4026927d013e018400280c3058604ac114833b2dda1b0c01380b6813f5d0c06a93bd04ca49d48be83b7070a022c096914702322d3c17c846d08e20ecc1b586dd2226027c16a412da2fa1b942389147023311545a840d581aa474a084c2ff0459035606a81c9218a5d0c06a815f05b645f48cc81090962003c02d91be81ab451c16d81192e8604ccba580d5070a022c288812d16a904ce8be91db220a12448e94119ae8645f404b81190dba1ef4238914708aa085c5fe411985b603a493e804b2e860464127822b045a01ac110809722fa04ccb84965d1db60aa2099c2230046017c04b836f06ce0d3c099823b0b5615442748671062a1854a9a4133876e04cc08683e30a1e063208cc2db01d2012c110809701b25c24b2e8353004607fc06c80972e8610fc17f805f023a0edc14f835300da01ac189837b012e37548be80e1079e176c1ae833f06be454488791f508ba04621afd1050f9e47a21aec7bd07c645f21a9c0d9012e5d0c21f805f01d249f4025927b04420b6c8be83b701860b0c1ca83d7190e0dfc14682e50c1e0e041f142e5946e19c420685b333a208ea16dd74322fa0184002804501860b0c05780e5049604ac16d811d01d2054c172839527a60bbe158823901210b9617f86dd05ca0a820a9c15305970b2c04842e59dee3c7c3e78e4885b70184061804501ca04ac05782db039206f418542db80c2030c02280e52e8604ac05782c3000a0b6c0af825101224f4c11786c30f0608ea16dc00500c2030c0f0817302ee0b66361823a85a74efc15a867081ab08c42ad80d50a220e140458b54853f0b7c93e829e859f01cc0e982030bc6018404182c307a60ef44aa830e83230cec2ea80eb06be1a343d683e50322551215ac2db03e60f4a14fc2e300010a6e210962304ff0efc1ae427987565c22131c6db22c504ae092812b04f20242119d1952732476a105c23b07be1b0c37341e783ce31fc5b341f387ea093a0d9c175018a0e0a0c6c369275a50c20c5d7130ec505aec6380490121048601382a4821f06cccb5954480cb025c110970906d6003403683f307290036b76800d0ce21b840324069a7a6024201bc04f0226043c66d873303e5005e1d1970880033fc40428001200a5bec01d86db010a3fc400090052df600ec5278085000240147f896fb0076016c7fd900709ba0b9400b8fff08f2259401b90010a7601a207ac04f052e05ac13f818881b30dac1b48312819f1b6c01d408580024014041803b1fe2181400282ff002e3ffc6e48dcd05ca19ec9cc9485095a06747de408380920b3c2188094800b018411540018dae401c00280171fe2373417b808500c21b84024815704560b0c01d8ffb31d20bfc30e839502ca4f4c3408a5106d60ac4048971b196e250c09881371f7a1de4000808301e902869e9816a810b005c7f886e3010a1b8400740859fe200f400280171ffe402404280cf012e02847ec8fcd08ba172c0c692890a7659147de84fb0cda1e6415d8882819f402436b9007002e3ffc7f889652001021636b90071fe200f400b8fff1b9237342ff82b50912082c16088d71ff624cc47a861b081a146c06790010a6a0212067c37910ed021627085c50b4100167f48ff10dae401c370803b06a600140ab8ffa80d3038c7e64017819e3fc423c84e9095a036401e8085200a048401d84b90cde198c36d86e51ff6401c804837509ba19dc034822b002e00949f6953505be0cfc0c580651fd240043c5862f311e0dc40c2893509f61bb4af9874d1f99062eb55841908160ffc1ed4069810a033c274812100761b6c80386e506ea402425c8ffb0cc619bc6e682ff031601a4158835f052e40041b085330a8208ec7e6825f038e57ca034c395002e00949f695352d564e0420c806907b5062e090803b0dca402436d9007010a40140328fe920020bbc0e18e31311d04867f88085200a5bec06c408581b2033c2748dcd0dc21b5c338808507d60dca06cc0cf09d212b47f88dc91b9a0184013843104563fec01d80d9200a1b5c371900720120dd41ca835306d63fa49978c51070e04842f940d985fe4e647f840cf9fe2033c06c806104560bfc27386d705b21b6cccc40d9819e139c7f886d705b21b6c8028ffb2d2e00ea067c5d52002178480485e31fb2401c1e080cf1f7a062c7e6874d0cea3f6480390091f7a062c7e687c50b8605d4273823301b20e145b04233a00e13843e28061018608ac0f482ff288a251c48a85a70a360a9413181cd0465098e03082c31b92373414d8049012908ce7fd8ff1007663a41f740cf8bc240242ea9001200e1f141e085c31fe237246e680cf1ff607e4273819c83f312c426b419d80c2011c061822b0207) (ReplayFast.packedGroup 6 0x19ac32d866f0cc605f407a815d00024dac42296810c6224f444d966d011e5ffc05084d717ce305460b86b5086a4ae419340a18abe475c3f9897a811f1e045dd8bc51772144c1b1405f812e0a7c2f193bf040612b40018029011e02dc15a81d308520f4c1c683370c76020c335821106b2017c5e083bd014102de047802900064efc25682030bc6025c006829f05fa0d5c04f863b00b61b943358359066e2f04050d68117762ec45e28c411771027e00682fd012e09cc11582c3072a4f4c13a809b0ce2012404880a10522053cc3c409b84560e5415b80c302ca0bd4c848258811f000c36d802900824efc256807597ee00ea014c00d0001000e0068001000600a4039805f01060f4c0128ea7061d0096024802480bf074c9df85e3001a0a7c169936b0cde1b6c331884502fa059407a889b02ba09b4228840b064e54d410b4029801a0004014800300be3a9c167405f812e0ad41ac85e3053e4dac169884517762ee436d894b0b2a164c294919a8053025c8ca40038406025c006829f05fa00a403080050106055c06182c305fe07a4000802b00be43d48bc867b23da06541d980032859017e04b83590406178c02f8d071a121634026405f812e0d6410185e300be34142c7804c80bf166c026d0f126b2459a015c6c9039d00a6000820306ae4efc25685e317762ec49b58841106e211444d893d007221ec84385ff1bfe08ac17f88e3064e0f4440e86e522d500960aa82ca801b003436d804d2e86046400680b7015e017c01280750052027c372802a80eb49d437281db070a11c42f58b51143a2f22014c00d0dca017c08c80252e8611c42f58bc906064752012d743001a02bc0c2802500ea1b9401440878766066203ac075004a0464006805b0136017c11680b7013e108c86d974b223a021c894912b2262136c29a97e4810f12c48a0808722b2604484f408789b614d44d797e5214901d60128119001a016c04d805f045a02bc0c2809f053e44dc89e974302b2446c211996d311244e2012c0af030a003402d8119013e1b94aca81db21b6009433d913f068e446a012c05f0232003402d80f7015e076c37280fd08e202dc100822b004a20bc03a8cbd018d01d608c805f045a5654006805b01ee075c37280fd015e076c2389275016e0e1410084e916a6170c2b9870104760814086875c80bf03940578165001a02dc02d811901b2017c03593812fe20c4c226808f09d21b942e18507010e030493a959503b615cc03a823b021a1d7489a882f040a460438090e51865030604380af011e13a42e1800d0dca017c03593810182008c0c29743001a016c08c809f0052436c08e81830a6604cc8aa913722a60d848a640298232003402d809b013e0a7c0ad815909ba03fc014915481ff669cc04408781ca02bc04784e90a0e0034372805f00d60c4c22697f1018203640b280b700b6046404f80ff0bd203a40ea85eb010e2ff207fc4e90b861b942ad92752dda076c2bd842b00ea0d642f58bf116a22ff45ff8bf30e3604ec09c851e811f017c0358313089a5fc401280d9015e059400680b702325c2404792750dca076c1008cbd01fe17ac147870116a103fe37280c789ce17cc8a5408f8232003402f806b06261134bf8809f2e86139c372866b053a17cc8a5802b23ad017e06c80af01ca0594006805b0232030c16183950496215c0b9963b27a60dfc158811d00be04c406e81d507ae03fc30a860f0702023c07585db315e220205bc061000a011421882c30db601f69e98094801b046408a9275001a0184002804501860394aca812b06160cec0c486c3016d003608a811927465d0c37581450312003433884e90b8617842be857326161b9c07e83cb018e075c997820500fa00ea0c4c6eb009a49d40c441458232045493a86eb2e864e8c0268145031307cc1094145a4ea0e14006867109d217842b9930b0dce17ac06380c50436075c04941158232027c02693a32e86062408a814501d21b7418e867109d20c6c2e183b50ce21ef423881bd00561024147800f234d06f633883cb040a003c03e912c828b18840f98670822b0624ba193a3009a046404f829f03da0df4338811503c2051416081bd01b205cc1688093173e003c0e641bd870a19c41168177047619d4a2881bd16a607362599188837b1e945078557224904560c481ed06fa19c437384e9102e07340b293a324fa013408c81bd01a60c2c03582d506d25c24049811519aa051208ac28d333a04520f6c189009a0c649d180e9146e09cc33880c307ae0cc41724189a746013408c8061000a030c161818902e60e549e982ef01d1062608c86dd018a49f40268061018604ac00283192e864e8c23887bd03120c2c0f0815305424cbc0f685ab041507b63a285f31dd5062603080c3000a05dc1054119a77a057c04b809f053e046409693a32e86061406a9193031a062409985350a7643d20c4d743031a669c9d18185009a057c04b997f0ce2198c33786db2f7e062449d833f118649840fb81ed07ee115c87d418d8bce13a437286708267669c9c197be81ab4e8c0268061000a020c06182c301aa0632096c0970259046604b8119025b07cc1be4119813e4ef408c8097239e025c09681ed2e8645e2096c15f012e440208cc09f0cf64ef414f811909b604b40999543126a241460981c902be558c0a282230dca))) (q (ReplayFast.packedGroup 6 0xcec3a6830a81eb03f4360833a81770be4239405f85f20e82021c0bb011e010c0098073004a017c76d830e81e701149b6409f8862027a05dc08f00264efc021843107a6027a047c04300c20b0c00286d727a6023a05ac047029e0242047c0130bc61b5c0218061018608340028203072a0ac40248091006a053c12894a50369010e00980430dc24efc08286708087010c02f80128087004c9df84ad012e11e40068001053e53fcb40936b0e3e211441e8841113648f441b80e305820af48ed80430d5e1b6c0f994e7198a472a021c09723b6080c88287c123cd00b605083a727d1008602991f08027004c01685ff011e010c76d80b5220a03cc00080bb00c2030c0f4949500424312079c043001902ee01e80130086023c05a9105012e476c01685ff032e6564a8e883d0962003c47a91bf0dca091436d91e903d204fc8f340b59db6057c175800b000202d4862404380d2010c016804900c20bac36b839506fe001416193d301b2030c106807305da02440a787830d3a08ea047c01323a6023c36b8138811f004c8e98a3b0026474c021c02d0bfe32ec05d402d802600b404791d3217e02c4021800101e60bac0368061237202ec25898330dae18c2079c013011e474c37191d7012e473c23c90ff0dae150419a91d4811f00b40098097011e476c862800d0a6a000405a80c305d607a4882829f12c502d6036806108fa46fa047c02d012e02c437180fd0002023c175820700da018416b80bb0c7612d433894dd1802301c5c4859f0279023e0588001005a07f404782450dc2055c0f4803b001e0b04a6e8819211d023e36b80b1000200b404780bb096a18c4a6e85fd2171023e3718061018607a405a90c9011e442205ac061018607a4041803b0162000423c80b5027a288c86340b5812e023c880822521f9023e43584012c9101a60588000805b004c04b802d1db63b2c767840f0dc614d477583610dae3b8a016c04f0392002c01086d702ca00b41a881cb18420bdcb1182c3289500b604b86e30dae0cb40b2800105c600b4161822b072a03649e982b7056204c4c578123012206ec05d402d8002014403080bb29be12d416091b9125604d2010c00b039200040208013012e01cc8ed91d3220a065c031856d22fa0e2c8f3401380d21a3c0068001004200ec04193b5107a00b404b807300b602d420791bb0016004c87e808f00c60e2c8b940b580d21a3c0068001004200ec04193b51082236c17880410622058415d85ff0db603d2034c68f001a0004010803b01064ed441e802d08f2016c034813d01e642e2034c68f001a0004010803b01060bc4016850318a620cc05a40218d1e0034000802d0c0a01a407b860500821a3c14f802125fa42acb7f90c681ef00340008073053e221c97e80251c220c3a034c6050d1e0034000802d00e601a414f888700c2045401282eb095a0c3c10c81971c6901a602786050d1e0034000829f110e0184002814f058601a205ac00f0dca09f2016c68f005200b49da883d012e11e476580b500d6031417591cf23aa606487f40b5805a0bc407f968109f625ac2ff80b5276a210441b883d012e01cc8e781090586030c175828103d243fc9f190bf059a03da084cec9012e473c2ff923d007a11e4036802300a237fc8dc807f09b658d415e849709d60eec37688b121fe14cc2cd859d040e0c5c0d78b9481ff02d401684b100b646e205ac02d276a210446d926f007500b603082eb021a12b421880b500820a7c33d802d287e4432016c68f00c20bac05a8053000a030c08684ad0862009c08c91d5053e21e4039820d28fa23844238147021219ec0a78047046200b406288d705860654088983501fe45d205ac10d086212b400282ff0d1e003405a4119821a10c42568061018607a400282ff05d6014c1188119039202d40868431095a0184175804102662fdc886413980a64752099c23100a6018417580c303d2043425684310232053c0238091029613ec161829f0223010433d8063287e461477981cb0221046634791d506b600b4006829f0ef201049f18bf72199043603080c303d20bac029868f0462045408c91d506b604340168541001a0a7c4b187788233045403080c3041a0bac161800500e6042401280490106321c0038095058e04dc12888f9310e4e8c6e899bf1c7504260298108822b011c0a78006821b0184061820d000a014c0398109a3aa385401282a081ff01cc634851107220a0207bd37f2de1038e192935d05fe014411540db88360b5a05dc6e10075027633b87c509c2150445985a5129607a408481c2807f000401f80dd01c600fc04b82e3013a450201fd7d9108220dc171803f01c602ec370803b283605fa01fc6d701b600fa06ec58b01b600b2063c2bb026e5ea201fc09705c6027401f40c197be039c5aa40b78d4a08ea050c14b012500860b2800d00be00840508061000a0124012824b05d60b0c1ca93d306fe0244176814f0f060374aee823a8143000400797130075023e8ee97dd2381008604b805b0106003402f829f0dca0cdc0478001004209f425891c1237661d48dc4021a6d6210441b8c0729fe5a042ff84fb01424754a6e90c723820d4401040a1908a24f4b3680a123ae1f148e740a18cee20f423c84990f120822047c0970dca0cdc041805b06b20f240b2800d00be08c414f84ad09ce) (q (ReplayFast.packedGroup 6 0x1ee4160808d8dca00ea00dc09f168601c4001801b07c209ec5a8401b813e02340388003223a006c31d841316a202cc5a980a10cd62d72059c003000e12b41f488488143298c3fa92f8803702840018a1316ba447401d800705822d1c1448b5b0c922d4c00d8c508143000c003808f0dca1eb48be9119036e448204fc08d00e2000c5af8329013e178437286dd09d22d642c282730a96036c06195ff16ae2d842ca9142813f000c00380fd16c2027c5a880b308e1027e00187e72295023603880070006156c046809f079202845ac85d501fa2d840598b5108ba116c0738b5f0eca0364a868a2116b9036604680a116b2175407e8b6101ce2d7c3b28007000601c404f80b316a2116c22e83c91686156c5a6811b01da2d542b880d90475039e0738007000601c4046809f01422d642ea80fd16c202cc5a8845d07922d0c0478419248a15e45a68b5d02262d5407690d5216e06dc3d840e79686001c0018071011a027c0508b590baa03f45b080b316a208d45a2845b0792075c0b180e7080e10642bc8b4f169a2d54b0b8a7d0b5d039e0508b590baa2d0c003800300e2023404f80fd16c202cc5a88235168a075c3a6978901b20ffc1a5834d0add036604680a116b2175407e8b6116be1d94003800300e2027c0598b5108b6114c22e83c9011e156c5a6871d02365a3406f86af04bd02ce1e4805f01760e942058413168e2d745a68b5f0582626a050c003011a027c5a180710b86090c0d3823704f602ec480984503ad023603880030bc21b9436e84e9034e09cc13d8585120215341824071811e01c404689e31691027e23885eb16a102360388003016600041718b67011a027c5d780a10dca0362050c00301660004171809f175e2d9c04680a101b311c45d983e1223902860018b67011a1f842f086dd09d209cc06180a1178204142c28589120215340eb996a8143000c003808f068a449c8a3803b113a452204fc0030166023c00082e316ce023404f85e10dca13a42569127228e256c01d409f800602cc047800105c62d9c0468471067a54345d980fd17822f143f5914a80e3001c00180b300e20a7c5b3809f069203645cb80a106a21b94a86805f0e022f045d987eb178a03d41ba40d9800e000c000808d00f20d4489398cd2135027e038829f013e2ebc5b383c90fc217843d684e9084e1d841a28bc0813f000c0598071053e2d9c0468baf01ce156c1e483890682229c43a81b102c622844af882d0002027c5d984270f6603643ae8bc1145a2eec07c8113143103665d98baf0006001c06c8b9707522f0429f8a2d17722eec2ea81d705ad036615d8079075a2ed43358758813f000c003805f01762e5c1d282c112ae2f02046c007000608fc1208bb317760be42f0805f08e62e5c1d2839905822f040a08bae80e30a7c5a44025811e0032001c08f0086000c8cc401b83e61b6c3384007800e025c0798025008e006c145808f0086664403080c303d200ae00090f10e224652012c007005602440a580610186083402182c304963a9c01283828057001c030808f0186083402193bf095a466416180050bc6080c12580f3012e05540a78251005602340da81311d5a38246e080711c5502366b8872f2fee0bb2015c007029e018404780c309f209440aa809f000a025c161802b0bc60234125881f0b121b9c6b8830e813f023c003808d016a1b749df85e3073e027a05ad22b14d60242046c00708624efa003c00700c20b0c002807308621b6c1ca93d306fe02640ce98c6800f0184161800501b2049c00384e902ae03dc04680b5072a0c14070c2b10f2a631a06cc0d9000f17842ea80610586030c002808f09ce001c37386c30e99036600282ff00c20b0c061808f09d2055c25680b506b200ac06c80490256024407b93d281b30a7c5dd8bb9178a1654119803a816b023c14f800d067603ac36180d927a60644346810f05fa17d40a1408f816a1b8404780b10002045407085f90075038636b808f0dc202d405880010076470468c919a816b1b841fc82950dae046417a408f8162000436b80e1012e1b8409293bf011e12b405a918d2352019c8d640b581c2018416180050dae4f4c05a81250dc260ac3718097039e030c0478203016204341ea813922cd043607080610586001436b93d3016a1b8c08681250dc260ac04785e3040602c400084f103a664fc2a481330a2a18dc399839b04ee46ca09fc047012104e68ce803b2312466c3e284570c3a35ac1298ca08267038404790b081c30384092c6e102ad038603086d700e604943da86e3000a0b0c1ca80e127a60dfcc6d874d2f121d4c27398c701310496092854d00c20f7c16e814b02d5049603086e301c31b5c061830501c20062003d8df0092001a070c74933960f1407084ed06e5046603682c3048a093c36b841b04760b84202410d8dc204340024115807612d40e64111827604f2086c0d9265d03768ae85fd227d00ce2ad80a3021a044419d8547007e4d9403084e901a20374013803301d61b8c1b981a10c7d04460219142821b010c2ea91428213010cbec8845127a0b8cbc587810cee5a0427d883d08f2558408490db0bc25e248a583af223904260208479034a1384ab540e5802a39d2057c22b0186011405780e502e604ac1738177061504164058a1281ff049413c40f783e619c413980050d86) (ReplayFast.packedGroup 6 0x11c03c80d7011a0184161800500e60bf418993d306f20dfc048970f024501e603c808d8dae0bf2017c0030fc219a40e8803f1a51005e0018025000e0f2400b802f05720234047845d000248dc05a8b6f082e2f7205ac02508ba5b74422940f11360cac19382bb05fe00ec4ab822d17f603fc335821a811f00fc893408d8fc2007c3f080a500c2030c002822100e6023405986d7008e023c0a982a0816717cc2d582d8811b1f840528047011a01f42f940a5808e01cc3a180b50862067203ec06105860014273807c811b018406187e1011a16ac05b8003017e08ea047c0030de21bec3db408d8fc21aac373843109d100be00b802f00061f842f488c100661c94991950d248a1074203836d022605e418599bd0a1d01e60308047006b00d41588394805f1f8407e4017805e1f8403c801701f901e601787e101fa01c6001823d020e000c2888b6f16e6117447e402f800614443f0802f083a106403885e90b1608f409e810716d62dbc5bf880d0fd62dea038c0030fc201c447e845d11822dbc5fa932304822d42038c0030a2230345f887ed181100be00187e1005e17a4019c03317fe2ff43f28bf4806700cc61387f3183500ce3f387ed183100be0018017047a041c5bf8b6f0fce2df2012c0070fc25d8c17c84710176322420983a5074600bc012803301a659f202ec2fb001900ce00185110fc217a423581290772672447e80c12139009600187e1000e00bc05d83a508e2104cbb1823d211200940748106804b000c3f080072ec6017c05d83a3047a0be46448d03006d001e0198bc5000e2ecc3f387ed0fd62f0c5dd8bc125c220342738024800f00cc5e280070fc202ec02f83a3074a00945e087e909ce2eea019c7e1005f007c07e402596922e5c5da80790131007e1ba87d506021b242da822c800f1f8404b800701fa2f12003c0030026025c3e180251776001c00f919f0db61f148d240258006004c04b802517821fac5d9825b05ae2e0c5dc859f232900963f0950d14d631b4149401f8006004c04b85c523290066103877f05d5005e001809702e1001e5dd8bc50fd21fb43f28bc1176610bc5e14003800e023c0018073002e061400f8071007a0234019802503b607640e380012c62210441b8859005e47a477590c922120194178952b31ee1b6c25c84fb23be006402e95450a461e82017c071003e001c00b8185004a076c000963110864e4c4208859106e211444d81c703b20f2422e802f05e209c415f82bd014a04ec0888979211d029601e85d7048e0ce487e81eb03de3aec75c90b9030e22aca95809d8e4654fa017c01f08ba01c40038017030a00940ed80012c62210c9c9884110b220dc0e381d9011a00f4001808f011600bc86291050bae091c2e4952b237e07a48ed84fb00da0324b06974c804b023c012808d000611c400f85eb14f100ce01d801f011a02742f5800700660286171940e813b001c0388017030a000c04781db03b200ec25a83f10dfe0002046c00700e2009400b81850002027437f808c813b01c40128007002e061400096311082236c41e921b108a224401e808f013a07040ec82e30dca00ec16084b524de04d4882917d00a207d204fc6dd2381027603880250006001c00b8185000258c442088db011e022c937808c80e301c40128ff080e3023c8cc80070072007c00b82f1276a20f4420921b10b201c40ec81c721e242c4ac1952b232a13ec085833a80e3001c9da8845127a007c8b3845500e200ec36d86e52336642c8ce407185e2503a00fc003224e007c019c0250001007e0198007007a005c0c280a3014a00fc00f883c8067000c0479147000e000c00b81c500020b8c038874d0cea5144019832f229101c63a686750006001c00b81c5000207040e3808f096a451c84d803b223a1b941b2914a80cb1c042eb91c280bb189c163402fa18a451c11391e8803f11e40018007011e436c02e9147228619ecab0801b8db6452200bc003000e006c1c2812724ea5c241b58369074e007c00b8065053e0b745b38b9705aa0b0436d8fd2802f007c00d80070006049cb8483a7073a0da41b58017083e0a7c1de8bb3172e1d3418f8bad0d864e0200fc01b000e000c0939709073a0da41b78017070a007c5d1804f005e01c4a0a80d3022d01c6039850d279608ec3a6857507b900be0038003024e5c241d3836906d60dbc1c2808f06260a1c1ca82ab045a0644c6f874d0bea1c5a00fc01b000e000c1c29275011e0bf200dc08f00e2006c04f809d014249d417e80710036027c04e80a1005e01cc00180b30a8e175428e801f26ca0c1a059c0d32ebd0286003813b05be000c047808b0f4a283c09e803d0dba1c0400682fd000221ec13889790f0201e484797772f11027600d8007013e04ec03882df0006023c357802f01161e940b7813d30b211e401d86e506ea1c0422e85c9013a1f1484781f917fe135c2a6817501e211c420984ad320e0a92017c071011e49d417e92750006023c017409f803601c4001808f004a000405982fd01421abc04f802f9cf60d440bc967d04560b0c182802f27a65bb419482970cc63142050c08f004a01c417e80b30006001c000801b05be0284b4084fb2472283c36d805c8143000c893409f8006001c047808b141e449c019c1090065006e0388007011e027c124801b169a10641428731168e)))) (q (q (ReplayFast.packedGroup 6 0x18417580130066028c2f3845104da053c06181e9012e0c84015400b8006006c2f380330026114401e8045002200b401b82c10dca002a01bc0030bce09b40a8813700e6004c3718055042200e404b86e523324ed4420883700f6020402884ad022a01bc04d402d8036179c008803716ca1b9401640118006006c00986e32332000c00d809700261b8c22885e7007a0114039803300aa07a40c281cb05c6501c422893d107a486c02f801121e645a42a0816d07a259b4035c6dd23490046001801b002611442f3803d008a43c4001801b012e004c37184510bce00f40228073006601540f4818503960b8ca03883d00be27ec00880638dba466a02fc003233e46ac87a808722f1015604b824504d609a41168151029203ec20a810103fe1ea48ca4045840e28f201ec0030036179c019801308a2011410381b904d6272401e40458006006c2f386e30066028c009845109aa501c41e921b007a09ac0f490f90006006c0098033014611442f384d5007a09ac0f4800300260bc4051803f812e00aa01ec0030036004c01986e3280e210441b883d0072025c09b803d04a20914061805100f60b0437291af235246848c786dd0a6a5fac8d8403d824e00dc5b283a702b900de00180330036004c4c980390dc6025c160832101561b743729199107a46c48d497ef234100ce00d80010066000c00380d5002606348ce4033825a006e00d8031803e000200dd1270066006c01b800705c648a442088db0076452c9378031228e1b548a4403785c612b4b4094ff0e3e48a441e80a3007e18ec25c803d09fa399473191350db6450caa196f72291006e019804500361abc05180368063001c1719229108220dc422882b007200c41e49859096a0b04471942301ca5a0403f842d071e015422f88cf12c20a9c329404580660b8c914883d11ea028c01f8045007648a442088db24de451a022c003000e1b5c27485c30dc645548b191df01ba14d41264033800e01cc03080050186011402f8033000e1b8425680270dae1b8c8b1915d00ce44fa02fd127008a017c2568431008201d48a3405fa28e001c00180610186001403980490106040c7398e850b3239ac05e86dd1cfd01160188001008a5c7a018c03100bb001c8a54037807e000c0f84031806e00c2025c9d1007500f60019140806f000c88e86e30dba1b9401b91512252454c44e914e806f447401e8037228d00f61c9912f226265b449f884726d600a201bc03d0c5a456cb7f80288063000c228911d006200dc02e81ad0146018416180c3000a0e4c17e804b072a4f4c158978100c2011c09f82e90f2a08e457483cc80974474018803701460bf402e8061058601cc1c9805f00c644bc72d808721b6012c0d9406380064474018803701460bf402f805d035a001417f83932c62211444883e7008e031403082c302ea1e54025826f2b36638202fc003223a00c401b805d035a028c1c9978080bb000c88e8031006e028c03082c300e60e4c0298e6b2252454c17e806321b606cc0f3804b808e054a01bc00d010900ce3718e850092040a018c0070dc6452a017c37706d2024a011d5eb1082236c0d4803909fa02a40b0401f8162003200cc0bb00be0e8c09f4017800617a2003c29f000d002e54190f6800f000c00387e1002e025c009801900161044130808d232a464c0fd916680174e8c001800b0a22006400b80131d4e007c3bc8b730006004c7dc8ff300e613540d582eb02ea3f94035887e803f000c00b80132326000c00b80970026002c0039195216214d42e292650f1a1e248b382f72331002e0018019000e1f8417c8c89002e004c0e4801f00461a3cb80802f00160fec18680310e861d147558dc11c56065c23540318006119c17c80730502052c168825702262954027873319b5002e0018c8908de00c464b836d0746002c01b402f8392104417e402380061f8400980230822094c697822d0ed25fc2011c7e105f2322400f8073005e095c1d1812701860b449f980230706104c1fd817b055900be0018013012e044c1f69249286e4664350823a803f0be4130825b050605e406140198032005c04b87e101fa0a3c00b8019003e000c37986f70fc21d0c04b80fd002601cc535802f00660c3c9978e290dc20b1c8cc835913ba0b1c3b8918880670eac3ab8099042a04546028c070fce2fba017c003012e19ac139932f04560bac1b585590415007e3f080070eb2007c3708025801a0bf200fc0030fc21d741d483ab06d20dac3ac950d0e86005c009800700e601741598c6d0dc219ac1e184e9013213540cf82552a6a030a00cc0030fc2005c04b8007058a4b242038019003e001400186ab12da0d5436180be803f000c00b87e1000e0b149648407003201743558013233225b404b878106aa19d434c893f108e4ed400040178006001c3f08025002e01749648003006603a43f0801f005e012c08e822100ba01e41478279051e1f842738a6b00e2117410d40798fc2018400280a5018602cc03e407189ce0abc42480030fc231b45358c0500e21b848a3818f0f16447a038c7e12a1a56ecb5e402f80ba1f840174033800601743f085e901fa00be0468032802f000c01280070fc2005c01785e900f201c45fa408d80064b2203cc0033392053400199c9228101c63f085eb08ae4472017c003025e078c0178071000a) (q (ReplayFast.packedGroup 6 0x3c00040098dca003c02686db0012012a007c00b0d1e0032005c00b001e01a2010c0730041001e003806480bf01cc081405b800e098a001c00303a10166003800303b9015e00391de801300244bd4055800e0602029c003246d01460048bfa809f00245ee404d8006001c808404b800e000c8fb404580061ef2020c007226500fe00390c88073001c8db4035800e43ea019c009064d00b6003913e8047001c7fc401d800e402200dc04300b9003e004800b0dc2028401d400b8006474c00380090052002c8cc8059008611e401c8d132fb20aec15e82bf107a210491e8333106e236c2eb82a32912058409b808b0a361d0408f914723d213ec2ff96bd0046068c14f833f06a2476c479917d0bb6240c0f282c9116a0ec4882400ba37e002c06780070006002c8cc801b001e1b948f4401b8036002401482e3004a479c01d84b906060b1c67e8ce30c565fc200dc00300120a7c014919926d653fcb4088450bfe029c44d889123ce491c181826f0646013c59d400b801202840144009803a1b8c00d8009003a00b403080c3008e001400582310dba0034012803301a600d2019c0030462162c000821d04ce0b8ca17402d8016007400d84550dca1b8ccf2800d000200ae01d82e305824ed44228841113620dc19280e305fe093c08a401b8012553c00d80008043018416180328037002400e8351009e01cc00582310056018400281530586008401684ad003600fc019c1b3006500fe0d18061018607a4161804f02a6001414f803f04421b7409893d301961ce42ff821913f643c201fc06104621b74182401b80c20dfc00d402d80c20b0c002804f012a1b749e94021800600ac004804f02a6020c00e86e300a600b403080c3000a0a7c0399229108a224401089e7005f000c8e9402180060bfc779802f004209bc06282f2805b000c035402b80060074371802b2326002c01595eb108a00241a8804f003a46642d680628057002c0048351009e0074015829f2452211401e803f034600b48df85ad013d00b6001829f00b60914007804b007607a4160802c807f000c004835100560a7c01e8039007e016c007807523a500fe00191b8807b48a442088db106e00e425885d70622522406394fe805f000c14f959b23dd00b600191d325fe13ec7778819220900ae371801c803f001c775401d8056002c2f5801f00120d44228801d325a0efc017401d805a007c004800b0bd61a9c17b8351009e01ccb11801d0dae0f5a016c003000e00ac00585eb003e0bdc0048351009e1144924802f084a00b2017d92d05ee0a6c13f83c70c26018401793ea805b0c2403b82988057007c004800b0bd611440df8eef139e109434f823a803f001c0018009001617ac1a8804f2a9e007c15c81bf1dde477c4c6829f09f600ac2568001111a5a048d3402b854a00aa00fc009001617ac1a8954f003e00ae00080138022001c00191d7000e0104af481a3108247a48e1883711b6547c00980830075007e0038009001617ac1a8804f2a9e00b409082a5005612e401d801f1ff25bec80c402d8012002c2f5954f005a0b1c013802b00020d44027801e805b0a540048073093a0674004800b0bd60d44027954f0056000400fc29f003e211400391e90b5a47aa015c007001600242f5954f0db60a7c01d82c10e1600ac41a8081201246748f4823f009500ae003883f2012007e0018007046200e405640138072344c0b085d7018e5222004c0130dca007c000802d0012000c8c94009800600ac01c803b0582002c016845308aa116c118801f07b257a4420883710b200f475287a5216201ec004805701de0274044403daf1e3812016c03b003e002c0158013005a1b8c00184b50cc206dc807958b1f8500b6001802b096a007c0058231005a062c1f886fe805b1b8c009402b801608c4030802b005a02bc006402d801608c4015802d0092001400980378dba00ce03082c3072a4f4c0708090805b000c02480610186077c083830b02560a7c5b3402b80060184009800b0462114407485db01a2077c0838193318e006e36e8394802700c4003800b0026477c051801b00c2030c06881e9027a000c003823103b9006e008800b00260054b2d884110b220dc0d1804108a6115422d813d0a0604ec00d8089064256ba00dc0072cb6210442c883703460104bc7850325fa04ec044825d00120334390807b06860af444f8ee911550056001800723ad004e00180070022002c009801523ea434477e8f010336006c8fb80530cee04ecaec821f2391006e001800705e24344ae88845127a558c36d91f2802b001c23c93a52cb64354422883d05e25fbc49e90d7002a49ac36d90d2802b001c33d90d48027001c008804100161a3c00a8013274a596c2e385350c3e387c41e88430fae140493086d70036435c3b3867d02d225bc05c4013800e000c00880130a6600ac36b91f68057000c23c805309c253da009c00700060b9c8fb82e300a60c0c47180128037001c23c8e6f266e435a009c6e123e50046003919c8017006c0058003000e004c8ce400b8066028c00d800b00220a7c015800300261b8c03080c303d20bac0e59199232643c429d804c8057000c03082eb018607a4009803e8023000c00d800b00c2030c17580050bce00cc051801300e61144136814f09aa00445b28ea711f10046001801b0016) (ReplayFast.packedGroup 3 0x3e0f4800880170bfc0024009800e030a002c0010009001e03080018002002c02593b51082004c0218009106e003c0034013801e0042004c00b00960bc400780090d1e004ccd38045004a2f0a009c00f06a2004c00880010016012c178800f008600f40164013801e012c1a8800100161a3c009400f8dca003a000c017001e0004372805c8003002c347800f001a025c37286db002e01b4005800900ae000402182eb048a00e401193b5006a07a433b84e1107a065c10740018012002c000804100b64ed423c88ae802f003c11884b902ce1b9400b84e8801f002c347802b005100260078001001200ae015800a8097))) (q (ReplayFast.packedGroup 2 0x12bc207805e801f0024002800100620124753805f095a009c8c4806723361b74001400d8dc6000e00180690006003400e40038026003c0048003014600440218015007e01649d2821d00ad004e00d801080070044021805d000a00040238153014a0044021801901be028c00f80510042000c1a88055009d) (q (ReplayFast.packedGroup 1 0x1c17540098002020c0068031001600ec004802f220a46640cb9631108a226c14f803280130a7c018800500020024024800f008618140298219095a) (ReplayFast.packedGroup 0 0x12001400080070006012401b40078012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39259 : (runProg 6 (evenMask 217) (s39259,get4 s39259 0) p39259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h82 h85 h88 h98 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3294,(R (R Z7017 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z749,Z4132,Z749,Z749⟩,⟨Z1532,(R (R Z4860 u8 8) u72 72),Z1532,Z1532⟩,⟨Z2544,Z6189,Z2544,Z2544⟩⟩,⟨⟨(R Z166 u8 8),Z3470,Z7170,(R Z166 u8 8)⟩,⟨(R u82 Z916 82),Z4362,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5154,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6345,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z496,Z3722,(R (R Z7378 u44 44) u108 108),Z496⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4600,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2134,Z5462,Z2134,Z2134⟩,⟨(R u121 Z2939 121),Z6671,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,Z3883,(R (R Z7717 u44 44) u108 108),Z669⟩,⟨(R u91 Z1392 91),(R (R Z4768 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2376 u102 102),Z5910,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3158,Z6852,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3317,(R Z7043 u98 98),(R u65 Z24 65)⟩,⟨Z768,Z4178,Z768,Z768⟩,⟨Z1548,(R (R Z4896 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2618,Z6233,Z2618,Z2618⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3564,Z7198,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z941 27),Z4404,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1801,Z5186,Z1801,Z1801⟩,⟨(R u120 Z2783 120),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3763,Z7440,(R u27 Z531 27)⟩,⟨(R u24 Z1212 24),Z4666,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2195 u44 44),Z5529,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2955 57),Z6710,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z685,(R (R Z3992 u8 8) u72 72),(R Z7755 u98 98),Z685⟩,⟨(R u91 Z1425 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,Z6012,Z2403,Z2403⟩,⟨Z3194,Z6876,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R (R Z7075 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z790,Z4232,Z790,Z790⟩,⟨(R u91 Z1585 91),Z5073,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2651,Z6276,Z2651,Z2651⟩⟩,⟨⟨Z343,Z3598,(R (R Z7273 u44 44) u108 108),Z343⟩,⟨(R u24 Z1008 24),Z4476,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5340,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2834 120),Z6586,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z582,Z3818,(R (R Z7468 u44 44) u108 108),Z582⟩,⟨(R Z1328 u18 18),Z4732,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u37 Z2291 37),Z5574,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6737,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z704,(R (R Z4023 u8 8) u72 72),(R (R Z7780 u44 44) u108 108),Z704⟩,⟨(R Z1495 u85 85),(R (R Z4810 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2434 u103 103),(R Z6064 u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3210,Z6913,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z7136 u98 98),(R u65 Z115 65)⟩,⟨Z819,Z4314,Z819,Z819⟩,⟨Z1635,Z5100,Z1635,Z1635⟩,⟨(R u120 Z2684 120),Z6316,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z460,Z3641,Z7303,Z460⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4542,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1972 37),Z5419,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z6647 u44 44) u108 108),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3860,Z7487,(R Z617 u108 108)⟩,⟨(R u27 Z1371 27),(R (R Z4750 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2342,Z5696,Z2342,Z2342⟩,⟨(R Z3103 u108 108),Z6775,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z720,Z4068,(R (R Z7827 u44 44) u108 108),Z720⟩,⟨Z1512,(R (R Z4836 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u104 Z2475 104),Z6110,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3264,Z6943,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3299 120),(R (R Z7021 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z753,Z4144,Z753,Z753⟩,⟨Z1536,(R (R Z4869 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2558,(R Z6196 u98 98),Z2558,Z2558⟩⟩,⟨⟨Z177,Z3517,Z7177,Z177⟩,⟨(R u82 Z922 82),Z4370,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1735 u38 38),Z5162,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2738 101),Z6498,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3745,(R (R Z7382 u44 44) u108 108),Z501⟩,⟨(R u21 Z1160 21),Z4616,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2140 u44 44),Z5493,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2943 121),Z6678,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,Z3890,(R (R (R Z7734 u44 44) u98 98) u108 108),Z673⟩,⟨(R u27 Z1397 27),(R (R Z4774 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u102 102),Z5966,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3172,(R (R Z6863 u44 44) u108 108),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,Z7050,(R u65 Z28 65)⟩,⟨Z773,Z4186,Z773,Z773⟩,⟨Z1553,Z4904,Z1553,Z1553⟩,⟨Z2626,Z6252,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3570,(R Z7238 u98 98),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z964 91),Z4416,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1814 u103 103),Z5199,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2792 120),(R Z6546 u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3780,(R Z7447 u98 98),(R u91 Z548 91)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4676,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R Z2217 u108 108),Z5537,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R Z6721 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z689,(R (R Z3998 u8 8) u72 72),(R Z7759 u98 98),Z689⟩,⟨(R u91 Z1429 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,Z6020,Z2409,Z2409⟩,⟨Z3198,Z6881,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3382,(R Z7118 u98 98),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z799 u8 8),Z4248,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),Z5082,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,Z6284,Z2661,Z2661⟩⟩,⟨⟨(R Z352 u103 103),Z3613,(R (R Z7277 u44 44) u108 108),(R Z352 u103 103)⟩,⟨Z1025,Z4488,Z1025,Z1025⟩,⟨(R u37 Z1883 37),Z5354,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2841 120),(R (R Z6629 u44 44) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z592,Z3823,(R (R Z7472 u44 44) u108 108),Z592⟩,⟨(R u82 Z1344 82),(R (R Z4736 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2307 101),Z5579,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6743,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z708,(R (R Z4032 u8 8) u72 72),Z7786,Z708⟩,⟨Z1500,(R (R Z4815 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2445,(R (R Z6074 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3233,(R Z6922 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R (R Z7152 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R Z827 u72 72),Z4324,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1648,Z5115,Z1648,Z1648⟩,⟨Z2688,Z6325,Z2688,Z2688⟩⟩,⟨⟨Z472,Z3649,Z7344,Z472⟩,⟨(R u21 Z1104 21),Z4550,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5426,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2918 57),(R (R Z6651 u44 44) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z639 u5 5),Z3864,(R Z7691 u98 98),(R Z639 u5 5)⟩,⟨(R u91 Z1379 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z5741,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3112 57),Z6782,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,Z4084,(R (R Z7831 u44 44) u108 108),Z724⟩,⟨Z1517,(R (R Z4846 u8 8) u72 72),Z1517,Z1517⟩,⟨(R Z2484 u108 108),Z6134,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3270,(R (R Z6985 u44 44) u108 108),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3304 120),Z7026,(R u1 Z16 1)⟩,⟨Z758,Z4152,Z758,Z758⟩,⟨Z1540,(R (R Z4881 u8 8) u72 72),Z1540,Z1540⟩,⟨(R u82 Z2574 82),(R (R Z6208 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨(R Z188 u72 72),Z3524,Z7182,(R Z188 u72 72)⟩,⟨(R u82 Z930 82),Z4380,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1774,Z5175,Z1774,Z1774⟩,⟨Z2758,Z6509,Z2758,Z2758⟩⟩,⟨⟨Z507,Z3750,Z7387,Z507⟩,⟨(R (R Z1195 u85 85) u88 88),Z4632,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5509,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z6688,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,(R (R Z3978 u8 8) u72 72),(R Z7738 u98 98),Z677⟩,⟨(R u27 Z1401 27),(R (R Z4781 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2386,Z5986,Z2386,Z2386⟩,⟨Z3178,(R (R Z6867 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R Z7058 u98 98),(R u65 Z32 65)⟩,⟨Z777,Z4204,Z777,Z777⟩,⟨(R u27 Z1560 27),Z4970,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,(R (R Z6265 u44 44) u108 108),Z2641,Z2641⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3577,(R (R (R Z7250 u44 44) u98 98) u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨(R u91 Z973 91),Z4436,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1822,Z5282,Z1822,Z1822⟩,⟨Z2817,(R Z6556 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z557 91),Z3789,(R Z7451 u98 98),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4700,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z5545,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z6726,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z694,(R (R Z4006 u8 8) u72 72),(R Z7764 u98 98),Z694⟩,⟨Z1450,(R (R Z4801 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2418,Z6030,Z2418,Z2418⟩,⟨Z3202,Z6895,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3388,Z7124,Z88⟩,⟨Z804,Z4272,Z804,Z804⟩,⟨Z1606,Z5088,Z1606,Z1606⟩,⟨(R Z2670 u56 56),Z6289,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3618,Z7282,(R u1 Z417 1)⟩,⟨Z1035,Z4512,Z1035,Z1035⟩,⟨(R u101 Z1899 101),Z5371,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2858 u103 103),(R (R Z6637 u44 44) u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z603,Z3833,Z7476,Z603⟩,⟨(R u82 Z1350 82),(R (R Z4740 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2316 101),Z5605,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3075 u44 44),(R (R Z6757 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z712,(R (R Z4044 u8 8) u72 72),(R (R Z7819 u44 44) u108 108),Z712⟩,⟨Z1504,(R (R Z4820 u8 8) u72 72),Z1504,Z1504⟩,⟨(R (R Z2460 u40 40) u44 44),Z6080,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3245,Z6927,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3447,(R (R Z7156 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4334,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1656 u88 88),Z5132,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2693,Z6334,Z2693,Z2693⟩⟩,⟨⟨Z481,Z3665,(R (R (R Z7355 u44 44) u98 98) u108 108),Z481⟩,⟨(R u24 Z1111 24),Z4564,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u121 Z2100 121),Z5432,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),Z6658,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z644 u5 5),Z3874,(R Z7696 u98 98),(R Z644 u5 5)⟩,⟨(R u91 Z1383 91),(R (R Z4758 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,Z5774,Z2356,Z2356⟩,⟨(R u121 Z3137 121),Z6792,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z728,Z4100,Z7838,Z728⟩,⟨Z1521,(R (R Z4850 u8 8) u72 72),Z1521,Z1521⟩,⟨(R u57 Z2499 57),(R (R Z6144 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3277,(R (R (R Z6994 u44 44) u98 98) u108 108),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3308 120),Z7035,(R u65 Z20 65)⟩,⟨Z763,Z4162,Z763,Z763⟩,⟨Z1544,(R (R Z4887 u8 8) u72 72),Z1544,Z1544⟩,⟨(R Z2588 u98 98),Z6222,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z192 u72 72),Z3547,(R Z7192 u98 98),(R Z192 u72 72)⟩,⟨(R u82 Z934 82),Z4392,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1789,Z5180,Z1789,Z1789⟩,⟨(R (R Z2777 u38 38) u56 56),Z6518,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z511,Z3757,(R Z7434 u98 98),Z511⟩,⟨(R Z1199 u88 88),Z4652,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5516,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),Z6702,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z681,(R (R Z3984 u8 8) u72 72),(R (R (R Z7751 u44 44) u98 98) u108 108),Z681⟩,⟨(R u91 Z1421 91),(R (R Z4785 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,(R (R Z6004 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3187,Z6872,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,Z7066,(R u1 Z36 1)⟩,⟨Z783,Z4212,Z783,Z783⟩,⟨(R u27 Z1571 27),Z5066,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2646,Z6270,Z2646,Z2646⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3591,(R (R Z7258 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z982 91),Z4464,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1850 104),Z5335,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2828 u56 56),(R (R Z6573 u44 44) u108 108),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z570,Z3813,Z7456,Z570⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4724,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2284 37),Z5550,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2998,Z6730,Z2998,Z2998⟩⟩,⟨⟨Z700,(R (R Z4016 u8 8) u72 72),(R (R Z7776 u44 44) u108 108),Z700⟩,⟨Z1470,(R (R Z4805 u8 8) u72 72),Z1470,Z1470⟩,⟨(R Z2429 u103 103),Z6044,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3206,(R Z6907 u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,(R Z7131 u98 98),(R u1 Z92 1)⟩,⟨Z810,Z4292,Z810,Z810⟩,⟨Z1622,Z5093,Z1622,Z1622⟩,⟨(R u120 Z2678 120),(R Z6310 u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3633,Z7296,(R u65 Z443 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4526,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5379,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u120 Z2890 120),(R (R Z6642 u44 44) u108 108),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z613 u108 108),Z3840,Z7481,(R Z613 u108 108)⟩,⟨Z1356,(R (R Z4744 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2325,Z5662,Z2325,Z2325⟩,⟨(R Z3099 u108 108),Z6763,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z716,Z4054,(R (R Z7823 u44 44) u108 108),Z716⟩,⟨Z1508,(R (R Z4825 u8 8) u72 72),Z1508,Z1508⟩,⟨Z2465,Z6090,Z2465,Z2465⟩,⟨Z3259,(R (R Z6939 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z161,Z3463,Z7163,Z161⟩,⟨(R u82 Z910 82),Z4344,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5147,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2708 37),Z6340,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z485,Z3708,(R Z7359 u98 98),Z485⟩,⟨(R u82 Z1140 82),Z4584,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2112,Z5447,Z2112,Z2112⟩,⟨(R u121 Z2934 121),Z6665,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z657,Z3879,(R (R Z7713 u44 44) u108 108),Z657⟩,⟨(R u91 Z1388 91),(R (R Z4762 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,Z5786,Z2367,Z2367⟩,⟨(R u121 Z3144 121),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z738,Z4120,Z7844,Z738⟩,⟨Z1527,(R (R Z4854 u8 8) u72 72),Z1527,Z1527⟩,⟨(R u121 Z2529 121),Z6162,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3289 u56 56),(R Z7000 u98 98),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3295 120),(R (R Z7018 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z750,Z4134,Z750,Z750⟩,⟨Z1533,(R (R Z4862 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2547,Z6190,Z2547,Z2547⟩⟩,⟨⟨(R Z167 u8 8),Z3472,Z7171,(R Z167 u8 8)⟩,⟨(R u82 Z918 82),Z4364,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1726,Z5155,Z1726,Z1726⟩,⟨(R u101 Z2729 101),Z6346,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z497,Z3724,(R (R Z7379 u44 44) u108 108),Z497⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4604,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2135,Z5463,Z2135,Z2135⟩,⟨(R u121 Z2940 121),Z6672,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,Z3886,Z7718,Z670⟩,⟨(R u91 Z1393 91),(R (R Z4769 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2377 u102 102),Z5954,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3160,Z6853,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3318,(R (R Z7046 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z770,Z4180,Z770,Z770⟩,⟨Z1549,(R (R Z4901 u8 8) u72 72),Z1549,Z1549⟩,⟨Z2619,Z6234,Z2619,Z2619⟩⟩,⟨⟨Z247,Z3566,Z7199,Z247⟩,⟨(R u27 Z945 27),Z4410,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,Z5190,Z1811,Z1811⟩,⟨Z2784,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z541 91),Z3764,Z7442,(R u91 Z541 91)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4668,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2207,Z5530,Z2207,Z2207⟩,⟨(R u57 Z2956 57),Z6713,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z686,(R (R Z3994 u8 8) u72 72),(R Z7756 u98 98),Z686⟩,⟨(R u91 Z1426 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,Z6014,Z2404,Z2404⟩,⟨Z3195,Z6877,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3376,Z7078,(R u1 Z44 1)⟩,⟨Z793,Z4242,Z793,Z793⟩,⟨(R u91 Z1586 91),Z5076,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2655,Z6277,Z2655,Z2655⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3602,(R (R Z7274 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1013 u18 18),Z4478,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1879 37),Z5341,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2836 120),Z6590,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3820,(R (R Z7469 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R Z1329 u18 18),(R (R Z4733 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u37 Z2294 37),Z5575,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6738 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z705,(R (R Z4024 u8 8) u72 72),(R (R Z7781 u44 44) u108 108),Z705⟩,⟨Z1496,(R (R Z4811 u8 8) u72 72),Z1496,Z1496⟩,⟨Z2435,Z6066,Z2435,Z2435⟩,⟨Z3211,Z6914,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R (R Z7138 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z822,Z4316,Z822,Z822⟩,⟨Z1636,Z5101,Z1636,Z1636⟩,⟨(R u120 Z2685 120),(R (R Z6321 u44 44) u108 108),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z462,Z3642,Z7304,Z462⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4544,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1973 37),Z5421,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z6648 u44 44) u108 108),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z618,Z3861,Z7488,Z618⟩,⟨(R u27 Z1372 27),(R (R Z4751 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z5714,Z2345,Z2345⟩,⟨Z3105,Z6776,Z3105,Z3105⟩⟩,⟨⟨Z721,Z4072,(R (R Z7828 u44 44) u108 108),Z721⟩,⟨Z1513,(R (R Z4838 u8 8) u72 72),Z1513,Z1513⟩,⟨(R u104 Z2476 104),Z6112,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3265,Z6944,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3301 120),Z7022,(R u1 Z10 1)⟩,⟨Z754,Z4146,Z754,Z754⟩,⟨Z1537,(R (R Z4874 u8 8) u72 72),Z1537,Z1537⟩,⟨(R Z2563 u18 18),(R (R Z6205 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩⟩,⟨⟨Z181,Z3519,(R Z7178 u98 98),Z181⟩,⟨(R u82 Z924 82),Z4372,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1737 u38 38),Z5165,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z6505 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z503,Z3746,Z7383,Z503⟩,⟨(R u21 Z1164 21),Z4620,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2150,Z5506,Z2150,Z2150⟩,⟨(R u121 Z2944 121),Z6680,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,Z3891,(R Z7735 u98 98),Z674⟩,⟨(R u27 Z1398 27),(R (R Z4775 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z5969,Z2382,Z2382⟩,⟨Z3173,(R (R Z6864 u44 44) u108 108),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,Z7051,(R u65 Z29 65)⟩,⟨Z774,Z4188,Z774,Z774⟩,⟨(R u27 Z1554 27),Z4906,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2630,(R Z6256 u98 98),Z2630,Z2630⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3572,(R (R Z7241 u44 44) u108 108),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z967 91),Z4424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1817 u103 103),Z5214,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2794 120),(R Z6548 u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3784,(R Z7448 u98 98),(R u91 Z550 91)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4684,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R Z2219 u108 108),Z5539,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),Z6722,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z690,(R (R Z4000 u8 8) u72 72),(R Z7760 u98 98),Z690⟩,⟨(R u91 Z1430 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2412,Z6022,Z2412,Z2412⟩,⟨Z3199,Z6882,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7119,(R u65 Z66 65)⟩,⟨(R Z801 u8 8),Z4250,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),Z5083,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2662,Z6285,Z2662,Z2662⟩⟩,⟨⟨Z406,Z3614,Z7278,Z406⟩,⟨(R u82 Z1029 82),Z4492,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1885 37),Z5361,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2845,(R (R Z6632 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z593,Z3824,(R (R Z7473 u44 44) u108 108),Z593⟩,⟨Z1345,(R (R Z4737 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u101 Z2310 101),Z5580,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,Z6746,Z3052,Z3052⟩⟩,⟨⟨Z709,(R (R Z4038 u8 8) u72 72),Z7791,Z709⟩,⟨Z1501,(R (R Z4816 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2451,(R (R Z6075 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3234,Z6923,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3441,(R (R Z7153 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z828 u72 72),Z4326,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1651,Z5116,Z1651,Z1651⟩,⟨(R u120 Z2690 120),Z6328,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z475,Z3653,(R (R Z7346 u44 44) u108 108),Z475⟩,⟨(R u21 Z1105 21),Z4552,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u57 Z2067 57),Z5428,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),(R (R Z6652 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z640 u5 5),Z3866,(R Z7693 u98 98),(R Z640 u5 5)⟩,⟨(R u91 Z1380 91),(R (R Z4755 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z5746,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),(R Z6783 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z725,Z4088,(R (R Z7832 u44 44) u108 108),Z725⟩,⟨Z1518,(R (R Z4847 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u57 Z2490 57),(R (R Z6141 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,Z6986,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3305 120),Z7027,(R u1 Z17 1)⟩,⟨Z759,Z4154,Z759,Z759⟩,⟨Z1541,(R (R Z4882 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u82 Z2580 82),Z6209,(R u82 Z2580 82),(R u82 Z2580 82)⟩⟩,⟨⟨(R Z189 u72 72),Z3525,Z7184,(R Z189 u72 72)⟩,⟨(R u82 Z931 82),Z4382,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1775,Z5176,Z1775,Z1775⟩,⟨Z2771,Z6512,Z2771,Z2771⟩⟩,⟨⟨Z508,Z3752,Z7392,Z508⟩,⟨(R (R Z1196 u85 85) u88 88),Z4640,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2166 u108 108),Z5510,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2948 57),Z6690,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z678,(R (R Z3979 u8 8) u72 72),(R (R (R Z7748 u44 44) u98 98) u108 108),Z678⟩,⟨(R u27 Z1402 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2387,(R Z5990 u98 98),Z2387,Z2387⟩,⟨Z3180,(R (R Z6868 u44 44) u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3351,Z7059,(R u65 Z33 65)⟩,⟨Z778,Z4206,Z778,Z778⟩,⟨(R u27 Z1565 27),Z4992,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2642,(R (R Z6266 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3578,(R Z7251 u98 98),(R (R Z297 u72 72) u102 102)⟩,⟨(R u91 Z977 91),Z4440,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1828,Z5327,Z1828,Z1828⟩,⟨Z2823,(R Z6562 u98 98),Z2823,Z2823⟩⟩,⟨⟨(R u91 Z558 91),Z3799,(R Z7452 u98 98),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4704,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,Z5546,Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z6727,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z695,(R (R Z4008 u8 8) u72 72),(R Z7765 u98 98),Z695⟩,⟨(R u21 Z1455 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2421,Z6038,Z2421,Z2421⟩,⟨Z3203,Z6901,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3390,Z7126,(R u1 Z89 1)⟩,⟨Z806,Z4276,Z806,Z806⟩,⟨(R u24 Z1614 24),Z5089,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2672 u56 56),Z6290,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,Z7289,(R u65 Z434 65)⟩,⟨(R Z1040 u88 88),Z4516,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1901 101),Z5372,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2886 120),(R (R Z6638 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z605,Z3835,Z7477,Z605⟩,⟨(R u82 Z1351 82),(R (R Z4741 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2317 101),Z5607,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3076 u44 44),Z6760,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z713,(R (R Z4046 u8 8) u72 72),(R (R Z7820 u44 44) u108 108),Z713⟩,⟨Z1505,(R (R Z4821 u8 8) u72 72),Z1505,Z1505⟩,⟨(R (R Z2461 u40 40) u44 44),Z6082,(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3247,Z6928,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z139,Z3449,(R (R Z7157 u44 44) u108 108),Z139⟩,⟨(R u21 (R u1 Z849 1) 21),Z4338,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1657 u88 88),Z5133,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2697,Z6336,Z2697,Z2697⟩⟩,⟨⟨Z482,Z3666,(R Z7356 u98 98),Z482⟩,⟨Z1115,Z4568,Z1115,Z1115⟩,⟨(R u121 Z2102 121),Z5435,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),Z6660,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z3875,(R (R Z7698 u44 44) u108 108),Z645⟩,⟨(R u91 Z1384 91),(R (R Z4759 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2359,Z5776,Z2359,Z2359⟩,⟨(R u121 Z3138 121),(R (R Z6832 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z732,Z4104,Z7839,Z732⟩,⟨Z1524,(R (R Z4851 u8 8) u72 72),Z1524,Z1524⟩,⟨(R u121 Z2516 121),Z6146,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,(R Z6995 u98 98),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3309,Z7037,(R u65 Z21 65)⟩,⟨Z764,Z4164,Z764,Z764⟩,⟨Z1545,(R (R Z4888 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2594,Z6229,Z2594,Z2594⟩⟩,⟨⟨(R Z193 u72 72),Z3550,(R (R Z7195 u44 44) u108 108),(R Z193 u72 72)⟩,⟨(R u82 Z935 82),Z4396,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1791,Z5182,Z1791,Z1791⟩,⟨(R (R Z2779 u38 38) u56 56),Z6525,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z512,Z3758,Z7435,Z512⟩,⟨(R u24 Z1202 24),Z4656,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2170,Z5518,Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z6704,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z682,(R (R Z3986 u8 8) u72 72),(R (R (R Z7752 u44 44) u98 98) u108 108),Z682⟩,⟨(R u91 Z1422 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2394,Z6005,Z2394,Z2394⟩,⟨Z3188,Z6873,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,Z7067,(R u1 Z37 1)⟩,⟨Z784,Z4220,Z784,Z784⟩,⟨(R u27 Z1572 27),Z5067,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2647,Z6272,Z2647,Z2647⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3593,Z7259,(R (R Z323 u5 5) u8 8)⟩,⟨Z989,Z4468,Z989,Z989⟩,⟨(R u104 Z1851 104),Z5337,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2829 u56 56),(R (R Z6575 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z576,Z3814,Z7458,Z576⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4726,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),Z5566,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6731,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z701,(R (R Z4018 u8 8) u72 72),(R (R Z7777 u44 44) u108 108),Z701⟩,⟨Z1476,(R (R Z4806 u8 8) u72 72),Z1476,Z1476⟩,⟨(R Z2430 u103 103),Z6058,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3207,Z6908,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R Z7133 u98 98),(R u1 Z99 1)⟩,⟨Z813,Z4304,Z813,Z813⟩,⟨(R u24 Z1623 24),Z5095,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u120 Z2679 120),(R Z6312 u98 98),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3635,(R (R Z7300 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4528,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z5403,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6644 u44 44) u108 108),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3854,Z7484,(R Z614 u108 108)⟩,⟨(R u27 Z1363 27),(R (R Z4745 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2329,Z5674,Z2329,Z2329⟩,⟨Z3100,Z6768,Z3100,Z3100⟩⟩,⟨⟨Z717,Z4056,(R (R Z7824 u44 44) u108 108),Z717⟩,⟨Z1509,(R (R Z4826 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u104 Z2469 104),Z6092,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3260,Z6940,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3465,Z7165,(R Z162 u8 8)⟩,⟨(R u82 Z911 82),Z4352,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5150,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6341,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z486,Z3713,(R Z7361 u98 98),Z486⟩,⟨Z1141,Z4588,Z1141,Z1141⟩,⟨Z2117,Z5452,Z2117,Z2117⟩,⟨(R u121 Z2935 121),Z6666,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z665,Z3880,(R (R Z7714 u44 44) u108 108),Z665⟩,⟨(R u91 Z1389 91),(R (R Z4765 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2368,Z5854,Z2368,Z2368⟩,⟨(R u121 Z3149 121),(R (R Z6849 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z739,Z4122,Z739,Z739⟩,⟨Z1528,(R (R Z4856 u8 8) u72 72),Z1528,Z1528⟩,⟨(R u121 Z2532 121),Z6166,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3290 u56 56),(R (R Z7002 u44 44) u108 108),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3297,(R (R Z7019 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z751,Z4140,Z751,Z751⟩,⟨Z1534,(R (R Z4866 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2553,(R Z6193 u98 98),Z2553,Z2553⟩⟩,⟨⟨Z175,Z3512,Z7172,Z175⟩,⟨(R u82 Z920 82),Z4366,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1733 u38 38),Z5159,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2732 101),Z6348,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z498,Z3742,(R (R Z7380 u44 44) u108 108),Z498⟩,⟨(R u24 Z1154 24),Z4612,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2137,Z5481,Z2137,Z2137⟩,⟨(R u121 Z2941 121),Z6674,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,Z3887,Z7719,Z671⟩,⟨(R u27 Z1395 27),(R (R Z4770 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u102 102),Z5958,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3166,Z6854,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3320,Z7047,(R u65 Z26 65)⟩,⟨Z771,Z4182,Z771,Z771⟩,⟨Z1551,(R (R Z4902 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2621,Z6249,Z2621,Z2621⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3568,Z7200,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z947 27),Z4412,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1812 u103 103),Z5191,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2788,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z544 91),Z3775,(R Z7444 u98 98),(R u91 Z544 91)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4670,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2211,Z5532,Z2211,Z2211⟩,⟨(R u121 Z2973 121),Z6715,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z687,(R (R Z3995 u8 8) u72 72),(R Z7757 u98 98),Z687⟩,⟨(R u91 Z1427 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,Z6016,Z2406,Z2406⟩,⟨Z3196,Z6879,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,Z7079,(R u65 Z62 65)⟩,⟨Z796,Z4244,Z796,Z796⟩,⟨(R u91 Z1590 91),Z5078,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2656,Z6278,Z2656,Z2656⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3603,(R (R Z7275 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u82 Z1018 82),Z4480,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1880 37),Z5350,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2837 120),Z6594,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z589 u44 44),Z3821,(R (R Z7470 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1330,(R (R Z4734 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u37 Z2296 37),Z5576,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6741 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,(R (R Z4026 u8 8) u72 72),Z7783,Z706⟩,⟨(R Z1498 u85 85),(R (R Z4812 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2438,Z6068,Z2438,Z2438⟩,⟨Z3219,Z6917,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,Z7140,(R u65 Z117 65)⟩,⟨(R Z824 u72 72),Z4320,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1642,Z5103,Z1642,Z1642⟩,⟨(R u120 Z2686 120),(R (R Z6323 u44 44) u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z463,Z3644,Z7306,Z463⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4546,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1974 37),Z5422,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6649 u44 44) u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z621,Z3862,(R Z7688 u98 98),Z621⟩,⟨(R u27 Z1377 27),(R (R Z4752 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2348,Z5715,Z2348,Z2348⟩,⟨(R u57 Z3106 57),Z6777,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z722,Z4076,(R (R Z7829 u44 44) u108 108),Z722⟩,⟨Z1514,(R (R Z4840 u8 8) u72 72),Z1514,Z1514⟩,⟨Z2477,Z6126,Z2477,Z2477⟩,⟨Z3267,(R Z6982 u98 98),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3302,Z7023,(R u1 Z11 1)⟩,⟨Z755,Z4148,Z755,Z755⟩,⟨Z1538,(R (R Z4875 u8 8) u72 72),Z1538,Z1538⟩,⟨(R Z2565 u18 18),(R (R Z6206 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩⟩,⟨⟨Z182,Z3521,Z7179,Z182⟩,⟨(R u82 Z927 82),Z4374,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1765,Z5171,Z1765,Z1765⟩,⟨(R Z2748 u85 85),(R (R Z6507 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z504,Z3747,Z7384,Z504⟩,⟨Z1193,Z4624,Z1193,Z1193⟩,⟨Z2162,Z5507,Z2162,Z2162⟩,⟨(R u121 Z2945 121),Z6682,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z675,(R (R Z3974 u8 8) u72 72),(R Z7736 u98 98),Z675⟩,⟨(R u27 Z1399 27),(R (R Z4776 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2383,Z5970,Z2383,Z2383⟩,⟨Z3174,(R (R Z6865 u44 44) u108 108),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z7052,(R u65 Z30 65)⟩,⟨Z775,Z4194,Z775,Z775⟩,⟨(R u27 Z1558 27),Z4963,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z6257,Z2632,Z2632⟩⟩,⟨⟨(R Z294 u72 72),Z3574,Z7242,(R Z294 u72 72)⟩,⟨(R u91 Z970 91),Z4428,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨(R Z2804 u102 102),(R Z6552 u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z554 91),Z3786,(R Z7449 u98 98),(R u91 Z554 91)⟩,⟨Z1254,Z4688,Z1254,Z1254⟩,⟨(R Z2220 u108 108),Z5540,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z6724 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z691,(R (R Z4002 u8 8) u72 72),(R Z7761 u98 98),Z691⟩,⟨Z1446,(R (R Z4799 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2414,Z6026,Z2414,Z2414⟩,⟨Z3200,Z6883,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3385,(R (R Z7121 u44 44) u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z802 u8 8),Z4252,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1597 91),Z5085,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2663,Z6286,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z408 1),Z3615,Z7279,(R u1 Z408 1)⟩,⟨(R u82 Z1030 82),Z4504,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5362,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2847,(R (R Z6633 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z596,Z3825,Z7474,Z596⟩,⟨Z1346,(R (R Z4738 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u101 Z2311 101),Z5584,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3073 u44 44),Z6747,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z710,(R (R Z4040 u8 8) u72 72),Z7796,Z710⟩,⟨Z1502,(R (R Z4817 u8 8) u72 72),Z1502,Z1502⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R Z6076 u44 44) u108 108),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3237,(R (R Z6925 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3443,(R (R Z7154 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z829 u72 72),Z4328,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1653 u88 88),Z5127,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u120 Z2691 120),Z6329,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z478,Z3661,Z7347,Z478⟩,⟨(R u24 Z1109 24),Z4556,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u121 Z2093 121),Z5429,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2927 57),Z6656,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z642 u5 5),Z3868,(R Z7694 u98 98),(R Z642 u5 5)⟩,⟨(R u91 Z1381 91),(R (R Z4756 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z5751,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z6786 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z726,Z4092,Z7836,Z726⟩,⟨Z1519,(R (R Z4848 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u57 Z2493 57),(R (R Z6142 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3274,Z6988,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3306,Z7028,(R (R u1 Z18 1) u5 5)⟩,⟨Z760,Z4156,Z760,Z760⟩,⟨Z1542,(R (R Z4884 u8 8) u72 72),Z1542,Z1542⟩,⟨(R u82 Z2582 82),Z6212,(R u82 Z2582 82),(R u82 Z2582 82)⟩⟩,⟨⟨(R Z190 u72 72),Z3545,Z7187,(R Z190 u72 72)⟩,⟨(R u82 Z932 82),Z4384,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1787,Z5177,Z1787,Z1787⟩,⟨(R (R Z2774 u38 38) u56 56),Z6513,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z509,Z3754,Z7394,Z509⟩,⟨(R (R Z1197 u85 85) u88 88),Z4644,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5511,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),Z6694,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z679,(R (R Z3980 u8 8) u72 72),(R (R (R Z7749 u44 44) u98 98) u108 108),Z679⟩,⟨(R u27 Z1403 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z5994,Z2388,Z2388⟩,⟨Z3181,Z6870,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R (R Z7061 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z780,Z4208,Z780,Z780⟩,⟨(R u27 Z1566 27),Z5061,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2644,(R (R Z6268 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨Z300,Z3579,(R Z7254 u98 98),Z300⟩,⟨(R u91 Z979 91),Z4444,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1834,Z5329,Z1834,Z1834⟩,⟨Z2824,(R Z6566 u98 98),Z2824,Z2824⟩⟩,⟨⟨Z560,Z3810,(R (R Z7454 u44 44) u108 108),Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4708,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2278 37),Z5548,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z6728,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z698,(R (R Z4012 u8 8) u72 72),(R Z7767 u98 98),Z698⟩,⟨(R u21 Z1461 21),(R (R Z4803 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2424,Z6040,Z2424,Z2424⟩,⟨Z3204,Z6902,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,(R Z7128 u98 98),(R u1 Z90 1)⟩,⟨Z807,Z4280,Z807,Z807⟩,⟨(R u24 Z1620 24),Z5090,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u120 Z2674 120),Z6292,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3620,Z7291,(R u65 Z437 65)⟩,⟨(R u21 Z1044 21),Z4520,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1902 101),Z5376,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2887 120),(R (R Z6639 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z608,Z3837,Z7478,Z608⟩,⟨Z1352,(R (R Z4742 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u101 Z2320 101),Z5641,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3077 u44 44),Z6761,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z714,(R (R Z4048 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),Z714⟩,⟨Z1506,(R (R Z4823 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u104 Z2463 104),Z6084,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3257,Z6935,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7160,Z141⟩,⟨(R u82 (R u65 Z859 65) 82),Z4340,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1658 u88 88),Z5135,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2700,Z6337,Z2700,Z2700⟩⟩,⟨⟨Z483,Z3668,(R Z7357 u98 98),Z483⟩,⟨(R u82 Z1138 82),Z4572,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u121 Z2106 121),Z5441,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),Z6662,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,Z3876,Z7699,Z647⟩,⟨(R u91 Z1385 91),(R (R Z4760 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2361,Z5780,Z2361,Z2361⟩,⟨(R u121 Z3142 121),Z6835,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z733,Z4112,Z7841,Z733⟩,⟨Z1525,(R (R Z4852 u8 8) u72 72),Z1525,Z1525⟩,⟨(R u121 Z2519 121),Z6154,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3283,(R Z6998 u98 98),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3310 120),Z7038,(R u65 Z22 65)⟩,⟨Z765,Z4168,Z765,Z765⟩,⟨Z1546,(R (R Z4892 u8 8) u72 72),Z1546,Z1546⟩,⟨Z2600,Z6230,Z2600,Z2600⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3551,Z7196,(R u101 (R u65 Z227 65) 101)⟩,⟨Z936,Z4400,Z936,Z936⟩,⟨Z1799,Z5184,Z1799,Z1799⟩,⟨(R u120 Z2780 120),Z6526,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3760,(R (R Z7437 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u24 Z1203 24),Z4662,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2181,Z5519,Z2181,Z2181⟩,⟨(R u57 Z2953 57),Z6706,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z683,(R (R Z3988 u8 8) u72 72),(R (R (R Z7753 u44 44) u98 98) u108 108),Z683⟩,⟨(R u91 Z1423 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2395,Z6006,Z2395,Z2395⟩,⟨Z3192,Z6874,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,Z7071,(R u1 Z39 1)⟩,⟨Z787,Z4224,Z787,Z787⟩,⟨(R u91 Z1580 91),Z5071,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2649,Z6273,Z2649,Z2649⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3595,Z7261,(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z995 24),Z4470,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1854,Z5338,Z1854,Z1854⟩,⟨(R Z2830 u56 56),(R (R Z6576 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z577,Z3816,Z7459,Z577⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4728,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2287 37),Z5567,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6732,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z702,(R (R Z4020 u8 8) u72 72),(R (R Z7778 u44 44) u108 108),Z702⟩,⟨Z1483,(R (R Z4807 u8 8) u72 72),Z1483,Z1483⟩,⟨(R Z2432 u103 103),Z6060,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3208,(R (R Z6910 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3418,(R Z7134 u98 98),(R u1 Z100 1)⟩,⟨Z815,Z4308,Z815,Z815⟩,⟨(R u24 Z1626 24),Z5097,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u120 Z2680 120),Z6313,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z455,Z3637,Z7301,Z455⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4532,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z5405,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z6645 u44 44) u108 108),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z615 u108 108),Z3858,Z7485,(R Z615 u108 108)⟩,⟨(R u27 Z1367 27),(R (R Z4748 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2335,Z5675,Z2335,Z2335⟩,⟨(R Z3101 u108 108),(R (R Z6772 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z718,Z4062,(R (R Z7825 u44 44) u108 108),Z718⟩,⟨Z1510,(R (R Z4827 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u104 Z2470 104),Z6094,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3262,Z6941,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3467,Z7168,(R Z163 u8 8)⟩,⟨(R u82 Z913 82),Z4358,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5151,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2712 37),Z6342,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z488,Z3716,(R (R Z7363 u44 44) u108 108),Z488⟩,⟨(R (R Z1145 u85 85) u88 88),Z4592,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2122,Z5454,Z2122,Z2122⟩,⟨(R u121 Z2937 121),Z6669,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z666,Z3881,(R (R Z7715 u44 44) u108 108),Z666⟩,⟨(R u91 Z1390 91),(R (R Z4766 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,Z5890,Z2371,Z2371⟩,⟨(R u121 Z3150 121),Z6850,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z742,Z4124,Z742,Z742⟩,⟨Z1529,(R (R Z4857 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2537,Z6169,Z2537,Z2537⟩,⟨(R u120 Z3292 120),Z7003,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z3298 120),(R (R Z7020 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z752,Z4142,Z752,Z752⟩,⟨Z1535,(R (R Z4867 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2555,(R Z6194 u98 98),Z2555,Z2555⟩⟩,⟨⟨Z176,Z3515,Z7173,Z176⟩,⟨(R u82 Z921 82),Z4368,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1734 u38 38),Z5160,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2734 101),Z6497,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z499,Z3743,(R (R Z7381 u44 44) u108 108),Z499⟩,⟨(R u24 Z1158 24),Z4614,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2138 u44 44),Z5487,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2942 121),Z6676,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,Z3888,Z7727,Z672⟩,⟨(R u27 Z1396 27),(R (R Z4773 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u102 102),Z5965,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3170,Z6855,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,Z7049,(R u65 Z27 65)⟩,⟨Z772,Z4184,Z772,Z772⟩,⟨Z1552,(R (R Z4903 u8 8) u72 72),Z1552,Z1552⟩,⟨Z2623,Z6250,Z2623,Z2623⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3569,Z7201,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z954 27),Z4414,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1813 u103 103),Z5192,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2790 120),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3776,(R (R (R Z7446 u44 44) u98 98) u108 108),(R u91 Z546 91)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4672,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2214,Z5536,Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z6720,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z688,(R (R Z3996 u8 8) u72 72),(R Z7758 u98 98),Z688⟩,⟨(R u91 Z1428 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,Z6018,Z2407,Z2407⟩,⟨Z3197,Z6880,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,Z7081,(R u65 Z63 65)⟩,⟨(R Z798 u8 8),Z4246,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1591 91),Z5079,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2657,Z6282,Z2657,Z2657⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3604,(R (R Z7276 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨(R u82 Z1019 82),Z4484,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1882 37),Z5352,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2839 120),Z6598,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z590 u44 44),Z3822,(R (R Z7471 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R Z1331 u18 18),(R (R Z4735 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u101 Z2304 101),Z5578,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6742,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,(R (R Z4028 u8 8) u72 72),Z7784,Z707⟩,⟨(R Z1499 u85 85),(R (R Z4813 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2439,(R (R Z6073 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3232,Z6921,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,Z7141,(R u65 Z118 65)⟩,⟨(R Z825 u72 72),Z4322,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1644,Z5106,Z1644,Z1644⟩,⟨Z2687,(R (R Z6324 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z471,Z3645,(R Z7343 u98 98),Z471⟩,⟨(R u21 Z1103 21),Z4548,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5424,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z6650 u44 44) u108 108),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z628,Z3863,(R (R (R Z7690 u44 44) u98 98) u108 108),Z628⟩,⟨(R u91 Z1378 91),(R (R Z4753 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),Z5736,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3110 57),Z6778,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z723,Z4080,(R (R Z7830 u44 44) u108 108),Z723⟩,⟨Z1516,(R (R Z4842 u8 8) u72 72),Z1516,Z1516⟩,⟨(R u104 Z2481 104),(R Z6130 u98 98),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3268,Z6983,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3303,Z7024,(R u1 Z15 1)⟩,⟨Z757,Z4150,Z757,Z757⟩,⟨Z1539,(R (R Z4876 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u82 Z2571 82),(R (R Z6207 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩⟩,⟨⟨Z187,Z3522,(R (R Z7181 u44 44) u108 108),Z187⟩,⟨(R u82 Z929 82),Z4378,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1773,Z5172,Z1773,Z1773⟩,⟨Z2753,(R (R Z6508 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z506,Z3749,Z7385,Z506⟩,⟨Z1194,Z4628,Z1194,Z1194⟩,⟨(R (R Z2164 u98 98) u108 108),Z5508,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2946,Z6686,Z2946,Z2946⟩⟩,⟨⟨Z676,(R (R Z3976 u8 8) u72 72),(R Z7737 u98 98),Z676⟩,⟨(R u27 Z1400 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,Z5985,Z2385,Z2385⟩,⟨Z3175,(R (R Z6866 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z7057,(R u65 Z31 65)⟩,⟨Z776,Z4198,Z776,Z776⟩,⟨(R u27 Z1559 27),Z4968,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,Z6258,Z2639,Z2639⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3575,(R Z7248 u98 98),(R (R Z295 u72 72) u102 102)⟩,⟨(R u91 Z971 91),Z4432,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1821,Z5221,Z1821,Z1821⟩,⟨Z2806,(R Z6554 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3787,(R Z7450 u98 98),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4692,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),Z5544,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),Z6725,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z692,(R (R Z4004 u8 8) u72 72),(R Z7763 u98 98),Z692⟩,⟨Z1447,(R (R Z4800 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2415,Z6028,Z2415,Z2415⟩,⟨Z3201,(R (R Z6894 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3386,Z7122,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z803 u8 8),Z4256,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),Z5086,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2667,Z6288,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z411 1),Z3616,Z7280,(R u1 Z411 1)⟩,⟨(R u82 Z1031 82),Z4508,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1898 101),Z5370,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,(R (R Z6636 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z602,Z3830,Z7475,Z602⟩,⟨(R u82 Z1347 82),(R (R Z4739 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u101 Z2313 101),Z5587,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,Z6755,Z3074,Z3074⟩⟩,⟨⟨Z711,(R (R Z4042 u8 8) u72 72),(R (R Z7818 u44 44) u108 108),Z711⟩,⟨Z1503,(R (R Z4819 u8 8) u72 72),Z1503,Z1503⟩,⟨(R Z2458 u44 44),Z6078,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3240,Z6926,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3446,(R (R Z7155 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z830,Z4332,Z830,Z830⟩,⟨(R Z1654 u88 88),Z5131,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2692 120),Z6333,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z480,Z3663,Z7349,Z480⟩,⟨(R u24 Z1110 24),Z4560,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u121 Z2096 121),Z5431,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),Z6657,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z643 u5 5),Z3873,(R Z7695 u98 98),(R Z643 u5 5)⟩,⟨(R u91 Z1382 91),(R (R Z4757 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),Z5752,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3136 121),Z6790,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z727,Z4096,Z7837,Z727⟩,⟨Z1520,(R (R Z4849 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u57 Z2497 57),(R (R Z6143 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3276,(R Z6992 u98 98),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z3307 120),Z7031,(R u65 Z19 65)⟩,⟨Z761,Z4160,Z761,Z761⟩,⟨Z1543,(R (R Z4886 u8 8) u72 72),Z1543,Z1543⟩,⟨(R u82 Z2585 82),Z6218,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨Z191,Z3546,Z7191,Z191⟩,⟨(R u82 Z933 82),Z4388,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1788,Z5178,Z1788,Z1788⟩,⟨(R (R Z2776 u38 38) u56 56),Z6517,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z510,Z3756,Z7396,Z510⟩,⟨(R (R Z1198 u85 85) u88 88),Z4648,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2168 u98 98),Z5515,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2950 57),Z6698,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z680,(R (R Z3982 u8 8) u72 72),(R (R (R Z7750 u44 44) u98 98) u108 108),Z680⟩,⟨(R u27 Z1404 27),(R (R Z4784 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z5996,Z2389,Z2389⟩,⟨Z3186,Z6871,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z7064,Z35⟩,⟨Z781,Z4210,Z781,Z781⟩,⟨(R u27 Z1570 27),Z5065,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2645,Z6269,Z2645,Z2645⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3589,(R Z7256 u98 98),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5333,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2827 u56 56),(R Z6568 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z565,Z3811,Z7455,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4722,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2281 37),Z5549,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2982 121),Z6729,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z699,(R (R Z4014 u8 8) u72 72),(R Z7768 u98 98),Z699⟩,⟨(R u21 Z1467 21),(R (R Z4804 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2427,Z6042,Z2427,Z2427⟩,⟨Z3205,Z6906,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R (R (R Z7130 u44 44) u98 98) u108 108),(R u1 Z91 1)⟩,⟨Z809,Z4288,Z809,Z809⟩,⟨(R u24 Z1621 24),Z5091,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2677,Z6305,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),Z3632,Z7292,(R u65 Z441 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4524,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5377,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6640 u44 44) u108 108),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z612,Z3839,Z7480,Z612⟩,⟨(R u82 Z1353 82),(R (R Z4743 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2322 101),Z5660,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3093,Z6762,Z3093,Z3093⟩⟩,⟨⟨Z715,Z4052,(R (R Z7822 u44 44) u108 108),Z715⟩,⟨Z1507,(R (R Z4824 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2464,Z6086,Z2464,Z2464⟩,⟨Z3258,(R Z6936 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z151,Z3460,Z7162,Z151⟩,⟨(R u82 (R u65 Z866 65) 82),Z4342,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1659,Z5137,Z1659,Z1659⟩,⟨(R u37 Z2703 37),Z6338,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z484,Z3670,(R Z7358 u98 98),Z484⟩,⟨(R u82 Z1139 82),Z4580,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u121 Z2109 121),Z5443,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2933 121),Z6664,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z648,Z3877,(R (R Z7712 u44 44) u108 108),Z648⟩,⟨(R u91 Z1387 91),(R (R Z4761 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,Z5782,Z2365,Z2365⟩,⟨(R u121 Z3143 121),Z6837,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z735,Z4116,Z7842,Z735⟩,⟨Z1526,(R (R Z4853 u8 8) u72 72),Z1526,Z1526⟩,⟨(R u121 Z2525 121),Z6158,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3288 u56 56),(R Z6999 u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3313,Z7042,(R u65 Z23 65)⟩,⟨Z766,Z4170,Z766,Z766⟩,⟨Z1547,(R (R Z4893 u8 8) u72 72),Z1547,Z1547⟩,⟨Z2616,Z6231,Z2616,Z2616⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3563,Z7197,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z938 27),Z4402,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1800,Z5185,Z1800,Z1800⟩,⟨(R u120 Z2781 120),(R Z6534 u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3762,Z7438,(R u27 Z522 27)⟩,⟨(R u24 Z1206 24),Z4664,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2193 u44 44),Z5521,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2954 57),Z6708,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z684,(R (R Z3990 u8 8) u72 72),(R Z7754 u98 98),Z684⟩,⟨(R u91 Z1424 91),(R (R Z4789 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6010,Z2401,Z2401⟩,⟨Z3193,Z6875,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R Z7072 u98 98),(R u1 Z40 1)⟩,⟨Z789,Z4228,Z789,Z789⟩,⟨(R u91 Z1584 91),Z5072,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2650,Z6274,Z2650,Z2650⟩⟩,⟨⟨(R Z326 u5 5),Z3596,(R (R Z7272 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R u24 Z1006 24),Z4472,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1863 104),Z5339,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2833 120),Z6577,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z579,Z3817,Z7460,Z579⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨(R u37 Z2290 37),Z5572,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6733,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z703,(R (R Z4022 u8 8) u72 72),(R (R Z7779 u44 44) u108 108),Z703⟩,⟨(R Z1494 u85 85),(R (R Z4808 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2433 u103 103),(R Z6062 u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3209,Z6911,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,(R Z7135 u98 98),(R u1 Z101 1)⟩,⟨Z816,Z4312,Z816,Z816⟩,⟨Z1629,Z5099,Z1629,Z1629⟩,⟨Z2682,Z6314,Z2682,Z2682⟩⟩,⟨⟨Z459,Z3639,Z7302,Z459⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R u37 Z1971 37),Z5409,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2896 120),(R (R Z6646 u44 44) u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z616 u108 108),Z3859,Z7486,(R Z616 u108 108)⟩,⟨(R u27 Z1369 27),(R (R Z4749 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2341,Z5677,Z2341,Z2341⟩,⟨(R Z3102 u108 108),Z6774,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z719,Z4064,(R (R Z7826 u44 44) u108 108),Z719⟩,⟨Z1511,(R (R Z4829 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2471,Z6098,Z2471,Z2471⟩,⟨Z3263,Z6942,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3469,Z7169,(R Z164 u8 8)⟩,⟨(R u82 Z914 82),Z4360,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5152,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),Z6344,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z491,Z3718,(R (R Z7377 u44 44) u108 108),Z491⟩,⟨Z1148,Z4596,Z1148,Z1148⟩,⟨Z2126,Z5461,Z2126,Z2126⟩,⟨(R u121 Z2938 121),Z6670,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z668,Z3882,(R (R Z7716 u44 44) u108 108),Z668⟩,⟨(R u91 Z1391 91),(R (R Z4767 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,Z5894,Z2374,Z2374⟩,⟨Z3155,Z6851,Z3155,Z3155⟩⟩,⟨⟨Z747,Z4126,Z747,Z747⟩,⟨Z1531,(R (R Z4858 u8 8) u72 72),Z1531,Z1531⟩,⟨Z2541,Z6173,Z2541,Z2541⟩,⟨Z3293,(R (R Z7016 u44 44) u108 108),Z3293,Z3293⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39259 ok39259)
