import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s45235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 87421510402190) (lf 1135014320561684532) (lf 87421510402190) (lf 87421510402190)) (node (lf 9224227824150620029082) (lf 8855337969871575646252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 192422991282206) (lf 7674692286165279014920) (lf 192422991282206) (lf 192422991282206))) (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 125357412778084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575611) (lf 806222407751811080) (lf 12953575611) (lf 12953575611)) (node (lf 69826572574823) (lf 6493992582353198022670) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114361021612168) (lf 878288798956634136) (lf 114361021612168) (lf 114361021612168)) (node (lf 846773498580074636) (lf 9297915703657241051164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12101424440460528091144) (lf 1071934784022142990) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8389566549) (lf 8781442902787499622436) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428896601853558792) (lf 1135014319085289502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 8412490003615593103390) (lf 1482805) (lf 1482805)) (node (lf 184725470322766) (lf 891820490371940420) (lf 184725470322766) (lf 184725470322766)) (lf 139654889996480))) (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 954870336271843392) (lf 319523) (lf 319523)) (node (lf 68723839311925) (lf 1008911881324724270) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789605) (lf 8781289767206029213708) (lf 15369789605) (lf 15369789605))) (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 1144052856904466556) (lf 11342766217) (lf 11342766217)) (node (lf 11806208975238779568176) (lf 936847137911209992) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9372026984762365821102) (lf 7674728318260832927758) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801122323) (lf 1135014318682636312) (lf 46732801122323) (lf 46732801122323)) (node (lf 131403519221903) (lf 7084333436405832597532) (lf 131403519221903) (lf 131403519221903)) (node (lf 1646789) (lf 936830094340128788) (lf 1646789) (lf 1646789)) (node (lf 974935) (lf 8781532981377116962864) (lf 974935) (lf 974935))) (node (node (lf 102814874558611) (lf 1080971124227833896) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002839869819446395028) (lf 9372080983420424912926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1071971072536854608) (lf 1744981) (lf 1744981)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552483) (lf 1035937878545055816) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665325) (lf 9298023806540972556346) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040911015) (lf 6936714439023520940044) (lf 16040911015) (lf 16040911015))) (node (node (lf 147337511141389) (lf 3211631) (lf 147337511141389) (lf 147337511141389)) (node (lf 163831125213218) (lf 6420241640352802766872) (lf 163831125213218) (lf 163831125213218)) (node (lf 1728707) (lf 846775145632071692) (lf 1728707) (lf 1728707)) (node (lf 1974449) (lf 7231916391796985692180) (lf 1974449) (lf 1974449))) (node (node (lf 99516071190661) (lf 954848892238331932) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672361) (lf 837755300651417628) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925327) (lf 882795691481915428) (lf 1925327) (lf 1925327)) (lf 17114816731)) (node (node (lf 4093878293) (lf 1026927928967725100) (lf 4093878293) (lf 4093878293)) (node (lf 1368215) (lf 864783495485456424) (lf 1368215) (lf 1368215)) (node (lf 5839052823) (lf 6493893499862860808200) (lf 5839052823) (lf 5839052823)) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 1026938375871692886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7084401006900703232156) (lf 1135023662652391508) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131956832239784) (lf 8781532961585907662860) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 11745353871) (lf 3424633) (lf 11745353871) (lf 11745353871)) (node (lf 33538393350157) (lf 6346391615862070296604) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 806234502782550030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056439) (lf 6936768489915630878746) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 878294296917508126) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 1135030261869674524) (lf 11879686313) (lf 11879686313)) (node (lf 647239) (lf 936845484885434416) (lf 647239) (lf 647239)) (lf 17114816751)) (node (node (lf 103364630364300) (lf 1026927929101942830) (lf 103364630364300) (lf 103364630364300)) (node (lf 12416622761) (lf 8855220876281263800364) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 7305604282303086018568) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3178785)))) (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 954870335869190202) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026805) (lf 954857687056285740) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778806307) (lf 8781532959386884407304) (lf 6778806307) (lf 6778806307))) (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 1144039662764933220) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325103) (lf 1112479277041090568) (lf 12819325103) (lf 12819325103)) (node (lf 69826438094895) (lf 7674584203072756809742) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1812111379) (lf 878297595049787416) (lf 1812111379) (lf 1812111379)) (node (lf 3288719375) (lf 7084324429206577840156) (lf 3288719375) (lf 3288719375)) (node (lf 13490512069) (lf 806229005626982420) (lf 13490512069) (lf 13490512069)) (node (lf 7852433461) (lf 7305793448880598712356) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094446217) (lf 878300894658461736) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337364) (lf 7379508364282998194206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948557) (lf 936856486645727300) (lf 16174948557) (lf 16174948557)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1026927930309902400) (lf 15235080355) (lf 15235080355)) (node (lf 33538661785629) (lf 9298194936729743179822) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369543845) (lf 6936642381429482881036) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3457381) (lf 13490004101) (lf 13490004101)) (node (lf 101716168319113) (lf 6641530511643681980440) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171377) (lf 639588116323221516) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584211025) (lf 8781587005880947834894) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801187861) (lf 878294296783290396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410598) (lf 8855220867485170778140) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027399305) (lf 1112519959777230868) (lf 14027399305) (lf 14027399305)) (node (lf 206716307161204) (lf 7305793462074738245692) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539944263818) (lf 1144021519011135528) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93696104730989123072213014) (lf 1008900885805629480) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5704818709) (lf 5460866824533992112136) (lf 5704818709) (lf 5704818709)) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 1144024269602144328) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021037) (lf 1080987068354396218) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870067985174806694) (lf 8781388846397831544844) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758603405) (lf 3342703) (lf 13758603405) (lf 13758603405)) (node (lf 4094042157) (lf 8855211858086892765208) (lf 4094042157) (lf 4094042157)) (node (lf 46734143692805) (lf 1112496869495832588) (lf 46734143692805) (lf 46734143692805)) (node (lf 958563) (lf 7305757411287486660628) (lf 958563) (lf 958563))) (node (node (lf 117110136348821) (lf 123158389817372) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491191848) (lf 9298023790048298139676) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1925339) (lf 1112497970618089508) (lf 1925339) (lf 1925339)) (lf 9372081034554964132026)) (node (node (lf 499741) (lf 107213927415852) (lf 499741) (lf 499741)) (node (lf 1515577) (lf 9298113868637915480104) (lf 1515577) (lf 1515577)) (node (lf 14430036119) (lf 7674485120582419595272) (lf 14430036119) (lf 14430036119)) (lf 3293461))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 3154452519) (lf 125359359090788) (lf 3154452519) (lf 3154452519)) (node (lf 9298010295745849426076) (lf 131956428701808) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131956697792680) (lf 6493920524759159963662) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14026924173) (lf 3539321) (lf 14026924173) (lf 14026924173)) (node (lf 4094009381) (lf 1008893188418813980) (lf 4094009381) (lf 4094009381)) (node (lf 127008023044231) (lf 882783596854009870) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056403) (lf 8781442897289941483546) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 878304192522305566) (lf 10671546515) (lf 10671546515)) (node (lf 12953460905) (lf 9298185919634883772444) (lf 12953460905) (lf 12953460905)) (node (lf 647183) (lf 1071953475719815216) (lf 647183) (lf 647183)) (lf 17114833137)) (node (node (lf 2080595983) (lf 1135014320159031342) (lf 2080595983) (lf 2080595983)) (node (lf 12416524441) (lf 8412526040109193527340) (lf 12416524441) (lf 12416524441)) (node (lf 123159531028632) (lf 6936714436824497684488) (lf 123159531028632) (lf 123159531028632)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 4362313753) (lf 1026927929907249210) (lf 4362313753) (lf 4362313753)) (node (lf 33539064504365) (lf 1135030262943416364) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504007331) (lf 5460875833932270125068) (lf 15504007331) (lf 15504007331))) (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 1144040762276560998) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114325167) (lf 1112492471180820488) (lf 17114325167) (lf 17114325167)) (node (lf 110621361578709332299202606) (lf 7305703364793423233038) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 1008900885000323100) (lf 7449600047) (lf 7449600047)) (node (lf 14027399367) (lf 846775146168942612) (lf 14027399367) (lf 14027399367)) (node (lf 16443547861) (lf 8781541981979301953572) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 878307491728326696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973625493) (lf 8412670147600688250910) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966728) (lf 1071964475467087940) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3260675))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 1135014321366990912) (lf 29140078370853) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 1008908583192444980) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 61029808365639) (lf 8781316788803793485836) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 13490266249) (lf 3457383) (lf 13490266249) (lf 13490266249)) (node (lf 11879653513) (lf 8855139800492854706200) (lf 11879653513) (lf 11879653513)) (node (lf 869299194305118384) (lf 806225706555179020) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1657386792661942320) (lf 7305604288900155785236) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83418980840616371454885892) (lf 783712106397941788) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1071961176664227982) (lf 7084360458003596869660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 22146564162) (lf 882803943590625306) (lf 22146564162) (lf 22146564162)) (node (lf 8523849851) (lf 8781587031169715273788) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378261) (lf 864785690951942188) (lf 1946378261) (lf 1946378261)) (node (lf 1515671) (lf 6862999535715749363752) (lf 1515671) (lf 1515671)) (node (lf 14295916693) (lf 6936606350433440595976) (lf 14295916693) (lf 14295916693)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 1035944475614822484) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472885) (lf 9372080998813587701818) (lf 139101174472885) (lf 139101174472885)) (node (lf 16175128777) (lf 7674638245168773726220) (lf 16175128777) (lf 16175128777))) (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 3020201997) (lf 1008905282778464280) (lf 3020201997) (lf 3020201997)) (node (lf 8412670172896167502018) (lf 1112503466565697548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007667) (lf 7674728321559367811092) (lf 1007667) (lf 1007667))) (node (node (lf 7822230218758660702340) (lf 1080949681804935196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124835161333661736) (lf 8412670146501176623132) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027432133) (lf 1112503468176310308) (lf 14027432133) (lf 14027432133)) (lf 8389566525)) (node (node (lf 4093878285) (lf 878304193596047406) (lf 4093878285) (lf 4093878285)) (node (lf 8120639541) (lf 9298194933431208296488) (lf 8120639541) (lf 8120639541)) (node (lf 15101255881) (lf 6936642379230459625480) (lf 15101255881) (lf 15101255881)) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (node (lf 11745435815) (lf 131956429316208) (lf 11745435815) (lf 11745435815)) (node (lf 4362592303) (lf 1135039055815180400) (lf 4362592303) (lf 4362592303)) (node (lf 7584129069) (lf 7674512145478718750734) (lf 7584129069) (lf 7584129069))) (node (node (lf 11879424137) (lf 3359103) (lf 11879424137) (lf 11879424137)) (node (lf 97318390243469) (lf 9371657643955939688476) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 891790796242968590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1728691) (lf 7674728324857902694426) (lf 1728691) (lf 1728691))) (node (node (lf 14429642887) (lf 963877533244899358) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 9298239962830412316700) (lf 434227) (lf 434227)) (node (lf 14027448463) (lf 1112497972228702268) (lf 14027448463) (lf 14027448463)) (lf 17114734785)) (node (node (lf 4228112399) (lf 900827139937992756) (lf 4228112399) (lf 4228112399)) (node (lf 4094124059) (lf 7822257251347178405932) (lf 4094124059) (lf 4094124059)) (node (lf 23354900564) (lf 8781388844198808289288) (lf 23354900564) (lf 23354900564)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 158333969612824) (lf 1135009370007896122) (lf 158333969612824) (lf 158333969612824)) (node (lf 68723570860077) (lf 1144008871808794668) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 6936615359831718608908) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083657170950) (lf 3211615) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318121824421) (lf 1144046259834699888) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592305) (lf 891787497708085256) (lf 4362592305) (lf 4362592305)) (node (lf 140203773452463) (lf 7305757407988951777294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 1026927927625547800) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 774704905868115996) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512009) (lf 891811142442729492) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 7674692308155511570480) (lf 2023543) (lf 2023543))) (node (node (lf 1270031589472165906) (lf 123158389915688) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 134702322458773) (lf 123155906494494) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 1112503470458011718) (lf 14295916691) (lf 14295916691)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3326269) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 963880284506996808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187765) (lf 9298023803242437673012) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012120989734) (lf 7305604284502109274124) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1269899) (lf 3260781) (lf 1269899) (lf 1269899)) (node (lf 3959808035) (lf 7822131139562495524888) (lf 3959808035) (lf 3959808035)) (node (lf 680003) (lf 806234502648332300) (lf 680003) (lf 680003)) (node (lf 16175194321) (lf 7231862348601457147924) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108257235091) (lf 878304192388087836) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 7822257242551085383708) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925325) (lf 1112503467505221658) (lf 1925325) (lf 1925325)) (node (lf 16980599019) (lf 8781587036667273412678) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378261) (lf 954870334929666092) (lf 1946378261) (lf 1946378261)) (node (lf 1466519) (lf 7084387486198430908456) (lf 1466519) (lf 1466519)) (node (lf 16443416725) (lf 8781280757807751200776) (lf 16443416725) (lf 16443416725)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1135023667417153620) (lf 125906229436549) (lf 125906229436549)) (node (lf 103915996946589) (lf 1080987070099226708) (lf 103915996946589) (lf 103915996946589)) (node (lf 16175112361) (lf 7674692288364302270476) (lf 16175112361) (lf 16175112361))) (node (node (lf 1216014783430770703) (lf 3539315) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 368653) (lf 1008911879848329240) (lf 368653) (lf 368653)) (node (lf 8412670172895966150788) (lf 806225706689396750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056437) (lf 8781587009179482718228) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 107212853674012) (lf 2080579607) (lf 2080579607)) (node (lf 12953460911) (lf 1026943870812586012) (lf 12953460911) (lf 12953460911)) (node (lf 5436465223) (lf 882803945067020336) (lf 5436465223) (lf 5436465223)) (lf 139105000128700)) (node (node (lf 103914386137229) (lf 963877534318641198) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825541145) (lf 7084333445201925619756) (lf 3825541145) (lf 3825541145)) (node (lf 15101239449) (lf 8781316786604770230280) (lf 15101239449) (lf 15101239449)) (lf 3244315))) (node (node (node (lf 10134560903) (lf 3260753) (lf 10134560903) (lf 10134560903)) (node (lf 15503515811) (lf 1035953271707844708) (lf 15503515811) (lf 15503515811)) (node (lf 4228341791) (lf 630578718045208584) (lf 4228341791) (lf 4228341791)) (node (lf 200119438671916) (lf 7231817309306648477710) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 96766553849992) (lf 3473791) (lf 96766553849992) (lf 96766553849992)) (node (lf 103365905588388) (lf 7084306414808068325404) (lf 103365905588388) (lf 103365905588388)) (node (lf 40136939708425) (lf 936826793187762190) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121131109) (lf 6936768495413189017636) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910025) (lf 1026927928028200990) (lf 1677910025) (lf 1677910025)) (node (lf 1482931) (lf 6346436652957855711262) (lf 1482931) (lf 1482931)) (node (lf 1712209) (lf 1112503469786923068) (lf 1712209) (lf 1712209)) (lf 16980385985)) (node (node (lf 2080595983) (lf 1026927929504596020) (lf 2080595983) (lf 2080595983)) (node (lf 105016045559963) (lf 1008911881190506540) (lf 105016045559963) (lf 105016045559963)) (node (lf 191323345420316) (lf 7674638242969750470664) (lf 191323345420316) (lf 191323345420316)) (lf 3424553))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 104464276209814) (lf 1144021519816441908) (lf 104464276209814) (lf 104464276209814)) (node (lf 1126003273486450842) (lf 1008922876306948140) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 192422991216670) (lf 8781496930589865377800) (lf 192422991216670) (lf 192422991216670))) (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 1135032459752079460) (lf 1384489) (lf 1384489)) (node (lf 12953575599) (lf 806225706286743560) (lf 12953575599) (lf 12953575599)) (node (lf 62129856897071) (lf 6936714440123032567822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 114361021595784) (lf 878294296514854936) (lf 114361021595784) (lf 114361021595784)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 1477220814650114056) (lf 1071955127135223822) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8389566517) (lf 7231970443788607258660) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122774184073) (lf 878296496611885096) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638464533) (lf 8855211861385427648542) (lf 31339638464533) (lf 31339638464533)) (node (lf 184725470322760) (lf 891820486345408580) (lf 184725470322760) (lf 184725470322760)) (lf 1144052859925168320))) (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 811043) (lf 963877535526600768) (lf 811043) (lf 811043)) (node (lf 35738221912093) (lf 8855337970971087274030) (lf 35738221912093) (lf 35738221912093)) (node (lf 125909316706469) (lf 5682263784414951669772) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222821) (lf 6198808653873847435288) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421873) (lf 1112503466297262088) (lf 106115691421873) (lf 106115691421873)) (node (lf 9372026984762097385646) (lf 8781532962685419290638) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29139004497941) (lf 1144021517937393688) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 7895990175650529263644) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490495625) (lf 1112503467102568468) (lf 13490495625) (lf 13490495625)) (node (lf 2089207) (lf 7674737344151785357360) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 92367030345768) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857884217955877012) (lf 6420241649148895789096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 1071971068510322768) (lf 5704933445) (lf 5704933445)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063587) (lf 1080973874818842696) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665309) (lf 9298059835337991585850) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 7231862344203410636812) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988891270258692) (lf 3260783) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 163831125229602) (lf 7822194189957278826520) (lf 163831125229602) (lf 163831125229602)) (node (lf 1859779) (lf 1112492471449255948) (lf 1859779) (lf 1859779)) (node (lf 16174948529) (lf 7305703368091958116372) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235077) (lf 954870333855924252) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446957) (lf 9297996768450533867548) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695883) (lf 882803944261713956) (lf 1695883) (lf 1695883)) (lf 17114816699)) (node (node (lf 237589) (lf 1035935128222482476) (lf 237589) (lf 237589)) (node (lf 2023591) (lf 9298023796645367906344) (lf 2023591) (lf 2023591)) (node (lf 12618104419007622332438) (lf 6936615357632695353352) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3490121) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1080981571400237142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401697964) (lf 9372081013107238862932) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1080990369708572840) (lf 7674737324360576057356) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094042157) (lf 6420178592157042720796) (lf 4094042157) (lf 4094042157)) (node (lf 98531217785703672605851654) (lf 806241099852414990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 7231916395095520575514) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 878296495940796446) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 1144037461124431900) (lf 132503030833321) (lf 132503030833321)) (node (lf 7449731143) (lf 936847140595564592) (lf 7449731143) (lf 7449731143)) (lf 17114816703)) (node (node (lf 846763051944411276) (lf 1035935128356700206) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 123159665344664) (lf 7674539163777948139528) (lf 123159665344664) (lf 123159665344664)) (lf 3211553)))) (node (node (node (node (lf 286727) (lf 3457327) (lf 286727) (lf 286727)) (node (lf 2080612377) (lf 963877535123947578) (lf 2080612377) (lf 2080612377)) (node (lf 35738222026797) (lf 9371900847131911159852) (lf 35738222026797) (lf 35738222026797)) (node (lf 13060754226330580041762) (lf 7674737322161552801800) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 1080990367493259366) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819325087) (lf 806241099449761800) (lf 12819325087) (lf 12819325087)) (node (lf 13503584177088541540430) (lf 8781388847497343172622) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1812127763) (lf 878300893584719896) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 7379472334386467536924) (lf 7449485359) (lf 7449485359)) (node (lf 13490512069) (lf 1112473780288176148) (lf 13490512069) (lf 13490512069)) (node (lf 16980549861) (lf 7674728330355460833316) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876937) (lf 837761894164414504) (lf 10268876937) (lf 10268876937)) (node (lf 93091568007182266614972436) (lf 1008905283181117470) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101206729) (lf 936856482619195460) (lf 15101206729) (lf 15101206729)) (lf 3195139))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 1017911383462019235) (lf 1035935129564659776) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723570810925) (lf 1135002771931463726) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 7231790286609372577804) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 110511187370117) (lf 3359079) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416524453) (lf 6862891440528599253016) (lf 12416524453) (lf 12416524453)) (node (lf 12953559225) (lf 806222408020246540) (lf 12953559225) (lf 12953559225)) (node (lf 7584210993) (lf 6493947549655459119124) (lf 7584210993) (lf 7584210993))) (node (node (lf 83417800140907063963435012) (lf 774704907143184412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071953480082833550) (lf 9297942725255005323292) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027399305) (lf 806234503587856410) (lf 14027399305) (lf 14027399305)) (node (lf 1693419988264583224) (lf 7674728343549600366652) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8043618171440365453450) (lf 878297596391964716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515699) (lf 8855211866882985787432) (lf 1515699) (lf 1515699)) (node (lf 7852433429) (lf 5682227753418909384712) (lf 7852433429) (lf 7852433429)) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 123159530987604) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021021) (lf 9298194943326812946490) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175128805) (lf 6936768482219049484300) (lf 16175128805) (lf 16175128805))) (node (node (lf 13758734477) (lf 3441009) (lf 13758734477) (lf 13758734477)) (node (lf 3288702989) (lf 9297933715856727310360) (lf 3288702989) (lf 3288702989)) (node (lf 11953868501719538221060) (lf 891811141905858572) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 958547) (lf 7674692292762348781588) (lf 958547) (lf 958547))) (node (node (lf 6641530511650192507012) (lf 1026906486276390940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124826914795126824) (lf 1008916278163341340) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1794187) (lf 936838887815667748) (lf 1794187) (lf 1794187)) (lf 2072701)) (node (node (lf 33537050976269) (lf 1135014320024813612) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543157) (lf 1080987067146436648) (lf 4362543157) (lf 4362543157)) (node (lf 1108003719927611542) (lf 8781289765007005958152) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326229))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 6912548903) (lf 125359359549540) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808193998979228) (lf 1144046261780856944) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040943843) (lf 6936642382528994508814) (lf 16040943843) (lf 16040943843))) (node (node (lf 11879440521) (lf 3187075) (lf 11879440521) (lf 11879440521)) (node (lf 3020201997) (lf 8855148809891132719132) (lf 3020201997) (lf 3020201997)) (node (lf 8486466157489772093634) (lf 882803942785318926) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2056371) (lf 7231970438291049119770) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 878307491057238046) (lf 14429642899) (lf 14429642899)) (node (lf 16174686377) (lf 9371972895929856196636) (lf 16174686377) (lf 16174686377)) (node (lf 7449731087) (lf 1071955129416925232) (lf 7449731087) (lf 7449731087)) (lf 17114833121)) (node (node (lf 253979) (lf 1144021519413788718) (lf 253979) (lf 253979)) (node (lf 864792845361676440) (lf 8855247897879028072492) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14698569883) (lf 7231862342004387381256) (lf 14698569883) (lf 14698569883)) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 1297071879068287000) (lf 1035935129162006586) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 33539064504349) (lf 8855464070661142249516) (lf 33539064504349) (lf 33539064504349)) (node (lf 8634112179769926238370) (lf 5682236762817187397644) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9740061028098481635332) (lf 3293533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920724715757726105608) (lf 131950724448368) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 17114325151) (lf 882780298319126536) (lf 17114325151) (lf 17114325151)) (node (lf 13503584176538181550126) (lf 7674638246268285353998) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403094675) (lf 954870333587488792) (lf 10403094675) (lf 10403094675)) (node (lf 7449468943) (lf 8412490002516081475612) (lf 7449468943) (lf 7449468943)) (node (lf 114912455614601) (lf 1112492471986126868) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547829) (lf 8781587017975575740452) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 900827139132686376) (lf 1269787) (lf 1269787)) (node (lf 134702591025301) (lf 8855392005370522796062) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 1112519962998456388) (lf 5839167571) (lf 5839167571)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3178813) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 1144021520621748288) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899919622172) (lf 9297996781644673400884) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 61029808136231) (lf 6493947545257412608012) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524425) (lf 702645112806801432) (lf 12416524425) (lf 12416524425)) (node (lf 1597507) (lf 1112470481216372748) (lf 1597507) (lf 1597507)) (node (lf 1974511) (lf 7674539170375017906196) (lf 1974511) (lf 1974511))) (node (node (lf 83418980840616371656237060) (lf 783712101566103580) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 1008905283046899740) (lf 1450033) (lf 1450033)) (node (lf 1695949) (lf 891797393312735258) (lf 1695949) (lf 1695949)) (node (lf 8389615675) (lf 7674737355146901635140) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378253) (lf 878307491996762156) (lf 1946378253) (lf 1946378253)) (node (lf 2023609) (lf 7084360464600666636328) (lf 2023609) (lf 2023609)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 1080980471888609364) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557073053) (lf 1080987069293920328) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175128745) (lf 8781442889593360089100) (lf 16175128745) (lf 16175128745))) (node (node (lf 1215997190170861574) (lf 3391859) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 368677) (lf 810731503863889944) (lf 368677) (lf 368677)) (node (lf 7822338331541218279556) (lf 1071933684510515212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811091) (lf 8781532965983954173972) (lf 811091) (lf 811091))) (node (node (lf 7822230220957683957892) (lf 1080949679992627228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 954848890963263516) (lf 11879702701) (lf 11879702701)) (node (lf 14027432077) (lf 1071946878650048548) (lf 14027432077) (lf 14027432077)) (lf 1024061)) (node (node (lf 86322065875085) (lf 878307492130979886) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543145) (lf 1080956277599633448) (lf 4362543145) (lf 4362543145)) (node (lf 15101255833) (lf 7231790284410349322248) (lf 15101255833) (lf 15101255833)) (lf 3522841))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 11342766215) (lf 15033983096) (lf 11342766215) (lf 11342766215)) (node (lf 4362592287) (lf 9372081028500401651824) (lf 4362592287) (lf 4362592287)) (node (lf 8389533741) (lf 8781316789903305113614) (lf 8389533741) (lf 8389533741))) (node (node (lf 14026907785) (lf 3383707) (lf 14026907785) (lf 14026907785)) (node (lf 103915728511117) (lf 6346436651858344083484) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466157489704943750) (lf 891811142040076302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224480056518695862450) (lf 8781532969282489057306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 123155906060318) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 9372026939125384740892) (lf 483379) (lf 483379)) (node (lf 16040714439) (lf 936852081955274803) (lf 16040714439) (lf 16040714439)) (lf 17114603713)) (node (node (lf 253967) (lf 954870335466537012) (lf 253967) (lf 253967)) (node (lf 4228341787) (lf 1008908582655574060) (lf 4228341787) (lf 4228341787)) (node (lf 23354572828) (lf 6936768480020026228744) (lf 23354572828) (lf 23354572828)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 158333969596440) (lf 1135014320964337722) (lf 158333969596440) (lf 158333969596440)) (node (lf 68723570860061) (lf 9372080991117006307372) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 7231763265011608305676) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083657170948) (lf 3277151) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92919941079177) (lf 138551552344184) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 891811141637423112) (lf 35738222010417) (lf 35738222010417)) (node (lf 9372026984762366017742) (lf 7674692289463813898254) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 1035935126880305176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 9297933718055750565916) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399365) (lf 1112497969544347668) (lf 14027399365) (lf 14027399365)) (node (lf 991351) (lf 8781496952580097933360) (lf 991351) (lf 991351))) (node (node (lf 1270046982769180699) (lf 1026913083346157608) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 6936804533563976614036) (lf 9298185920734395400222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698602707) (lf 1071965570347876403) (lf 14698602707) (lf 14698602707)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 123158724673603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187757) (lf 1008922876843819060) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911075) (lf 7674539165976971395084) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 1342104577880981538) (lf 6346436649659320827928) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 811075) (lf 1112479277309526028) (lf 811075) (lf 811075)) (node (lf 16175194289) (lf 7674584206371291693076) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657349) (lf 878307490923020316) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695688745) (lf 1008908581581832220) (lf 62125695688745) (lf 62125695688745)) (node (lf 1679499) (lf 1071941381091909658) (lf 1679499) (lf 1679499)) (lf 16980599003)) (node (node (lf 1946378253) (lf 963877534184423468) (lf 1946378253) (lf 1946378253)) (node (lf 1564839) (lf 837761897721184296) (lf 1564839) (lf 1564839)) (node (lf 134704470204565) (lf 5460875831733246869512) (lf 134704470204565) (lf 134704470204565)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 1144030866671910996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 1080980466855444564) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369576617) (lf 8781496932788888633356) (lf 15369576617) (lf 15369576617))) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 33538393350181) (lf 864774699392434200) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 806229005224329230) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 7231862351899992031258) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 1134992877333479452) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607919) (lf 1035951070067343388) (lf 132504104607919) (lf 132504104607919)) (node (lf 663631) (lf 1112496871911751728) (lf 663631) (lf 663631)) (lf 2089087)) (node (node (lf 846763051944411276) (lf 123156979802158) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8120639529) (lf 7822203208151649861676) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 6493947543058389352456) (lf 14295834777) (lf 14295834777)) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 11745419399) (lf 1080989264223535204) (lf 11745419399) (lf 11745419399)) (node (lf 8523341883) (lf 806221308240166920) (lf 8523341883) (lf 8523341883)) (node (lf 200119438573612) (lf 7305604285601620901902) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 114358739894408) (lf 3539327) (lf 114358739894408) (lf 114358739894408)) (node (lf 96768634421388) (lf 7822176177757792567324) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535120453641) (lf 936847138313863182) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121131093) (lf 7231916400593078714404) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677893641) (lf 1035935127282958366) (lf 1677893641) (lf 1677893641)) (node (lf 1532083) (lf 1008898686111252510) (lf 1532083) (lf 1532083)) (node (lf 1513271052884099144) (lf 1071960072789655603) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16175079617)) (node (node (lf 87421577519247) (lf 1035935128759353396) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393243) (lf 8855301941074556616748) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523538463) (lf 8781442887394336833544) (lf 8523538463) (lf 8523538463)) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 104464276209806) (lf 878307492936286266) (lf 104464276209806) (lf 104464276209806)) (node (lf 1126004372998078618) (lf 8486457131592242069548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843409) (lf 7305793433487435923464) (lf 1843409) (lf 1843409))) (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 1135032463510175844) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 806229004821676040) (lf 12953575583) (lf 12953575583)) (node (lf 69826572574767) (lf 7231862345302922264590) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 774702703288090648) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 6641602571436743295004) (lf 3288719399) (lf 3288719399)) (node (lf 1477224663142137864) (lf 1071934784626606094) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7852564565) (lf 7305757420083579682852) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 783718698635870248) (lf 10268893333) (lf 10268893333)) (node (lf 33538661720085) (lf 7379481342685233922078) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 1112497972765573188) (lf 14027432137) (lf 14027432137)) (lf 139654084690112))) (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 123158390112320) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311917) (lf 1080987067549089838) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 6051198665889813790732) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 3375461) (lf 10268778629) (lf 10268778629)) (node (lf 97318121808009) (lf 6346382606463792283672) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575613) (lf 1071931485487259656) (lf 12953575613) (lf 12953575613)) (node (lf 9372022478413690945710) (lf 7674737325460087685134) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 1008901984511967260) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490495625) (lf 1071938082557026324) (lf 13490495625) (lf 13490495625)) (node (lf 2023655) (lf 8781541988576371720240) (lf 2023655) (lf 2023655))) (node (node (lf 6862900449933387776138) (lf 107213658980392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516135) (lf 7084324435803647606824) (lf 516135) (lf 516135)) (node (lf 5704933397) (lf 1112519963803762768) (lf 5704933397) (lf 5704933397)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 125905424130211) (lf 109964249989192) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021045) (lf 8855392020763685584954) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407143526599) (lf 7305649320498383061004) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 1008900884731887640) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 882782497342382092) (lf 1613893) (lf 1613893)) (node (lf 16174948529) (lf 7674638249566820237332) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136316053) (lf 963877533110681628) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 1008911880116764700) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794243) (lf 1112496871106445348) (lf 1794243) (lf 1794243)) (lf 16846250171)) (node (node (lf 4093878285) (lf 1080958476085649452) (lf 4093878285) (lf 4093878285)) (node (lf 2023575) (lf 9371810772940340330536) (lf 2023575) (lf 2023575)) (node (lf 14430134471) (lf 7231763262812585050120) (lf 14430134471) (lf 14430134471)) (lf 3227925))) (node (node (node (lf 1006706695) (lf 3539273) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855876) (lf 117660831383638) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697948) (lf 1080989269927788644) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 126459139653800) (lf 8781541968785162420236) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 9597722761) (lf 3473785) (lf 9597722761) (lf 9597722761)) (node (lf 3288702989) (lf 6641539521041959993372) (lf 3288702989) (lf 3288702989)) (node (lf 98531217821732469624815622) (lf 1112485874513608718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023635) (lf 7305703371390492999706) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 878297595452440606) (lf 10268893319) (lf 10268893319)) (node (lf 12953460909) (lf 8855464061865049227292) (lf 12953460909) (lf 12953460909)) (node (lf 5302181903) (lf 936845487502917680) (lf 5302181903) (lf 5302181903)) (lf 17114718399)) (node (node (lf 103364630315148) (lf 1080971124630487086) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953526441) (lf 7084360466799689891884) (lf 12953526441) (lf 12953526441)) (node (lf 117661972889752) (lf 8781343808202534502408) (lf 117661972889752) (lf 117661972889752)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 4362330141) (lf 123158390063162) (lf 4362330141) (lf 4362330141)) (node (lf 35738222026781) (lf 1026943871886327852) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779))) (node (node (lf 22541666164743) (lf 3195229) (lf 22541666164743) (lf 22541666164743)) (node (lf 31339370061833) (lf 126456924405862) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114325179) (lf 1112485874110955528) (lf 17114325179) (lf 17114325179)) (node (lf 13503521126143398363182) (lf 6936768483318561112078) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5570256915) (lf 878304192119652376) (lf 5570256915) (lf 5570256915)) (node (lf 61026184060943) (lf 7822194192156302082076) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 806234503185203220) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980549845) (lf 8781532974780047196196) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393365) (lf 878304193193394216) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447589) (lf 8412526032412612132894) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948553) (lf 1112503470323793988) (lf 16174948553) (lf 16174948553)) (lf 3227907))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 9372080992216517935150) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099004218327990436) (lf 7305577262904345001996) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11342651529) (lf 3408231) (lf 11342651529) (lf 11342651529)) (node (lf 11342749833) (lf 7379400274593406222360) (lf 11342749833) (lf 11342749833)) (node (lf 12953559217) (lf 639588120886624268) (lf 12953559217) (lf 12953559217)) (node (lf 62129856716849) (lf 6936669407425293664276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980732527781374738436) (lf 774704902311346204) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176731410574) (lf 9371729701549977747484) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1646729) (lf 806241100657721370) (lf 1646729) (lf 1646729)) (node (lf 206716307161144) (lf 8781532987974186729532) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 8043618172539877081226) (lf 878300894926897196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564857) (lf 1008901985317273640) (lf 1564857) (lf 1564857)) (node (lf 12544308434414017740820) (lf 6051162634893771505672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 1026937272601968724) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557138605) (lf 9298239979323086733370) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023753) (lf 7231916387398939181068) (lf 15504023753) (lf 15504023753))) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (node (lf 401453) (lf 1008901984243531800) (lf 401453) (lf 401453)) (node (lf 11953940559313576148996) (lf 1112497969007476748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007715) (lf 8781496937186935144468) (lf 1007715) (lf 1007715))) (node (node (lf 7822122132367603810436) (lf 1026927927893983260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333678124) (lf 8855337961075482624028) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1925259) (lf 936847139790258212) (lf 1925259) (lf 1925259)) (lf 1024123)) (node (node (lf 1946329101) (lf 1144021519279570988) (lf 1946329101) (lf 1946329101)) (node (lf 3825639465) (lf 123156577583144) (lf 3825639465) (lf 3825639465)) (node (lf 15101255893) (lf 6051198663690790535176) (lf 15101255893) (lf 15101255893)) (lf 3227927))) (node (node (node (lf 1543626759) (lf 3260747) (lf 1543626759) (lf 1543626759)) (node (lf 6912598055) (lf 126458871177318) (lf 6912598055) (lf 6912598055)) (node (lf 1564735) (lf 1135033558257041510) (lf 1564735) (lf 1564735)) (node (lf 16846282987) (lf 7231790287708884205582) (lf 16846282987) (lf 16846282987))) (node (node (lf 14026924169) (lf 3219847) (lf 14026924169) (lf 14026924169)) (node (lf 4094009357) (lf 711654511084814364) (lf 4094009357) (lf 4094009357)) (node (lf 7896134315035445444742) (lf 882783600276701198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859795) (lf 7674692296060883664922) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 900827138461597726) (lf 10671546503) (lf 10671546503)) (node (lf 16174817457) (lf 9298194926834138529820) (lf 16174817457) (lf 16174817457)) (node (lf 14027448519) (lf 882808893070671932) (lf 14027448519) (lf 14027448519)) (lf 17114833089)) (node (node (lf 2080563215) (lf 878304193998700596) (lf 2080563215) (lf 2080563215)) (node (lf 1531963) (lf 9297969755648862617644) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 7305649318299359805448) (lf 16846119067) (lf 16846119067)) (lf 3195173)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 158331687895064) (lf 1080971125435793466) (lf 158331687895064) (lf 158331687895064)) (node (lf 68723570860085) (lf 1080958476622889004) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 6051171644292049518604) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143286557491204) (lf 3342685) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10920724719606218145800) (lf 131954482544752) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9371810785588751483038) (lf 882803942382665736) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 132507192058031) (lf 8781442890692871716878) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 14161191059) (lf 14161191059)) (node (lf 61026049777679) (lf 8486276978811053899804) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646791) (lf 882803943187972116) (lf 1646791) (lf 1646791)) (node (lf 16443416757) (lf 7231970450385677025328) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 954870334661230632) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 9298113863140357341214) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 936857586157355078) (lf 14430150867) (lf 14430150867)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 954873081494143048) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714816837451367415836) (lf 1008911881727377460) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13208400242012121219110) (lf 6936669403027247153164) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155211) (lf 3195245) (lf 1155211) (lf 1155211)) (node (lf 6789194545579406164104) (lf 9297861658262689251352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 806229005090111500) (lf 565315) (lf 565315)) (node (lf 16175194321) (lf 8781343814799604269076) (lf 16175194321) (lf 16175194321))) (node (node (lf 86321931657363) (lf 878297595318222876) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189365801) (lf 9297969746852769595420) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679555) (lf 891811142845382682) (lf 1679555) (lf 1679555)) (node (lf 8523833403) (lf 8781541999571487998020) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878299) (lf 900827139401121836) (lf 4093878299) (lf 4093878299)) (node (lf 1564851) (lf 1008905283852206120) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 7305541231908302716936) (lf 16443416773) (lf 16443416773)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 116561319755860) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472877) (lf 123158725066824) (lf 139101174472877) (lf 139101174472877)) (node (lf 15503794345) (lf 7231970430594467725324) (lf 15503794345) (lf 15503794345))) (node (node (lf 1216014782356905990) (lf 3424627) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4094009357) (lf 1008908581313396760) (lf 4094009357) (lf 4094009357)) (node (lf 8412634141899923931268) (lf 1071955127001006092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 111830139851395718072385586) (lf 7674737328758622568468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309060) (lf 1080971123422527516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 9298113862040845713436) (lf 106114751783081) (lf 106114751783081)) (node (lf 13758931085) (lf 846775148047990832) (lf 13758931085) (lf 13758931085)) (lf 16980598973)) (node (node (lf 103914386186389) (lf 900827139535339566) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543129) (lf 9372080988917983051816) (lf 4362543129) (lf 4362543129)) (node (lf 14430052505) (lf 7305577260705321746440) (lf 14430052505) (lf 14430052505)) (lf 3162395))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 15503532199) (lf 138553499082876) (lf 15503532199) (lf 15503532199)) (node (lf 8523358271) (lf 1144052852273938552) (lf 8523358271) (lf 8523358271)) (node (lf 8389435437) (lf 6493947546356924235790) (lf 8389435437) (lf 8389435437))) (node (node (lf 14027202701) (lf 3408255) (lf 14027202701) (lf 14027202701)) (node (lf 103915460010125) (lf 6420223628153316507676) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 891790799531458574) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 7674737332057157451802) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 123158389833758) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 1134992876326813724) (lf 417827) (lf 417827)) (node (lf 13893165199) (lf 936852088599216188) (lf 13893165199) (lf 13893165199)) (lf 16980517089)) (node (node (lf 516127) (lf 123158390014004) (lf 516127) (lf 516127)) (node (lf 8254873627) (lf 9297996777246626889772) (lf 8254873627) (lf 8254873627)) (node (lf 23354900508) (lf 7231916385199915925512) (lf 23354900508) (lf 23354900508)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1144021520219095098) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 1008905284254859310) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604253569890156580) (lf 7305550241306580729868) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10268778631) (lf 3318163) (lf 10268778631) (lf 10268778631)) (node (lf 11342766245) (lf 139651063988344) (lf 11342766245) (lf 11342766245)) (node (lf 4362575921) (lf 891787500996575240) (lf 4362575921) (lf 4362575921)) (node (lf 9372026984762366017710) (lf 8781496933888400261134) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 1080971123154092056) (lf 1220629) (lf 1220629)) (node (lf 105015240155279) (lf 9371720694350722990108) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399365) (lf 936830091722645524) (lf 14027399365) (lf 14027399365)) (node (lf 1040503) (lf 7305793455477668479024) (lf 1040503) (lf 1040503))) (node (node (lf 1270046982634954770) (lf 1026927928699289640) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9002857885867424759972) (lf 9298194927933650157598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1071965570952183878) (lf 14430134419) (lf 14430134419)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 123158725681224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187741) (lf 1080987067951743028) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007367) (lf 8781343810401557757964) (lf 15504007367) (lf 15504007367))) (node (node (lf 147336437276676) (lf 3342701) (lf 147336437276676) (lf 147336437276676)) (node (lf 163830319906850) (lf 1008898685708599320) (lf 163830319906850) (lf 163830319906850)) (node (lf 1614019) (lf 806241099718197260) (lf 1614019) (lf 1614019)) (node (lf 132507191877809) (lf 8781388850795878055956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339658901) (lf 900805696709787676) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 8412553052910864777244) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695939) (lf 1071955127940530202) (lf 1695939) (lf 1695939)) (lf 16980598971)) (node (node (lf 4093878299) (lf 123158389948460) (lf 4093878299) (lf 4093878299)) (node (lf 1564823) (lf 9297996775047603634216) (lf 1564823) (lf 1564823)) (node (lf 1098995421161226388) (lf 5682236760618164142088) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 123159665205334) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139100905971869) (lf 9298239993616737894484) (lf 139100905971869) (lf 139100905971869)) (node (lf 16174882985) (lf 7305793435686459179020) (lf 16174882985) (lf 16174882985))) (node (node (lf 10671480967) (lf 3375481) (lf 10671480967) (lf 10671480967)) (node (lf 26941055082509) (lf 1080987066072694808) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 1112473779885522958) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007251) (lf 7305649328194964455450) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 1135014318951071772) (lf 5838725143) (lf 5838725143)) (node (lf 16174686383) (lf 1080987066341130268) (lf 16174686383) (lf 16174686383)) (node (lf 7449747535) (lf 891811144321777712) (lf 7449747535) (lf 7449747535)) (lf 8523833455)) (node (node (lf 86321998758028) (lf 123158389964846) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120639513) (lf 1008901985585709100) (lf 8120639513) (lf 8120639513)) (node (lf 15101141145) (lf 6936669400828223897608) (lf 15101141145) (lf 15101141145)) (lf 3293467))) (node (node (node (lf 13355786375) (lf 3342673) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 1080989267981631588) (lf 15503581351) (lf 15503581351)) (node (lf 8523341871) (lf 630578722608611336) (lf 8523341871) (lf 8523341871)) (node (lf 1639378441600794668) (lf 7674539167076483022862) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 936845489046913160) (lf 702645109250031640) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 103365905588364) (lf 1008898685977034780) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535120437257) (lf 936826795805245454) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121131061) (lf 7305703376888051138596) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410069) (lf 1080971123556745246) (lf 3825410069) (lf 3825410069)) (node (lf 1466531) (lf 6420241643651337650206) (lf 1466531) (lf 1466531)) (node (lf 184723389923400) (lf 1112519962461585468) (lf 184723389923400) (lf 184723389923400)) (lf 139654890127584)) (node (node (lf 105014032031887) (lf 1080971125033140276) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844221082) (lf 9298023798844391161900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 192422991282254) (lf 7231970428395444469768) (lf 192422991282254) (lf 192422991282254)) (lf 3522857))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 548869) (lf 548869)) (node (lf 104464276177038) (lf 900827140340645946) (lf 104464276177038) (lf 104464276177038)) (node (lf 1548349) (lf 8855392013067104190508) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 7674728314962298044424) (lf 6913040483) (lf 6913040483))) (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 1144039659006836836) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114341567) (lf 806234502379896840) (lf 17114341567) (lf 17114341567)) (node (lf 69826438291503) (lf 7305649321597894688782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 878296495538143256) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 6862963500321660567580) (lf 4228259887) (lf 4228259887)) (node (lf 114912455614661) (lf 1112519959374577678) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564533) (lf 7674692301558441803812) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893321) (lf 878297596123529256) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 9297942726354516951070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 936856480001851443) (lf 15101206733) (lf 15101206733)) (lf 138554573062336))) (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 1026926277485690944) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311901) (lf 123156980236334) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 6493920523659648335884) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520453) (lf 3391845) (lf 11342520453) (lf 11342520453)) (node (lf 11879653541) (lf 6420169582758764707864) (lf 11879653541) (lf 11879653541)) (node (lf 12953575601) (lf 1071955126732570632) (lf 12953575601) (lf 12953575601)) (node (lf 1974385) (lf 8781541969884674048014) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 756690508633669660) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780697969049742) (lf 8412499009715336232988) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712329) (lf 1071938083161489428) (lf 1712329) (lf 1712329)) (node (lf 2023639) (lf 8781587024572645507120) (lf 2023639) (lf 2023639))) (node (node (lf 8043492070650799079562) (lf 1135014319756378152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516119) (lf 7822194198753371848744) (lf 516119) (lf 516119)) (node (lf 7852433477) (lf 5239505895649074839560) (lf 7852433477) (lf 7852433477)) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 1135017070347386952) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399599773) (lf 9298113878533520130106) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407143297191) (lf 7674584201973245181964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11611119757) (lf 3309935) (lf 11611119757) (lf 11611119757)) (node (lf 3288703013) (lf 8412490000317058220056) (lf 3288703013) (lf 3288703013)) (node (lf 55531042054213) (lf 882803942651101196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007733) (lf 8781442893991406600212) (lf 1007733) (lf 1007733))) (node (node (lf 99516339626117) (lf 123155772432412) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681343016) (lf 8855301932278463594524) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1925315) (lf 891811143516471332) (lf 1925315) (lf 1925315)) (lf 16846119099)) (node (node (lf 237581) (lf 1080971124496269356) (lf 237581) (lf 237581)) (node (lf 9076653869361316282518) (lf 1008922876038512680) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134423) (lf 7305550239107557474312) (lf 14430134423) (lf 14430134423)) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 1135032465456332900) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131956832010408) (lf 8781587004781436207116) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 11879440525) (lf 3506553) (lf 11879440525) (lf 11879440525)) (node (lf 33538124849165) (lf 7084261378811794538524) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768159698950) (lf 846775145766289422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056419) (lf 7674638252865355120666) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 878300893987373086) (lf 14429659287) (lf 14429659287)) (node (lf 16174686381) (lf 1026906485001322524) (lf 16174686381) (lf 16174686381)) (node (lf 909391) (lf 1112503468981616688) (lf 909391) (lf 909391)) (lf 1148555360443678910)) (node (node (lf 1302559) (lf 107214061633582) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 1008905284120641580) (lf 12953526425) (lf 12953526425)) (node (lf 123159665246360) (lf 6493992579054663139336) (lf 123159665246360) (lf 123159665246360)) (lf 3293473)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 4362330137) (lf 1026922978950807610) (lf 4362330137) (lf 4362330137)) (node (lf 68723839311931) (lf 1080987067414872108) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789603) (lf 8781587002582412951560) (lf 15369789603) (lf 15369789603))) (node (node (lf 40134925950983) (lf 3244381) (lf 40134925950983) (lf 40134925950983)) (node (lf 89462576903014139050622984) (lf 1135033563021803622) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12819226783) (lf 846775145363636232) (lf 12819226783) (lf 12819226783)) (node (lf 13503584177088541343790) (lf 7231916388498450808846) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 82814444134824463330082835) (lf 878307490654584856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 7895981168451274506268) (lf 7449468967) (lf 7449468967)) (node (lf 14027399367) (lf 806241100255068180) (lf 14027399367) (lf 14027399367)) (node (lf 16980549813) (lf 7674737337554715590692) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 864783491928686632) (lf 12416393353) (lf 12416393353)) (node (lf 103916265447573) (lf 8412553054010376405022) (lf 103916265447573) (lf 103916265447573)) (node (lf 16175079633) (lf 1071964470836232243) (lf 16175079633) (lf 16175079633)) (lf 3252619))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 107215269593152) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570745373) (lf 7084387492795500675124) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 3424615) (lf 13490135177) (lf 13490135177)) (node (lf 12416589993) (lf 1008892088638734360) (lf 12416589993) (lf 12416589993)) (node (lf 12953526449) (lf 1112467182681440268) (lf 12953526449) (lf 12953526449)) (node (lf 7583965233) (lf 7231817312605183361044) (lf 7583965233) (lf 7583965233))) (node (node (lf 83418980840616371656237074) (lf 878296495806578716) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 6862999529118679597084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 647235) (lf 846775146571595802) (lf 647235) (lf 647235)) (node (lf 2056315) (lf 7674737350748855124028) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 878304193461829676) (lf 1286173) (lf 1286173)) (node (lf 1515687) (lf 9297942731852075089960) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 6493884492663606050824) (lf 14295916741) (lf 14295916741)) (lf 3260685))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 1026937276360065108) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138589) (lf 1135009369001230394) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023721) (lf 7305703363693911605260) (lf 15504023721) (lf 15504023721))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094009381) (lf 7379508360984463310872) (lf 4094009381) (lf 4094009381)) (node (lf 11953940565910645915652) (lf 936847138179645452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007699) (lf 7305793440084505690132) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957885309074) (lf 1035935127148740636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124835161333678120) (lf 1008922875233206300) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8634058124478226382986) (lf 936838890433151012) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1024117)) (node (node (lf 4093878293) (lf 878300895061114926) (lf 4093878293) (lf 4093878293)) (node (lf 3825639449) (lf 1135030262674980904) (lf 3825639449) (lf 3825639449)) (node (lf 14430150809) (lf 6493920521460625080328) (lf 14430150809) (lf 14430150809)) (lf 3408153))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 11342766243) (lf 131956428636227) (lf 11342766243) (lf 11342766243)) (node (lf 4362592315) (lf 9372081023002843512934) (lf 4362592315) (lf 4362592315)) (node (lf 8389533797) (lf 7305577264003856629774) (lf 8389533797) (lf 8389533797))) (node (node (lf 14027202703) (lf 3416479) (lf 14027202703) (lf 14027202703)) (node (lf 103915728511141) (lf 9297870667660967264284) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 1112496869630050318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 954870333990141982) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 1080949680529866780) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040730831) (lf 891816092325429308) (lf 16040730831) (lf 16040730831)) (lf 17114734817)) (node (node (lf 253975) (lf 878307492533633076) (lf 253975) (lf 253975)) (node (lf 4228358203) (lf 7084387488397454164012) (lf 4228358203) (lf 4228358203)) (node (lf 8389304349) (lf 7674584199774221926408) (lf 8389304349) (lf 8389304349)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 158333969612828) (lf 107214866939962) (lf 158333969612828) (lf 158333969612828)) (node (lf 33539064438813) (lf 9298239971626505338924) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778806341) (lf 6493893502061884063756) (lf 6778806341) (lf 6778806341))) (node (node (lf 9740205152082650513412) (lf 3162463) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920724719606218129416) (lf 1135039060579942512) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1581121) (lf 1112496869227397128) (lf 1581121) (lf 1581121)) (node (lf 140203907735727) (lf 7231970431693979353102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10403111059) (lf 123158389784600) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 8855211860285916020764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13490512009) (lf 1112496870032703508) (lf 13490512009) (lf 13490512009)) (node (lf 1135041811574325428) (lf 7305757426680649449520) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10404224882845128286226) (lf 963877533915988008) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 134702859460757) (lf 1080987066475347998) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698586323) (lf 936857582130823238) (lf 14698586323) (lf 14698586323)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3309885) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 954873085252239432) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899516968988) (lf 8412580087702768582708) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13208400238163494748198) (lf 7231817308207136849932) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1171595) (lf 3244397) (lf 1171595) (lf 1171595)) (node (lf 3959808045) (lf 6346391613663047041048) (lf 3959808045) (lf 3959808045)) (node (lf 581699) (lf 1112473779751305228) (lf 581699) (lf 581699)) (node (lf 16175194289) (lf 6936714443421567451156) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516071190675) (lf 878300893853155356) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622125) (lf 7084387479601361141788) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794253) (lf 936847139119169562) (lf 1794253) (lf 1794253)) (node (lf 17114833147) (lf 8781587035567761784900) (lf 17114833147) (lf 17114833147))) (node (node (lf 237595) (lf 954857688331354156) (lf 237595) (lf 237595)) (node (lf 1466535) (lf 810740299956912168) (lf 1466535) (lf 1466535)) (node (lf 14295802005) (lf 7674476113383164837896) (lf 14295802005) (lf 14295802005)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 1135023663659057236) (lf 125905692565637) (lf 125905692565637)) (node (lf 139101174472861) (lf 1026943874570682452) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175112393) (lf 7305757406889440149516) (lf 16175112393) (lf 16175112393))) (node (node (lf 1216014783430647814) (lf 3473779) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 499757) (lf 7822284261949826400280) (lf 499757) (lf 499757)) (node (lf 8412670170696942895236) (lf 1071933685114978316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023669) (lf 8781541973183208931348) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 85771236081692) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 1008923974744850460) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 1112492473865175088) (lf 1695823) (lf 1695823)) (lf 16980549821)) (node (node (lf 103914386186381) (lf 954870335063883822) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120705081) (lf 6641611587432091074604) (lf 8120705081) (lf 8120705081)) (node (lf 15101239497) (lf 7674512142180183867400) (lf 15101239497) (lf 15101239497)) (lf 3195163))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 11745419427) (lf 139653010710654) (lf 11745419427) (lf 11745419427)) (node (lf 4228341807) (lf 114361222750288) (lf 4228341807) (lf 4228341807)) (node (lf 200118633267244) (lf 6936669404126758780942) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 14027202697) (lf 3441023) (lf 14027202697) (lf 14027202697)) (node (lf 846773498580074636) (lf 6862945485923151052828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535120453701) (lf 1112497969141694478) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389599349) (lf 8781587012478017601562) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 1026907585788018718) (lf 1677910037) (lf 1677910037)) (node (lf 417811) (lf 9372080982320913285148) (lf 417811) (lf 417811)) (node (lf 16040714383) (lf 936852084572684348) (lf 16040714383) (lf 16040714383)) (lf 16980517057)) (node (node (lf 2080595991) (lf 1026919680415924276) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665754) (lf 7822284272944942678060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 191323345420316) (lf 7305703361494888349704) (lf 191323345420316) (lf 191323345420316)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 35738221977629) (lf 9297996778346138517550) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789637) (lf 7674485122781442850828) (lf 15369789637) (lf 15369789637))) (node (node (lf 13490004103) (lf 3342687) (lf 13490004103) (lf 13490004103)) (node (lf 11879653543) (lf 1144052853146370172) (lf 11879653543) (lf 11879653543)) (node (lf 4362543153) (lf 1112497968739041288) (lf 4362543153) (lf 4362543153)) (node (lf 8855513644349823500462) (lf 7305793436785970806798) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29138736029715) (lf 107212585238552) (lf 29138736029715) (lf 29138736029715)) (node (lf 131404458762415) (lf 6862972507520915324956) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455598217) (lf 936847138716516372) (lf 114912455598217) (lf 114912455598217)) (node (lf 974951) (lf 7674728336952530599984) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 9298239963929923944478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 1071971067906097203) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608580) (lf 1026930679290298440) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472891) (lf 1008911882130030650) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 6493992581253686394892) (lf 16040911047) (lf 16040911047))) (node (node (lf 147337511018500) (lf 3162479) (lf 147337511018500) (lf 147337511018500)) (node (lf 163831125229612) (lf 8412471985918548705304) (lf 163831125229612) (lf 163831125229612)) (node (lf 1630403) (lf 1112485874379390988) (lf 1630403) (lf 1630403)) (node (lf 1974481) (lf 6936768486617095995412) (lf 1974481) (lf 1974481))) (node (node (lf 117108525703317) (lf 900827138327379996) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 8855274910680699322396) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794255) (lf 806241101328810020) (lf 1794255) (lf 1794255)) (lf 17114816747)) (node (node (lf 1946329101) (lf 1026915282369413164) (lf 1946329101) (lf 1946329101)) (node (lf 2023615) (lf 1008911880922071080) (lf 2023615) (lf 2023615)) (node (lf 1761367) (lf 6051171642093026263048) (lf 1761367) (lf 1761367)) (lf 3490067))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 1026938372113596502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905906333) (lf 9372026969911710318676) (lf 139100905906333) (lf 139100905906333)) (node (lf 131956832239816) (lf 7674728317161321299980) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 11745222791) (lf 3408249) (lf 11745222791) (lf 11745222791)) (node (lf 3288703013) (lf 123155503841304) (lf 3288703013) (lf 3288703013)) (node (lf 47833655336967) (lf 738668407637180430) (lf 47833655336967) (lf 47833655336967)) (node (lf 2007219) (lf 7674584209669826576410) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 1144021518205829148) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751766697) (lf 123155772276764) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465167) (lf 1112497971423395888) (lf 5436465167) (lf 5436465167)) (lf 14093884496544902529086)) (node (node (lf 103364630364308) (lf 1026916381881040942) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953526453) (lf 8412499018511429255212) (lf 12953526453) (lf 12953526453)) (node (lf 123159665344712) (lf 7231817306008113594376) (lf 123159665344712) (lf 123159665344712)) (lf 3326235))) (node (node (node (lf 10134610055) (lf 3375445) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 125353654681700) (lf 15503515783) (lf 15503515783)) (node (lf 8523341855) (lf 1112466082901360648) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 8781343811501069385742) (lf 1957999) (lf 1957999))) (node (node (lf 114361021612172) (lf 878287699444989976) (lf 114361021612172) (lf 114361021612172)) (node (lf 103365704188044) (lf 8855193845887406506012) (lf 103365704188044) (lf 103365704188044)) (node (lf 1477224663142154308) (lf 1112503466699915278) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8389566565) (lf 7674638258362913259556) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410057) (lf 107212987891742) (lf 3825410057) (lf 3825410057)) (node (lf 1466515) (lf 1008900885134540830) (lf 1466515) (lf 1466515)) (node (lf 1513271052884099144) (lf 891820483057057843) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 139654890127552)) (node (node (lf 855771350710796430) (lf 107214464286772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1126004373065261234) (lf 8412616112101741101100) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 192420306862110) (lf 7305757404690416893960) (lf 192420306862110) (lf 192420306862110)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p45235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425e1c88150a11b3e0c45950758606125c1a648358ab641d441a80e91e5d20d60e4883503ce423283dc8ed20f5423624e82e3212e19e241ac49d0ab641d40748834a0ef23b444685f4906b0b8c84980b70aae19e445a88b9211a23b44628ef5101e20d41a68351086e10cc181828305120e041f680e31e1e008c00b8025034a031c12d50758ab641d472b8f2f05ca41dc0768dfea1330c0c15e507583920b8c24e907503ce19e424e9097916a23b43f18216a0eb0b8c05b855720f623b4407834d06a20c0c0718017004a01dc33c828305c60ccc45c88bb118a227441a87b1018236d414490751c8942560da8ef4a12703940748e0aa12316840a8508f918a20d2846c8b9118a20d41f88432a11720ec3d950898d661d8435047e5918a1f92843c80f069942163ff88eb1019420e476888ca10322e47be85f4a0ff038c83ec077020541ee45a8678a0f312f42aa80590c52135283bc03920b941d621b838105fa096a839c1c5018141c601c80bea0df14e4299863f20db1adc34f42a9855202ca835c039012d41a6082814ca0cf05342278150a00706cc820810920051f6e46287daa0cb014c05950638eaa1d5c379506180fa1434277505f845a0bea82ed04b017d416e2db814ca0af1d4c82b50598d661e1a82bc2ed03a219e482acf530181414e33c9051a072224a827c5350a7641361bf837d0069412e7a98678a0930a2411c50478c7e142c2774813913a204a822c8950be53ffe0228ffea0870acc0c480b2a08301040df80bca07f09ac126503d8082030c81dcf530ced40e644e88baa06f155406743fd80be135a1cec37b08820e7c1ce83fd00b6091c0898034a06b014c29184d6a0671cc438e86850ebd40c61bc813d07c60e7a817c21f0fdd40b605f902b8f6620ec438c8710a6140a64248874a04f0114812c0bf204715f4810c7b3107621f280fc0b71f5d1e8646d87a0a0330c9c13e869a9fb702dc05a901901fd23c67ed88f0a03b1edc80dc8ed11693ef67de8388a02702d405b80af01f13e868098fa10d7e406629d80b50a8602dc2c8852901f10fde156825a832b0dcc0ca83f6a02f06dc80ac37307ed404e3028fa0a02302b407c500f907a23ce47988f0a01b07e40cc500b82120662804cffd017d401e3db884991da2122802c6b50b21400e0cc90019eb21ea27ffc0bd09963ff63d9883b10a13fee44b88eb10e53fe62b2807101823fde7ad80d49037238c40d4ff5824e0e22414c8f310510bde12582f68e5b1c6c3964ff3891e0c9a7f8c0b9088a3e4a7d7c4831fe13eb60ae85930b8508161028388865b0cb47d68faf09f20b4c7874ff184e20d541934fef8a8614ec7f6c5270b213f161b886fd0e360f447e24feb89221a7a7f4c0b505f93f9e0c581509fcb0a447b2c3a91eca1fda7f1c02b00323f241d0844d04bd3f861348fd8903f123440f438986e20e227efc8ef11013f467e881809fbb0de422883df0e1e0e7a7edc8f311b93f661ed8fcd8e363f327ebcfcb05291fee46787fa9fab02e405b8200903f02e41bd874308091e6e1d4881f0f3623743954fd39082238647188e09fa31e5c47343a386f20e8a7e7c69706553f0605c837b1f813f3614a872b1f971fec46788e49f930de41ef839e9f8f0f6c38d83710dfa08c47e2c72b070e081640c88de840308041de82049f8708543d58ead91da1f8a421c1bb1d591e663cc88429f8312041fe48b1919e22c23e7c8ef0f9d23463cd88d10da93efe40c87ce9f7b20fc40cc8ef10313eee3cd881f07511fe647187f8915723cc45548cd919e23327dcc6eb078d3e8e39b86f28043008400c8fa29f6f19041e34fb58e260e823e8c4f719351e5e3cb87d09f6737bc27b8dea9f630dec39187430de53ebe05a82d91cbd3eb605a84fd09f60b6472e4fab86f20e721d0c37907413ea60c580b29f4f0b4c05a8fa585b238fa7d1c52d01653e8605b80b501fd3e7e11982909f3b22ac47987f6910723cc441432d816a3e6c168832c9f3736dc6d984f71b690cb605a82d91b590cae19583bb06593e6611282809f2f21343e3c8c50f8d3e561bd83ff0dc20f1a1cdc37907353e4e1bd873d08053e461eb83d117653e3e1bd83fc9f1b1c343ac4f8b895e129c1e34f89916e212e46d884a9e9b01647a64809862e0ea440488e3104513be25f84ee9017233c4054f8780860b7405f834b1f0b1eac476880e9f0723ac3ff478f817e1eb43c7884b09993e0606085f51eff1ebc7bec8c511213dee25a861b0999201625a861b009613323c9c79310093de602584b5099a08f47bbc84f0fe722743f94f75891e0f1a400c8ed10013dce18680d69ee3035c7aacf5510011fbe02187ef017d3dbe025828909f23db603580969ed70c2c15e4f6991de234a429c8eb10a53d9e35586769ecb23cc40f4f638066009431f84ee9ec305ec10a4f5f8ffe23ac3d44f5d80e2035a7adc7a90f6b23ac3da4f5991d61f527abc7d71eab23b43db4f53917622743d847ef84761eb409dc8db0fdd04d609a813b00693d463928275078d3d3e2bb80e284a7091412980349e9b155426a4f4b8e461a647a4c27d0c9130de1e883d7186d3d1e2e581670bd13d1606381e49e870d847a0c0c706013cfe1e58371046e10741c34f3d855e0a7c1e34f3b87961024250424d8c0e18d2120c241049a00d2394c71b0e512b4e1e583d515a5) (q (ReplayFast.packedGroup 6 0x133a8aec00f0475456e463868ca2a33d648a88198a2b3035c8abc8230f6d45562d085f2a2a73d640ce915180221f328a7c62f0eb61a2a8a6c113034d452e7009149807202f289ad1351e31451e2b9863f0d3d451603280d4a2870b9483851418ae613b289fc6210c2718ec309513d80ca44ba89dc0650626035a89cc06501ad44de2ba808301c544d618480d8a2530c2415f511f855a02ca875c7b5061a035c854c00d0f9942263a1848d07fd411e1868f5ca08707e481fd00d1fdb002406a4fe58a2a13ba7f1c63f09dd3eb604188449e8f12dc3e64f3b81ae23be00582bc91db0c247ae48eb8612035a471c0391fc91e3e022878e91b71c9c7a348d98ab2447a46bc3df1fc5235625a912891a715dc87548cf8c0a3fb245fc66d211122a60279042914f1c847d648a38e3e40fa126c71f049918de38f86368c731c7c31c46358e3e18d2265c4b50995133e25a84ce899b12d4266472b8e361caa2e1c7210b851d7e38e875e89cf12dc27344e5896e1392271c4b709c50e1e1b8838687170dc41c544e1896e1382450c46f1e7521a61bd90a8908b15cc8234831908a20c23fec8450ff91f4e42287d29077238c43447bf91c61efa3cac83b0f2920e641d8838900f20ec40347f590761fd23efc83b0fbd1f2e41d87ca8f7b20ec3de482391da208a3c5c8ed0f151fb647687ec821f228408748639142218a44ec8cf115121864678860912f23bc469486f91de229a415c8ef1055182e44e860a906f227441b415f91b6057a3c6c8db0f19215e46d88568f9b23ac3e6478991d61e22436c8eb117d21ae47588968dab236436a486991aa1b52433c8d70da9182e451860a8a6321b4298482590d614c2411c8690a61208643785308f9b219c29843a9904a0ea23dfc82307511e4641083a882bf1f340af410f8f7e043a00ac79100291e2e3c580148f2b1e5400a478d8f1a00523c4c789002944ce29b81a69ebb15947ae503780a6135281ac4bd206940ce05a90369f2311f481943fd897a0ff27b1c3db1f2106a605c81a8834b02e40d241ab817206aa0d6c0b9035913ce25f84f289d712fc2754f4f816e3d3a071c0b701c52b4e1eb8ad2880b0dec202440386f6100a3b3c7230ecd069e05c81a68b3f13042cf40cf816a033a269c4bd09a5046e1bf811a873f0de41cf4f498e4a3d22324c7250c913cfe3838f3e89e312fc27844ed897e13b2309c4c30c25134625e84d089b312f426c44d7897a135a26ac4bd09a908ae1be822a9e9b15cc7b145cb8e4e172a462c4bd1e99230e461889b918a226a898c8490f3d44be0fc80d4a25b0c647cc48c7913a231a895c61f0c4a1bca117c22f02551eae47687aaa2530114175861b0f1d1eae3d59126a24b01e4892512785b202fa892c07b078d3f96835809507b23f927cecf9d0521448e7c486768f4f20ec3d35121a1ea02f288fc4fb0afd44763a985f4a23701ac83551178a4e179a419c833222e15847975119868a086a7b4c3a90daa3da441051178d5e1eca132c2ab078d0976132801d04b942861f890da906715844194ab78e161d62448c3df07ce052a446c17b156d20ce2ad8753059212740e485f511262244446889d118a23b441b87af0fc610dc06083811066398a849c1fb078d20ce24e9093043605d40bd88331daa0154850511583a6052a889c00f033920ce77a81eb10654446005809291031584440510f8fc2085a886d0510cf5442e15983c69177071445d51098f261f7284ac8dd0e51209e1d48845104d20ce84a88328faf23b43eb510787ca12c2882c8f711c21ca2881c5b10b721bca880c21b1d5b3ab44464835906a224287fc6690cce183432450fd80a20ab413248339dea127441950fb897a154426950f9838e06dc71a50f78f3e43d647687aaa1e716842f450f1897a017c26a50ef9122231442650cb8ea619e23ffd0cb0ffd43b61d683289f0b3e141a650eb8eca0c94350440186f6122c20050e9930626cc19c89aaa1cf1d4c84050e59276031c4d950e386f61002870c38102a11f563ea812d11d61f023d9c5610f65437e3148260915f238c45748159076205286ec5950de5234e46986d490670fc441950db833a003c16050d980aa074c0898152a1ab009412f50b3804a096a843c77b162d22ee0da8e3a906710cc0cd8f59106522d645a88ed210d20d646287a28f67436441a87b31cae03a485947b385ca18140e380c10f62227445d86770f6620ec44a90d51e521afc2f984c70a4e314a86cc8350ab63cba86bc5f320eb420c43a47c3916a23b443a47838f0641d4350409b91da1f0a04cc09b0002026286ac55721a31afc2a890d0a1a70ef425850d18a3616427f6c6bf1fd9433e3d787e504351f1646d87c4a19b04240ce50cb91d6211a443c8e3110d4326138832887ff0dec1ff50c7a016084c862c7d511d61f82861c6b30ef91fa641d87e8a183153c85fc66d0cd61bca85ecbef018e2cda41ac753106941fe05b907ea177127410b50b9850e025a85bc3df096142d625e80530a461352852c391078d22062ad85671e711f3e3e78880906b20d485290b38ad23a62858c2cd0cf142ae2ad90aaa15f05d40a650ad8db61b9c3ac50ab8ad23a92852c1c9214942a639e83fea14f130c37950a5859242068408678a147015c850c1d30226052a84fc3e7096142763ff88eb1065426e0a88381047d) (ReplayFast.packedGroup 6 0x1d1c923853f002e45c4071524789a6135430f91c2a3e3079c10a511b80d612dc72c8039038e02f43d687c50f421ea43d887f31dda0784937911b1d96017426b861505d6493c8f3c105001e054c1c0823ca23701ac25b817b021208bc04944e5a12e3964700921f09ca235479544e59cb200e40e380bd0f5e3df43f287a91eb21ec43f988891d3602dc25e84e51e5e15d404184ed24f617cc76585a100ba134c26b85370c2a0bac88d8113006a0874926823d035a0e040f3815123a305d410a511b9cb2071c77681e124e1139672c8039038e02f43d687a10f52214c3d8903900d6446c90e809505063b2c0ba85b700ba135c30a82eb0bca16fc272862f0cee1a9c333509791123a6c78392471e56425c041925f1e5d425e78392471e5639647008039038e02f4845921f23a23c1c9238f2b096a47c472c8e010072071c05e87af0fca1eb4425921f11123a6c05b8d751af2132c26691e70b421854765811300b6499479784bf0aea13b401a85c9044a425c071810306ba0d5c334509780b6044c0f381fd042a0f1c0ba9096a4cb3c1c93292479cb238040e3921f23e2017c72c8039017a1eb43e2862907fa13542d085b70a6e0794765817b025a04140079247035549ee08e817b03ca2ab42e98b4aa4f3092401a527783d649d62b385fea3e3487c70088891d3649d4795927701063cbc27c91f0a4ef396401c81c7017a422c93b91d189f23cbc7f191d0a4ef12d40f08eed1cb200e40e380bd0f5e1f943d6884b0f523d6426591e70b423b2c02d9270a4eb3bb472c8e010072071c05e87ad0f8a487c93792738c520ff2938c1eb24ce46dc10a8105215e3b2a937c5a10b6e3b2c0bd9232a4db07ac801526b90621b52933c1eb033108be1178788a3d306fc8f4921ca43f499c90f5269831a425a933c52124cb497c7955263864a41fa92fce011cb200e40e380bd096a422c92f526180fe02041e3525f8ac221c28f8ce59096a479c76588d51e0e016c01c81c7017a1eb43d0806b012a05d488d82831096133430a8fff0b421ea47ac88891d363bb40f0814d004600bc08291f104be066479881e71e9e0d4c17e525d80be14dc2f685eb22c21362849c1fd2125496e0d581fd10d149661358f9d114549563d487b52461493e10f8788a4834954059514b8b6e134a862d0c50429222672c81c724823cbc28a80d11112410405e914b1d96010c03e818b249d222672c81c7248235cc6bb87a90f5e1ed443587e51efa15a40f992210bfe180c06c8215042e17cc037806d08fa0f542c988271112170a92bc065244146c60f491b10331495615880fea48b087c9235241a48a01c42b284b71cb2071c0689241000a00dc01c8041008a010c7008ecb1e563c1c0c591bd0b6e48ec29b8023029a078492381ad03ce494e8ab80d4a48301c472c81c7248149467dd87f70529493e91d8f068d4b1a8432586a4a49b0fb410e8f5ea4970634924c185078d491672c81c72489491e1f68f5f85b20b047af80c0a48b01c42908f2b24870114920d237017948fe910923d842a1f943dc4fa9809e3ea291dc05101660a9407f5239810e0f1a91bc7a9246b1ed4910c5692441402e0f4900aa4670424096523180e21594910522f80e215940f481b31eb703547ad80bca45b1a0c33b522b8c5e1992914c31301b1489e2458868a44b02f4911c7a90f6a48860f980d4a43f1454797520ba41602f290ec17b01293f8e2b98fe287eb0fcc1fa8f68a43718fc33152199ffa457a90bc7c70f5d485632184f0a4271f143ec521185ba02fa907c56903f20362906c14b0e2a0532905cffd099948263db90f5017d481e0a5814d240b1c547d5520385a245ce10f9172a4030b2c8ffd02b20e147f64118898a3f70a0c04b505b80ba416a897c569225d47e608a859ea38f00bc12f4155a38e02520a7c1550036053a8fbc2dd051241c487b906aa3eb0b2c05f51f38bd61bca8f8c4b723ce3b2c2b181131dda06ec8f7d02b017947b62448868a3d7453477651e9a1ee02f28f3c1cd0b523ffa89dc7a90f6a44ea8f2c5a90259478e7ad8f5c9e771ec43d487930f6a3cea8f0c043043e030c8efcf5f1ed547762d484caa3b743d406051d98a4223128e7c0c32116473a8ebc8451e6147563c387850e6e1d9a8e9c48d0e861d9a8e8cf31239f12d42b38870a27715ac89d51cd8b6e13628e5c52109a945d62b59174a3931f6c29851c7a262132a8e2c4b51045470e2d785b50de5470642891bfa11602f28dec0530b6e466a8ddc05502a546060249180a373001415e51b7821206e40cc51b582d205b401a51b38f6a03528d8c7db0f7203528d7c8230f6e451206dc0db1eaa0af28d6c21f057946ae0329192a3531bb431651a78c7e13aa8d2c7cd108d468e30a91a18a1623128cfc38121b146762d0919b8a46134a8ccc07d0069465e2e784eca32b3c648c9c2cd061246443db80d6a3232004184882300260af28c7c21f0f2a21c28c6d1310999462e1848f712251462610f917ba2f60af28c3c7cd230b222c2f951838b42134a8c0c6771f12457a8bfc7cb117945f61668f18a2f7201c43851798f9a22ca8bbc4b510e145d60328f72a27f089c89f517386260af28b8c31d07fd45be2ba808322db0c0c071516b844a00d28b4c5b30de5459e0e6804101854596320869ea2c716840a651618c4618ac379515f8b52))) (q (ReplayFast.packedGroup 6 0x443c4198d729aef13e401f8f6e9ae74bac78c92d51e5613e4035803f096a4a3c272917d00aa35cc6bb882510e21e8442588570fbe025c04a84cd215e132c270828d050e05e430b8619020a044c2c98eed07ea0672975d10f01ce1392971c5610f994a3e272917d03a63bb49718f2b096a443c9478575010607ac974c5151fc613b479885bf0ace4b9e8fe85fea5cb0c2c95a52e3a2fa139402a85551cb24a3a871c73d21c54b860ba8150a5bb0b7c96e528f89ca443c94792df81ca3802947c4e522fa4a3c79781d31dda07ac6b98d7700d600fc27c92b70b46169c2b084b70f9a20944118871108e222c42b88990fbe13342fa84e30c06066c30b86750e9a11ec44b92b511ea1a1c3af528f9e5e139479585550ac212dc8be8055251d4b768bc8888a56b21c43ef880725693dde7bb823aa5b711dc40452d98ac6208a8c6c7a7012d3dbe7b7861b23194b5e30686f2a56b4ad40cc52d589ca45f4969c0550aaa452a968c2cd22f219da966c7a710e14a5641388e8a51b012c30d84cea21f4b3427292950aaa3cac25a85371d3645f402a910f1dda074c089914d0356122c103856902c64a340a652c780e24b4a887d2c71d3607cc272929503264b441009221241e002407880cb201a3c645708f59066e443a969c56501a94b4627280c925294b3e2e484eca15f00fc26590af01294b1e96392cd9d36139494a87bd0aaa3cac25a856910e14b1e7008e9b03e6019406992c706123c62963d2951d3607cc8a285651e5e15ac798806501a60c0c83752959d3613948be8055252a3cac96392cd1dda074c08981f30ad244d43db87b921061f942f98215215f1684857513583e613940789134a59b12d42b491570ad212d491080092392499a965c78b2593133c2d091e6a58f3a6c94a8f2b1c024b160328569244247143db52c18782081a95fc2551f55460e27a9182a52b13948be8055229714848a54e598b6e39628bed17d09ca039494a51878b52461a959c5ff0b7e13b28bece9b256613d494a917d1e563b2c95f8f2f00fa4b0478c856903e616a42f9888b0f6a21ac06c85ff061a16fc8a08f30a18315cc86052c3861a0362960d29501e2139295fce9b22fa3cac76592bd80e216a494252bb86120aea95cc2cd0579489e0d59227034d4ade95784caa50301f494052b5801e0af27b9c56b1ee54ace8be8f2b1d964ac62d4919d255f21347be85f2a5571ed495552ad87a21caa955c3131eb94aa61e08328a54b0b043ff84cca52b45f47958ecb0b524a54700817b096a4a647978083254a13d47f18f31254f17cc2b3928aa54b16a4024919d109a21443e387a725434a840965299809201ac27c9298a54714547f152a18012025294fc17b247d4a763538668a2334464049529b80ca012494cd21d22624672948c48b035547763db87d72019467602491dca2fb13948be80e5233a13942aa805922fa4a4428684d3118a1c4403e8e9b097a02d46ba8d790ae613b427785950c1a42fc37985cd0a9e17b40f981df04022ba28ced17d1d363cc4272855500b246742b592850be600349455291a2fa13942aa80591d363cbc038919d250945f69489295010615d47658e0102f6139402c85552532134c27685cf0b9a2abc06380e722fa2b1294cc50925214a567658e0102f63a6c032923f83e648fa948ce0109ca01642aa8f2f2522148446284d30b423b2c0bd803b0be601ac272888f0f42024c07392951e314a5e33591c2a52b0a243148f06a5271f2c438529189ca38047978e9b0a42155402c84d30b4201ac942528f8a42134c946c5a1230d4a2e7be8530a513134c2d09284a50f406c7b352858be64884941c7bd112949ee8b98f551eb945c601d8065243a1e7c3eb900a9cb3142426944e59cb2071c272511b84f2184411544e59cb245c4021927b1e3202f43d8879309c9222630d8f6689cb45c472c82dd2236222474d84e500ee087c7b58f31250314647f1527f820a499a93ec283070208e293dc8891d3603ac272510b8542442a93ac18f030e0f1a938d0f5208149969338f59230945c672c81c71cb2222474d84e51e0e446c93880eb1e32499408982cb00a201dc8b880c10f5e3df425f80b7006a062c059824322aa0542938cf071cb23b2c0df917120821ebc7be85f30b4216a49398f2aa4cb4994272818b22e2222474d84e51e0e014403b911ea4df159c3e652659cb23bb40d98ecb021241043d4925f9eb2499a927c3e3073d49362638a28a48b00bc0828261070204aa90fc10924cd475e1918325078d45c629684e4a2373cbc25b84e511123a6c72c81c701d63c6417288332056030284dc3391751425e08981aa8e8b153c0d5874507fd1d1e10981e701c5139672c8e010072222474d921f038e02f43d4886b09ca1d1c79584f91e5e15d404184ed21363f8c2df81e724ea3cc23a3c4e5212e39647008039038e02f43d4886b243e222474d87471e5e15d404184ed0b7e426c0f385ff0ace475a84dc8891d36020c2ba90971cb2380401c81c7017a1ec43c980e305a2426610f90988e8f396401c81c7017a1ebc3f287b10fe612dc035911b0e8e3b2c2db805d0226134c26b85370c2a0bac84d91f1248a06b284dc1750122426a3a3ce590072071c05e87af0fca1eb43e287a10f52222474d8d751af204740bd81e501260a241178f19020a47c40d381a50a6e) (q (ReplayFast.packedGroup 6 0x4cfe17286ab0cf14cf60dd8198a67707348208f7f9efe17ca99cd30f09ee21d4424919ca66f156c411533580e2138a8b8c1b122e14cce0d982e501814cc60229126a65f3df42fc504ba096030a996d0ef0bed20e641c8894a6571f7c44a5329a0421602993c38f02954c963d887bb017e000406a532380d61382990c04501794c7e25a8045039a47ba805c17b0362042409687c11eb2402a7dfc38b1f7e060298ec6f90e514c6e01a904d04ee0f1a7bac6eb0dc209f47ba473b8e721cec2a7531981c2081a98bc47d0ebd4c5600b802504c54c4e1a380970606018c071531186160afa987c4f70af94c3637e872aa6171cd480a53098e621d7a983c70107aa10847fa53058aa240da981c45d20614c0637d92d48803067c200525383f2494a1ecc7ad21ea212c7bd83d909994bfe02192fd85d602fa97dc00101794bce42b88d89e8f034c9798f46a5f30bc406752f789261d9a97ac045096a40b2979c55b09ea4baa978c87325df12d43e652ed8f9a22cc33c5259844209b415e43d980d61e7c42a8095012e138c1ec9258a5d712d494752e98ff62072972d29122991eae3d58874a5bf19c426652d58e564b2e7e984a0a57f1564952c4b7251f3cc42be5169807648722ddc5bb22d149260e9914ca3d704140a85023a04647a601c9126a26b38042be4f47a26a034c2ad91b31e8e21ca8d9c4f50af946568d9879ca2fb14c47be85f0a2c7087c16051358a423ca2894d1b310e540be0f48eed8abe3bb42be4f738f7a21f2798c7cd10e53bb643987b522893b2e084918e9d372e143fac7f5117938063d3887c9af30b448174d7580d635ce01c91e8970b087c11d485790ae21da3a3d0750bf1139681080be85531ed4406418990260d42069c0d31c0235cc03e84bf09ca01343a381af016a35d46bc8b8509ea3a6c299853709da13bc0e181b71d963bb48a6811302de00d40d5861104f2122c11583c703120aa278cc5691e5d3a6e0698e0109ca1d1c0d7804d01e23c640728e9b0612033c1628b8509ea35cc03e8fe31e6215ac3558f73101a0d3410680d923221eda7b9c3090f6a3e0c7b990c180164ae2852c4bf21812e160698e011ae601f43a381af1aea35e48be8b850a6614dc0db8eed022645340d5848b0a3222a427684ef02de190c1e347ff80961ffc7bd4b85a2fa034c7008d7300fa12fc272804d0e8e06bc05a80cf01e203941628f191d362e1408985690a323f8c01a91351e6208743db88011ed52e1627280d31c02039474d81f301e23c641848d7300fa14647f1832b04022e12797c1f301b13c1e01180b29ae73c1c6b98f2e9e570ec41d682069e0f139406992de9ae73a6c2b2807101a6380427280f12329034e2728d730aaa3cac8f584f91e5e13d43a381af03863b2c29b81b71dda453408981ab09160fb40f38055007e14cc6ba8d7922523a6c92490a501a6021c0428f071e320f1c10f861b031a4afc8b184cea25313946b985551e5647ac27c8f2f0e8e06bc0e18ecb0a6e06dc776914d03ce12d42999128a14b13946b985551e5647ac27c8f2f09ea1d1c0d781c31d9614dc0db8eed229a044c0d5848b07da079c02a85331aea35e474d80d31e320bc41539249004a021c04290a504b5492627685c9040d47ae3a384e51ae606dc7768537035e070c765811303560fb42aa8f2b007e4a942728d730e8e06bc0e18ecb0a6e06dc776914d022606ac8f583ed03ce155479584b50a66492478c80d31d3644a604192e881a70b34032912906121e4c3dd80d2a49347ac3a381af09ca35cc0e18ecb0a6e06dc776914d03ce039c74d80652492211c3da914501a615ac181928ea49313941788747035e35cc0e18ecb0a6e06dc776914d022606ac24580550aaa3cac01f8d751af2133426586150b420a9c12f825d029a08941f19248a57f35cc3a381af03863b2c29b81b71dda044c0d583ed109e1e4c161830306264a3e8378f30a3d73cbc94791eb1e314a96783821f0c360b4c952528f89ca35cc797806b0e8e06dc7768537035e070c765811303560fb402a85551e56462c74d8833251d462e1668565231547ae2728d7300d61d1c0d781c31d9606dc776811300aa155479580e71d3615949474d739ae63cac95f84f91e5e47ac041857509ca039c9658f18a57f47ac95f8575010613940738f191ae63cac965c4b50a2a3f8c2778f310c5e159c35592e4a57f3cbc03584e50e8e06bc8be80551ae63cac0db8eed02261584947c4b510461f343cf8847215d47ae6b98f2b007e12d40458747035e139474d806522fa01540f980cf02020b141788f070c36087c2b491450f6e1fb442492caa00f00fc2b284f9228a401c266517d8e8e070c765510f8e264afa6b9c4e500b235cc8a58eca9ae7070c3a3c4e5221e4b7c8878d730aea020c96a8f2b096a1d1c29b92e9251e45f40f381eb23d51d1e96a8f2b221e35cc2ba8083096a13940738f190e8e13d4277862f0c7e3cc4355856709ca443c0738f1925cb0c2c8add15b10413dbe00580968e8f1394887928f22fa01540738f19019e4b547958d730aea020c25f803f016a0be47b78eed022600d410e824702a6052c2d081750996213c42688510f261f943d392b901320c0c19c87469edf4b5479584e5221e4a3c8be805501ce3c6406782c51ae6020c25a85151fc63cc42b381eb25c935ce79792eb1e32) (ReplayFast.packedGroup 6 0x11bc88984a09337150c541877914d1150e2a1899b144e1dcc534499b94d2150c40f8a0f08de103c88994252031150e2a18a271336277c5268407081e5082526c5430e961e044cd89df150e150c51384750e6202dc8898fd512ee406441e88f30ebe19fc2fd832b14be0ccc2e68a4d260229fa80cd1130c0a02d405b945493372a1c2a18a2708ea02d405b899b2032407c3029113284a5156250833301fd509642088e1289a29fa889c3d714fd40662129019137d407e2a1874b0f0140662038421284a27da4cdc99b0dee29fa4cdc99b0a86289c19c83d314fe2a1c2a18a2708ea02e405a872b11d21e642508407084e07844a545438a8651544ef4543950e1cc405c80b7203e120c4cd854306b629fc19583270dee0f6c33f83c10e562374479875f08fe444a2a1c48306b215342a180b720320caaa2acfa1095a3f0450782b728a95086a108a0ea0ab415433d545586ca26faa29c3d328a31bf496a544f85b2392aa26c6f70e55512e1348290a8931c0c1c4544788be02e405a81e11296103487c54458dfa0e1aa21c3df28831c3c7d541db827a076aa1fc829202950f60b181fea8770a9412f543991e64c22a10c0b9284150de3999014a86b12242024ff78abe3fdc8a45433817211247c95431907a50be479875ea22708244bb4ecb808e3b2a15dcf831eb2444c15d542d808a4bf47fe928ca0034cf480080c0a8570f04198542987c21c4c12883a0a84f14447f1508fa11e1ebaa12c0b504960bfa89dd13b22913f2638a81491f91508e7c5877ea84312247c741e3817202d40f1541f85b2030a461c8c30bf94f8e9f185fea83b1ef444f53d587e24f54884931085530364154834ca8370e549a45419838e0302a0bc1d9029950561a583d30699504e35393c4a823087c7b5521180864842a07c289069550361c487090e0617da9c5c0672715502e27a93cea813020c01a5407871a0aac12d540582f60a2404954038f6a21cc9e254018ad244f29ffc8eb05520d2a9fec05705ea033a7b0c1c31ec14fee24b846aa7f30fa415a53f180d613ec9f853f783ce4fd62df85fea7e70f0415a53f1a7c223629f7c3e307351a460418690a5574aac43953ed82ea086a83ad0750be94fae2a3803483db01b40f680d4a32b465404a50d5802e43529f4c56307512326346880711914f9e2b6851327cb01f427753e3913e1ef406a53e19c02025a9efc1e903354f760f491b6a7b711c440453d980224f541f887dd27af1e4c16053d587e206f40ce53d3839242ea9e8c39504b54f3e0418fe285370a6c112825aa79b47a49e5d0f510ea4f129e4c61504b94f1e99490408d2315d443d8873118e21ac30185fd03ce16fc07184f3060618bc34853c58ab616029e1c55b0afd4f0602984d6a0971d4c82553bf86e611e441346378c0e18da836c577064241b20f8c1f1228919162bb80830c8a13ba9dec55d0d521602878c55121e14eee2ae857ea1b70b5c1f8853110421f6c3c990da9ef7012c7bd884f0f2640e430d821f05a63de4160867b07024ee61f6874b08d14ede24e8350a76b06dc0cc519b809a15548cd53b3839244729d8c1c501854ebe16686af275b1604989c7c30ced4ace01f84fd09953b5e02284ca9a4f21ac3da922103e6018c95943a980d6138a046c08d0ac23b5a046c55b1db215a473980ed0119043e36d85bc811b37642b48e730106156c76c80e901de38c476381c723d21ebc3f28f7d0bea1d2c9d68ed3021e085c8f487af0fca086c3d888130ad239cc2ab81e703d607bc0fa80e306060234905809105ca0d1a046d1e90f5e3df42f985a3098e0232087c4970c0a1afc3c3408da3d21ebc7be85f30bea1c043f287ad0f421ec440980390aae14bc6928d27043605fc9898287011a0ea43c8810f0f1a18243a68896a62700e41729312a75b156c76c85512757155c46753a98c0a17a29d3c5510a0e134a9d2c1c7237f17d48df8894a74704642cf53a1a00202f29cfcf7f01814e7696d82c0a42b021c90a5239810a48e29cdc55509a54e6605683e903214e5e82187a8a72b15b42e544d980b213629c9c0650abe4e4689a8094a71f14a40c585e8a71b236c2ef538b80d23eea9c4c2a704b94e1e017801d02a14e1614893839f961caa9c0c0c705f94dfe1c5881911be4c323cdc2870f354df60d99320a6f7020c2ba84eca34f15cc8d3537986d219a29bbc58f0cd14dd61b68668a6e721bc46f537189fa15f29b7c05b02a200bc130536d8abe15f20a1c6fb0e5504e60a181390069105e2118429082e30ba5f1cbe326d62c142048b08a6d72f8c206841317c92fbe0418fe497c72c1c5f1841f17dd4da69b48bfd17da10245fa5369a6d22fbc20a8be4a6d3103c2108be2973705145cd536782ca058401a5365808a02fa9b1c55f01ad4d863598668a3770de41bf91baa6bf00fc01e8d42a0873d643da856920854d7603280711b69482e022920aa6b705ac01a53598c761a7a5cdc71507411b46479871d08fa4c5c3688fba971f157c06c4b8d97362e3c20a8b8c95972b2c564866f158d4ab637e92aca6af238446553558a5a179a9a9c0452012132a9a8c5590afd4d3e2af8e90a69b1c94391869aa6970214277534980b6052a3c7c4b50f1d483e8ee920ea68f449405950058ade40129a2c55d0f994d0e35785809fef01947fb53418b0619dc27a861509ad)))) (q (q (ReplayFast.packedGroup 6 0x97253dc04b14f5412e176904a9f7f0f3c7df53d98ad2494a980c3d72601491e2909246a36306dc8d85191859a46429eac34528a54dae16493d4a00306ec8004417882e4daa987c559261d462e038918aa7af156c4105265836e49928f0c2cb23c1468601d91a0a09300f482453d180264f629d8c6f90e554e6e01c93b0a01700ec8055319891e4c62305c4bb0c15457e024915ea66b0f44a22429b80a20a6a993c5652669452e02e914aa61711ec9854e5980ba3962866c1b92199448e89184cc9f93113c7e4530388a2510a89fc059273513662aa84d897370f8c5cd4d018e1e4c0a335c66b227d035e06b8d00a05340a4266521d8a5a19a216ac37306ea0b5416052198916460e0b18206a067120c1974fff8d561a327fdc6850c053fae7fd86029e5f40ac9984d7b831a4c9a6b4c877243d354e43a921e9a773fac34d4d2580a250ea06bc0d719a6349406b81c719a534961b983751ebd329602d93d08f93011490c9040886b12d47ff40d79e5e035c6928055086a033c2a98d9f0abe48746b486af0f8343042c0443581ae349490e8d6906e60dc40d781d903a635ec69d849d27be1f7441b82c90861035e90e8d691e5e0ddc06b8d9f0abe1f040008037007601246528d8f206606bc8d88d3b03ae35ec8cd85a105c610d23e0cd530f9206bc06b8d9f0abe4874068810128c6363c2aa837706ea0dc402693d71b3612dc3c487c110e604c48c1857ca8c70ddc1ba84b528ca1f1c00a53d786ee0dc42aa8a7f0b421f2c0984d538f9206bc06b8d9f0abe48746b4837706e201c40328d9b194a354c6c7855514fe168409887c710f24d0a6a9c7c9035e16a4a3287cb8f8a223c2f947c981ae367c2af921d1ad23cbca338d8f0d5e070c2c094650f9621f2297c5a92519035e90e8d691e5e0ddc1ba80f30aa63294032803b01ae519c0678d8f00ae12d46a9878902f60a243ce809281af03cc652803b00ca48746b4837706e60dc40d793d7096a14bc25b8d8f1b3601649d385a10262402c0bd87c90f821f1c69d88370f6a1e8c0eb80d7012635ec19c83350861487690e80f51b3d4876797921d000251a4692946328ce363c078803f1949518e2af9462a8d300eca34521da43a0194a34521da43a51a60788ca4a8cb0ddc1b885a902614876a328d25243a06bc9eb84b51b1e01640bd91a10f8e1f143d1888f012a13d48aa939aa7af0ddc1ba87890f824f5a90ed4651a4a3cbc1bb837528ce363c25a84fd0f121e7490e546780b240caa32c55f1e5e0ddc1ba805528c640cc6c784b509fa1e24439857ca8c70ddc0d781d3236234ea9ebc1af23430ddc1b8909d82f604aa797c37706e60dd41b882c51e5e35a484e8ca500ca4f5c66982f11aa600f4160880302761e3411e84b5096e18546c791a11b354f5e162837306ea00e405f93d70f614c162869036a577147c982509d9e5e35a40788cd3213a354c0e39462a13b0b141b9837505de35ec160909d2575518e7978d6901e2334c162804301861ec43c982c506e60dd416044358ea60dcc1b88435106e224c2fb54618aaa42d2824c37506e2412295dc37306e207443a984349e5f0c2416292bb0f261eec797946100ca329400082c525761e4c3d8855f23ea367c0798cd2a8c30b1495d87930f7615a447552bb86e60dd495d545f8ab213ec1d4488985be2222958c1c3256151762d785ca9ffb3ff48b3545b8abe1ed49145459a4ea02caa2bc2e528ab16048109418a89f01148fa54478ada13b2a19c8e1105950ae27b8804a18321cc3da887510020c2486088eaa84b4b6443a54218276200a9f1d0f701314c3609b8034a467020c951521f8ab615f2853c4c1214d47360d8921ea31b13f4822c03f0b5205ec0e190450f4e1f2c950516b8a4241e288ec615275d444e0d89232a1f34c4c46c501f90ce227430e50198a3623127f8c093001608ea7f4c55d0d5215fa7edc51d0c5243c27eac5cd09d53e9e25b92e29eef142c7a34aa380ba4732543c5691a4d2a0e0bd8aa294ff014c28684d294f73ddc2664a5f83e615a49f14a4d835206b408981e4944f463442846a385ba030a34ec44923d9150635185410d39283e9a2888b223927de08981a493bf12fc043916a937f1c1c1c4499b817202d44bbc1c921f1252e38a8145249d078e09e81e291af09b4341824c8a871c540a288d686c71be4015c3db0e55006605c8543150600642038f93141e00ac4df840b06c5207e1ee8142805700ac1b1c99b144d08261ed872c805702e42a18a830032101c7c98a0f081a511c4a540199336289c00c8a87103e293200cc543150600ac3aa899b144e02e400c8a0f089610144a5848b041a25da00cc99b144e11d405c80b714be1cd441e882911e64c2c3af867f0032277c0f58977091e50ac10440198e6a266c51384750056297c41e88f30ebe210447080190a862a0c34282b714f626fc1b1845b14fe27dc7b1930c8033266c5138019149b283c7d38a5e8057150c5418a4d00562a1c3b587691fb500ae05c854315063e4c5078735149a266c513846f016e3fa44df8fd500560cdc41e89df11e60cac33f875e9fab29347f489bf016a513a526c99b144e0ccc5268fa79082238453f8a6987ae1cb252fc46f0057406453440198a862a0c05c802b003250cc7f8873d080a26fc13184891f4e0cdc4ef4a4d8172150c5418f93141e) (q (ReplayFast.packedGroup 6 0x12d40eb80d3106616a43a9917c959305ec03f802329d62b2406e82650d4e069c2a488d2a26737e427c8f228483090427c9133299e375c0e9818d29da4ff4a6f51338cd6015ca678dd70226074c9069349029a0e442d894ed0de6033c2f6824b24922b2e84986412995090627a84b51c16090489981d3031a53b49fe8acaa9db044c02b80b70a6a14dc01a924929d30894849513382ea0b34705803f0aee53a4141829d05560644849811701c60c0ca768347093a034c0eb913327f953b6407881110021e8488892b8a9d33b541668e0b007e15dca7782f501a653a45c14241896a090476a811303a64d241ca8acb81a620cc94593b284830b34335857709ea02dc0bd94ed15920a74155909301c60c94132811702e6171c56580c7048215140d34acb8d4e12d405b890704a62b1c56584c70cde418c419917ca9df015c2d48175099e185412e825f07020f8c10e82252126038c18192b910061f140e18132a9db19ac02b80b729d63b5408981d3241a4d240a68395072216c406986f305c617b40e48753249206ac92d895d03fa0e7458d54eb82f62b24a74c6a70cd2539e30a915e9593539c16686b31591539e17a80c701a607043598ab0a9cb36dc27c8e62a98f0394a6354e3864a0c8c93a508d85be4232915d22b0d19535e93a85e8a9ab0b7c10f87cd29ad4b7625a92dca98f471430c94c729a65352a70c11303aa0532a6ace4729aa3942a6fc0d329bb3e9ca6dc88b2765536615086410ccd535610f82df0c36012c2b084b529aa3e9ca6bc7eb22f60cec5c254d58c3612d496854d380ee13d41568fa929a338bca67cfa7299b070c2d49184a997424c0708f98a1b715dc86d54c781ca398aa62d34510e5530617a8ca4a97b2c147e28b1884cb0a7413254b98b02454443954b590f61602a4ac1170359423684694b2a1b7039415690daa38b13dc27e8619096a4714a538df6a38b03948e252638096186c44487f50475471627b8619096a529c7275187a78a456c43a50db80ee014486d80b2a2b7156c8e250db855a01dc86d832321cf19047cc50db831e49d484992628c3352d4a608619020542f618582cd2971423684691aca14705ec3ead1cd036204243ea5053859206d41f89311221251f26d1c1eb0bfd367e8e491cc97074ecc3a9905296ff52740694ad7a036203a30cc57509ea020c27786430c7a18bc27685bf279e12d430c8f270b8a2b5c353856724de4b9c298888b03ce226c9d980e30bfa034c194875b094a418c3bf4ad7896a2b5a5bcc1b521b52b5e793856715ae3c9c2b381e725cd186630c84f50aea52f215dc49d036a0fc41a682bb10192b5e071830322b52ae60e194c48c3313d49e78575010613bc321863d09da383c16685c90b8a18643538ab916f2038c19484830912124456b4b798406122c242849315af42f43bf906301a52ae62df8ab901c60ca4241848909221e145fb877f0ba6173476c906302f616a4069849d15ad2ae625a81e721264b9c55c8f13251a16842d4808d00aa0634561c11303a6053255cc2ab0cd218548af808d031a0e4485146199c1e00fc16686191e260a2430d8e9b296518661668e0f230e439c77b81eb0c32038c1948483091242f406982f51706192c3298b7f17022de42e985cd098e024455c46199dee07ac02b82cd01c2080c2458485092642f406982f5036e186445988b91eb23df48db92670be6023408285a1072a07640a94619859a368c6cf86770cf2131c30c874b293e2b0c3c050bd9dee12740da94952179439e1668e0f298e038c19483ad09122fdc046819102f6070c87380d305ea075c55254c7859a079c84994c711721f947b093d3011a034c0c683912993044c0ea9348a98f0aac33b86790c2a1d4c069946d85ea51b28c3c4b52986079c0f580e31dee0ca42448bf71db2070c8c354c58b5217caa61c5bf25cd5306a5a84f5297f4f3c2ba80e51cce3944a5ec08309de52ee31794b6a97346b48468888a96f0c2c35584b50ace456aa5ad4ad296152ce30d82df0ced52c627e84f5279e12d4a5494ab1bf54c4e354861b05a64c4aa57d01b111152b627a80e5279e12d4a548e5329571aa42ae94a3a9461602a54c4b5294f1abca52d3c529474cdc43a54a186161a320d1c48b0346080aa41c7c327894a5602b915f1bae0e540ec92950b42520c0a981eb020a4ed294ac4cf0be200143a582c107da11a25fbc1d313ed2f6e2e98b109587174c2e6877b18122b0c5ed8bf707ae1cac0bc8305060e4a52a4fcc0f0b9a301a989d313278952760e493b31d5a42eaa4dc8810f99526605b807700a2413293cc25924f1471e00d91c6a92f0de41be8262a3f7018c8fd90d4a92b0fc477b546b83ca51ac0f05493837617d2a48c0230359523e3928727010613ca7fecffd2339523639284f2a917071c2f9525b8226496c8a65029a052487aa44cdd7239a378aa43c55b0f9952160ba82830131520e6eb94731bc552069378e0ea8ff05ec8b48009025551f60f5819aa8f70dfc1bd81aaa8f313dc2bf508fa11e1a82a3bc1e7211f1d6c30144318186423c21854758c0a1642a39c11303aa016c1ca8152a3e717b48f95471a65202f2a37c01f0066096aa36c38d04b951ae08981aca8d314f401a54658e263eaaa31c72702de0f1aa29c463033e11aaa22c7250cc1510e27e9022a87721b443953df872a) (ReplayFast.packedGroup 6 0x2cdaa94cbeb1f8a3052a93c63f09e5548602b82f52a41549624e952386160b241a6552183b20e540a9802f04c5425e0e99096aa3f3cc42bf551d86c622c645888e4a9f31abca6a4bef8aea2fba970c05b29f13a6e2ac88229977085408292e0957f2afc74d80e519754bc6978857ea97f1d643bf4cbb957e023465f91c5199a1564357947910ea21244028cbb20361c94a578615055a14b43324abf957e52fc0728e50aa3749bc42354bf81ca52faa68d4d11e255466a5d884e8fff1ffc9e154d3a3fa368aa5fcabf297e391c04694d1900a534c42754bf957e534428b94bea9a32afc7318077223e062ca68511f80a214b488f4abf81ca2afa954c3bd2551545e30d8a7aaa2b121422984b0aa2710847e255119f960a4aa87c37906fa0982a86c37f06f20544687550b8f8e04b2a84cfcb0e59541e3eb93b48307013c0c18111029954162df85e4aa0718bca505501835e17ca848c105212105de30a94f882bf041c03981770b82057aa7fc303278553f62968fa8a5bf002c00092df05792afe55f94a91c9e156404692eaa9f707540d554f984be09841ca82fca9eb0984a78c615295d539619f83371759537e3ad877ea98b15649789478a8b314b4a2c41a3830604440b9416982d2068a55fc0e5157d4f0e16991ac957f4f0c04694c51c7e20149408abea9ab012c30d82df224553162ba80770a3213bc31792812786023455f8805296e39229e1c0e527864a04729808d096a1aa4a58d4c50b0552b6244832885770b2415d548f83ce45baa40c02f04b54f0e357808d290221ec9e154818d5e40e425f949900a2145c2ba807709de13b416686790e960ab432180b30ba649d4444c889226e12142498780911312442418780811b023444491c5193f327c65184f91b31327e27e84f7193d47162ba948e911302344448e9b81ca3342653c0490c36531c427915e91131c9c39284f500ee13c427b80e5199908fe16f8e9b295d023627a80b7047e213c81c8ca7238a52b40468d63194213e46ca93cf097e020c6d0904d1112015c6a6408da95a4714653823f109a3df4423884f011a44cca4087f329aa13e4a588f0ea9ab37bca69c04b298f186ca5dc2df2072520ca575481a97652028f2c1b7007e05ec08491e4a97b0b8c8655481a97a13e4a4054bda9e253d2a40c4b5290152eea5d84f929be4ecc55c80d3252a3b52a5dcfa71c150236a5691c5194e08fc4268f7d108e213c3f99039011a13d49e784b508d2020c27a857509de4f3ca5d88892962383aa5dd4bb1e2552c601f82cd0512186c5c2408d89ea4f3c25a808d08d349bc793408d8aea13d404184ef0c7a4f3c27685c51eb212d4a5d93b315721f34069808d05ea418c94a81d9072a3bdc23481eb036e0fb40cd54af859a19daa56c103238b039465391c51cc6394411f884f2072534c723804b0c360b7ca5994838f261fcc5c2833b2359471627a94bf194f08fc425887709fa13dc65391c50c3237da8e2d4b1194f0394a5684f7047e212c43b86191c9d2afe4258877157e4ef47294abf909621dc30cc6af278908fe26280b7047e0ee41d583b70dbe1bbc30c8ccf1ac6039465084f91b2a12fc041904d00ae01546a6862d056a347c0c882890c3605ec55f461989ea02dc27e84f70c32322c63d8c9b0d5e4f3c25f8083194e413402b93c5190e52bc43a46198c320394665461980ee02dc25f9499209a013465e8cb90d5e4f3c30d82df19aa520c7b3423f8c324714a63823f29c94bb65c28fb38fea19ea756c21b1d5a17e25bfc6ab25d909061ca81d9059a52f211fd13309ea131425a8241047e2dfc27c8fb30096186c2b091e7a9aa4b425bfce0b1dea3c3c01f81eb05124a3430d82df0b4253e476a8055036e479c0ec8b7ea3cf07ac8f387e3042a05d40a685e5022204542e551e78fae1fb48f39266a9f305ec8e687dd0fb23fc63f987a11fe108fe89984c5096a08fc27c8fb300964a3430d82df0ac216842d48dd721b20e04a77c21f0f9a1fac11e423f9c163c3c01f8289251a186c16f85a10b523b5402a811303a643640a6838102ea08fc3f587f10fe604ec7c187e50f4a22dc049800b257252cc33d833d0bde086a120d133096a090444094ef29ea13e46f181eb0f9a21c444587df291206dc9d985f50336034c3a583ed29ef0bd41ca81d908d153d644084b51c163bd40f583f910461f344388ed50fc6222c3ef81b7276617d40cd821701a61d2c1f6849705ea0e5423154efa9e213e470786ab299e53bc6eb54f3801e04c2a78cf390d562b2476a94efa52a53b606994eb85c62e0a94ac1d30226015c1ca93fd029614dc0c6924901ba53b2564c4b50b52070c9534241a26612d412094df09f2378c2b082cd0f9a20844388ac911161e4c3ef82f5252a131ca73c1b70be5537e02b84b51c163bd416681eb07f23b5456482f503b20e549fe8539036e2b84a65816304061acc46954cb829e052c2d0810524c92b26069883316f10fe601f85a92145090689984f5096a09041fc84f90ac20b347d394cf104221c44458dd70f261f7c9d980d305ea0e5494a861526290fe6040807f004619ac2bb82cd1592532c0c683c721260c945fb924907f242242a480d30d421a9c5c154cb83a6015c9069349029a0e442d890930de617b49244ac99c1601fc01280571daa532c564819105560f8ca738260a997))) (q (ReplayFast.packedGroup 6 0x40e49e9d3d31ece52ec78953d3808a47d49e987a8a98301dc88f804523ea1ec43d484b527a61f342b094bb051952162e585e4a8db3d9c9c5cab91db14d46046938b26a1474630a818b0a5a023483482ad0cca18bc8e881bf28d94746046804523ea1ebc3f291d0a8db52dc76c538b808a47d43d787e5038e47460f391d0a6a3023402291f50f5a212c3d4886b00ee41a488f935127a6133c2d0888103ce14b49c553d38c363e9c787535180ee447c046804523ea1eb4425906926a2133c2d093d2a8d30de40a853d3a3ea1ea443587b1297601dc88f81e70a5a0a342b0938baa0a17fa9a8c04523ea1ea425a861b25c60a329a4d46920fd4cae9e18ebaa5eb35346a8910aa5e3410496fc7af1efa2ae294ac1b324cd47ee16c80bf268a1ea28d2d4870f5144c69e580bea2471c2c31651018e5a431e478875ea1730e341f550af8aba1a32834cfe50119413e2f494850cd13f9616c855b25e9139627293509ed3347405f4d538ab6408a6a7c3df078d352e15686689a7318543c74d1da1ea354a55fc6150cd129ee007917a82ef0a0c0bb43998b720e640a848c98f46207699591b6902f168495947a583ce17fa3d1c5a9037217ca1f9c6af07e51e6e30d92d08f230b8c3a9867c886f0c2c8c443f5871e0faa1f9c55b25e109068d28804845f15d47f2410b89060ca2046c08d157e551caa5824102160fd477f88050c36213c81c822f05d21d4c33d422f900a21343e3884f0f261fcc423861b1ac2359401f84b507e60b4c10f8b85278606741608f79050a0a2c23b874d0e9e4054416881b0f7e0e24083817900ce070c11743f381a603447cb8ec503b23dec1628805109e1e4c3f988470c3600fc25a821f170a4f0c3e6819d05823de4142828b0ace1c0c1f98389062e202c40e43f58216090425a92b11d8a10dc773879101a64ecc445926f1f4e0fd23c8cd671ac64a5221bd2b11d8a06dc21b80d30c2f4ecc44585f19eb254e221bc1eb00ae00fc0ec94ed072a532c42881750f4e352a1facf2724663c8a0cec4cd022f3e2433d410d8ea63ab2085c241007e29ec0858117021a034c171849d276607243a9949d11264adc0f588370b423b7c8cf8436821b29ec086879d096a0fd2086c1d900aa29ec25a810d033a3b7c08990af108e0fd69378fa707e9067601f809502ea07ac0ce81b7108e4adc7ac85a120d24ed21fad4d1051b48cc78741178216090408b80d3051a0fd22d1c6ab2a450fd6120810b022e034c24e82e3007e12d49d981c90ea64adca4e8b831126222c44785a103ce40e43c988370f9a212c33d8437106618541c0913726de0c0c96f4305893a08669d981c92201045e02a803f03b253b43cd93fd109a2144031800900d61f947be87a7209e54842d09265022e4a548e28d98822f54842d081d927fa0154827853305ea0e5469c8ef50be21d2ca7b846b0902125c255811702ea4d24aa6811102d20f1c13880e2822f07649fe85330132086414181e72982038c11292330651042e120810b01a6045c146c79f050f420c9d94117893a0b8c53d803f2562347469093b303921d4c4498895256e20dc3f485a7086e10cc9e9821b08f207bc0bf838b102e4e2c85c8fba821729ec08592b11d750436166800b00c601ac78785752466145478984ef0d563dac18585670c5e2322085c4b502160a34086879d256249bc143410d83ae4ff429b947b0a660b3417a803f2562348c182861523f6043414e82ab2126069c07181a9022e12241e34305899a448c42386ab050f3e9c76c92331da904360eb93fd0a6e51ec17a8057238e51b412f94e9034d042e01f81eb07ea1e7c3d287a321061f5c42488130fca47349da84cb099a06dc2fa8d1d1a42042c08685a70c2e085410b874d0cea19bc44b817f09320a1c3c8830506950fd60f5803f256206dc68e8d21256e169c2d18d4b02fe05e41438097001201a46a793b4850f00fc0db92b70b46169c9588d211a3a07ac1438d4f276a51f400783f5099a213c42687930fca085c19c92b887eb185c1fa4d4f8fb23d6442587e11116133410b85f50c2e12643a68f689a9706dc04a82150012541c3f147dd83d6431a3cdc03f29da44c404b8095050605d4aa6428da08a3aca0ceca7b059a00fc26686170996168c2d390451d7606dc6a78d4b012e0254857828d050e05e408283f5033a1f743c982bf26220c1c19d94d10d661e6c5b7554d83b20e54a60802f26913dbe2b187cc94f700fc402861b05be0a244288a7b0f4e3dbaa90c39503b2015c0a7815302ea00bc04c8283298153b626684cb0c2a1684a904f97a33a3e5c8f24241a9da09049778846848337e412094eda9da159c70754eda46615847054241a9da20140248dd71bde328c65084b504821f346f1888b252a5522120c1b70092375c6f784b516f2034c17a8240a9db20146f784cd099618542d0954d1c1e1aac9588dd72a4253b2aa6c4cd0996168430a88051bde48cc70592b11f4e375c44595212a91552e55f8102aa934ecc069536f812a025c0ba828326dd20e69d981c9107210daaa3c08d2a815516354861b05a6448aaa1c6a92a3d55062ad92ea9f3b228c135817f1f3954fe8ce85a903864cb2a9ec4b524de21caa9dc1b52a730fc4a3e553783ce180aa9ac6af05c64edaa99c4b524dd54c60db9266aa5f0a0c130552d8b424dbaa95c3f1036a) (q (ReplayFast.packedGroup 6 0x563e98d827b078d56361b088d4ab17347482055898376410a690c56d1a41561e2b688ceab0b16849d4c5272751560e0f58e7c99ef33cc67b86f2a32b15a48ca558183d24ed2abfc51909d955f60c5814aaaf70fb43a58466aaf314b433155778c2a4872abad43f00f643faab9c4870d41555603e94fca8d307140695133863644ca3c7c37f28d106760ce82d90f1e185415886c12439552e0ea914caa8f12b43c35517808a552aa4dc37906fa096aa1fc7250ccd44ce18f83c6851b4084998419d85b21e3c30a819d054e23541464f798c2a23562939132833b0a340778ed70666011416c88d50c36201410f87ff033a213c42895171ef21e4c8458269079a0b04061829508ee106c39981b3287e1fda46aced705b20a340228dbf017e1ea43da949b11aa48c42bc8ded2aaa3f8c0319220a93736fc189949a91ab23546f8549b9b7e15ac79d53539af6424a896cf3d0cd1413e18186a09ed316848274ed7851a353e16c8045017e1eb43d0852726a616843c78615209d34e61bc8d4e9a4314442c84c7781060a64323912c91c702fc87a887526d911a606182bf9f4e1ea2146c28d1ed20b64aa3828d1ed20b6415f8def054e011469c88e301a50f6638c80c2857f01148048804851b3da4ab182d9051a0a9c15f8469226e31dc1ec8d7300c601ac7a78f3887b30ccc02280bf057e0a9c234878f0c2a1ebc7be83d9226e3b549ef954898ef0114ab182d9017e0a347b482bf054e11a489b87a9096a19fca4d4469808a02fc3d887930f1e185425a8303064231dc2348ed9057a016c10e835304bd31de18180bf0f620b563c988ef1ae50afe15382bf05aa034c02288e3817e1c663d78f7d27650b5615382ef2ae10afe0f38045017e1eb442587a10f621e4c3c7861511aa0ccc25a830306320c84ab980d32aea0b5415e82bf001608841f7809502f2238c38c8c7721263b5c6b98d20aaeb071405f87a91eb21ec43c9819724de3bdaab9c321060602fc3d887930f524f7c15e800b1ae649bc76c428d9ed20b64ab9804505b202fc46a8f692ac60ccc33f828d07b301141ec557391aa011405f87a9096a49bc78955718d825592ab7c6c10cc134e669c93deaadb0bbcab24ed78722063476b4f69808a0b647b450e78102439aab5c6152ad31454ab3c6c10cd1065e1f882c1001e065aab2c4ad06dd558e05d80faa3ff0b648ff54218c364f0ca108b84a97f1b5c3708723297d558628784eeaabf365427c8ca0a70b0f6c9c2555d87761922922d24522cd2136177836e8f8f21343e38132aab718b4332524f8e26493a997d32f0a61556603e84f0a32b01948ca55578e46150200ec02f003a054a90dc5112435551e7fe8dd6a7bf0bbc9ef54c18e461e129a5c6c10ae618fcaa3934b29823cf2aaacded0a2237baaa9c6a90cf155463548676aa9f0c0c1b7502d85b240b2aa5c56b06263ceaaa3c6c1299154e63c287872a5b1cdc2488766a9ef47cc0d654ed8e961e1aa74c5690f993cee79d80bea05b011425a855f2059412e0e8904aa9c752dc3858668a9a3189c387825ca99318fc33354c1863e1d942a054b78cd2199c306862ca8db157c3e653e38c3619ea970c18d0b7217a28b7c08309d932ee94a81eb19751a2e38e871f0d1544ce35f8668a1b71e1c24b821aa0ff0e54a64460b8446182a827c6bf0c0a413a780d2811e013b5e02284cd1dae1854a96506985124f8c9084469817e05de93787a8811b023416c906922de05dc0468045096a02fc3d4923308d10f662b083d882ef023416c906922de3c8c0bb8f27011a011425a8f6f9ede02fa835c18b223d05de04682d920d245bc6b38d63011a011405f87b10f5a1e4c3d0906b20fe0c0c9e182bd1dfe002c10e90db226637e46b981771d89436ea71911ea0d7023402280bf0f5a1e84834916f017600940318077226637e43c788d520d635cc30a8eff05064b84762507f8aee023405d907f03ce41a48b78d671ac6040c29690db1d8a062ca7e88a9223e0a0c1508eff2126186c77393d38fde003c80050dba0d245bc046852d0aee02ec83f8045017e1eb442587a91eb21ec481c8d671ac613148e68ee721b607ec0fe8eff0c364a3433b85a10d4e5364885852d24ea19a433385e50c76172c36e862c887f120421f88689edf3dbc3d4417780b602ec3c7817720d54e8630a865ea2df02348b780bb020549a602d9268a71715841d453519046203a922c7ad1096457a8b7d2450a2e15d403b84ef0c5e41a40468045246647d43d8916f26a147468499136a2df49142ba851700ee023483493a1031601148fa87b1118e40e417284ef246618bc9c586ab0ace3d9c34691d122dd4e2e02291f50f5e3df49c553a1808a47d43d885170aea01dc27792330c5e447c9a8d4c7296e3c4a9a4c1b327424a52995d4bb0f61491604682e520d201148fa87b10f521ebc81c8f7d26a2530499593d3011a011483482e523ea1ec43d487af1efa4d44a60932b031614b481c8077096a014415692450c2a51b2922c17523ea1eb43e287a9017619949a492451db23dbc76a5245837e49129a4c0b7299619247a482252691532e261822700694cae0c58f590f2601dc7a7830329962ae499554cb80ee02b47a78323064a062c29686b30cce1c9493a837f06f6347ca4c91cd0a8a06b469b54c1811a01dc834911f29820b9402291f50f62) (ReplayFast.packedGroup 6 0x17f25edc61b0f910f6601c81c7017a1ebc7be954882ef03ac0bb8dd71b6e381c25a95ba82ef0b5416c817705ab38bc5648e5e82ef00e405f87b10f261ea40bb82ef054e55c418182bd04af004c9374177854e03ac06981771bae36dc70382ed05aa06720bbc0d3054e048407582571daa398c799817705da0b5692284f5157d095e06982d704ae0f6416a8e2f1cbe3e5c71d43d984ae079406993ad054e2f6c1ec8e2f1cbe38ec8db921323c90f66069803907b12f6e2ba84f522de020c0f380e306a62bcc0488bdb1549095e06982d704ae0b5471790451cbd0b560758ed705a9095e06993ad03ca095aa34c4b52b91095e33f86c10aea13d48b782a701d6095c5798091154a059c2e98191075a12bc8ea425786a6020c2ba84ef0c8645bc8e284bf054e02dc89b81fd06ca53bc12b825523aa41342e983eb21254eb60e281c11c5d4e6e84983c7063a038a3ffc7850ec61bca16ac0d301d6397c768803928d24e6c16a817b1ae61eb43d78303001600243e287e5226e3d7c09581e70812084a234c2a72ad10b569cd8ed70f620b5476841779cc63b5c799412181ce1ffc090817708d2158c9d682d928321ec481c95510c2a54da9d6c0eb2a6e18a46d682d30d5254dc30a93ac88d303ac6db82d901d6071ca9b86291bde010c234542590ea43d416c941882ef1ffc26d80eb284a3e6c16c84b702ee5062a12c7ff284a03ac6db819d1c0d44c602182eb226140ee81d80c08fff039c3ff55d78c5254de02e85b70a42135a3ffd5ef0ffd4bae27d9022a3ff12dc41147ff8ac612dc8ff92eb0242575caf087ff0ac612dc72387cd00ba14842db84d70c3e18548a58533007a0b4c96c889919a2158c26d867f11661fac33d8677170a1d2c3538283095a57ec87f877f1e9202043ad953701c557ee02e85b70a42135c3338615050656aaaf0d5e11cbe546e153862927bd4bae97595fb098a04843ff803f09f212dc15393df0c2a546c26655fbabae4bae27c856325d557e6153949aabef4724a3e55ef8ac613ecaf7857cabeb13dc95855f391be1ca2af7c87525b312dc96c48d980d623647009168abbf168489f55bd8b42148489f412181ce04826bac74b0ef90486aef8d751c5e03ac6db81212532397a090d5ad02415696ad287ac9aeb35d42b184b71e5d35d609095df01d635d4ad68e069aeb048415395df1aea13d4ade8ed10c52559aa77c2a72acd35d609082a72bbe35d4a778ed0a1ef00e404a90f722cd577eaef8563096e578e798930eabbf578c09095df2bdd57c627a9566abdf03acad68db2abbf578c09084fb2b5a577c71555e78a42559aaf1c5630d52577616c9454ab5b0a9ca77c6c1226b18a42908668824303ac09094ef226a3aec6f795dd1c8d44d607584f7051a36b4712806b226953be09084c50ffe048427b9544a26b45a46b4c7a11ad1048609091351c8e3aec15f9040a26b03ac89a8dad1b9a453e02081bf2bca02f289ac4fb00d6578c712817b007644d404a4121ab5a453ca778120ab370a0cab854ef807a0b4ca77513589f6158c89a54ef89f61aa47f490f927e221cc30a828310a6517c31785212b3504868a7803d00d656b4af38e2f05a604842d081c3096e4a9a090c6c10a42158c25b95ef0c2a070c2b184b724de53bc8c7888b024217caaf7cccf19a2134426b86690a66005c14f82af2bda424c6cf8e3aabdb0d5c07155eb91c24c72af3d14f2bc312dca5ac17723d1453ead695e101d6579caf582d30d52158ca5a857b10f614848a754b58d52158c27a94b5229f1aa481c88c72aa655443a58615095a1b048a7877eabd71aa42b18db105d21d4caa99039296957a68318786abcf0bac0e380c12bcb43d443a93bcabc312dc0758dd71b6e0bac0bb9166a923087c9e182c106060fb4a4880e2ab5b56b42b195e100d61ffc27d95e31c5605ec9c855e389f6158c81155e181d636ccade8dd2abbf01ac6ba8e5f0d5245a470093baa29f453c32f55dd89f235d2aedc4b724dd574e1f88ef08fff574c3ff80ef01d637bc27c819d01ce391a3ffc0ef0ffd576608994fa8fff574c07387feabaf034c7b7c4b72ba11ffe2b180eb0ffe012c25b8db705d63dbaae9d5d301de3c2aaeac2bf23d1574e07780e701d6381c01e8e5f05d60afc05f55d183925722916cd9f1dbd1ffe27c8805108e214c1d482d3100a213c81c861b245a1ffaae7c61b1b6e57361759244ab970afc8b355c98ea6570a55fc6c1157d571e1ed8290ab8b1d4c2fc55c3a4de222c2fa55c1905a40523fac7f50ced227e44f91ccab7f12f4029904cab7b12dcaddc1772081509625b86a9284a160a8d2c1b3269202f400891a4913f368c3ef889eab73454444553cba7964102adbc2d305b2390aadac9ad046a2702ad9c04703820e1409555b185da0bac78155af870a08f2ad6ceb91c56011c7214eb98086010475c47c38f865542ad5c2d31709065e16b8196a843012c1699420aa8b012caa24cb7996e32d41e355a980a2526aad3c52d0ccd569642584ceab4711aca2981dc9087074442155a19f6a118a146c28d261d567e0b18202ab3b003c11e559b8d82198aaadc7250dae1b8caad5599846a3f127dcc6e11f71565e2108b1aab2b4ca405f5593a87e43faac8c31921fd35f639287230a8235f2151c45902a10a661518299078d3fb60f48fed2769511e03e8513288d))))) (q (q (q (ReplayFast.packedGroup 6 0xabc0538b450202322c5f38d0f0322070c8c6817b1ab22b54557891700b2031c01a8ac501be0adc5664be783b246ec2db808d1ab12d161bc837f009a2d140ec957c968b0394671855f009a3e8468781c3168a018c04f807d1aba4ce46ac855525112d1668786df0de256fc8268d590b7a16a452540a79f4215e436f837d0de20de41bf80ff197a040c03b95bf1ab20a346ae84bf293200d469f804f014e343c2de85a90f9230ec11a8bc6855f35541da83ab09623e842bc837b06f22f9c61a8c3f144a104c2088b45055e2fe25f3c37d06f60de41bf8be71862283420f841d16762fcc06381e501fe040c027807700692f9e1bc8409081a102c5f38b3313ea0abe06380ff0206079403b804f209908be7a9955080c308bc15786a900c204844a993c510ea420c80d93291cba4ecc72b951b1c8a54dc30a82d32aa14ca63549213aa7a4f128b7c1b729711e9620d82c0845f0abc9de855d10e621ac2ba851522de16fc354887b118e020c117862f0f4947c69d98cc092a74ef443a90f510e647c489342d589fa0672157c121055e398c030921300ba048433f888101d6382c01c82d501a6546c78782eb23d2071c9cf87b10f521ebc3e685a10fe64eb47be80131dea17d408981d50d82054c4a983810cde08f2909ce6301d6382c7998393896a52d2157c06101d60abc6db93290ace541c02e80eb010615d425f80b70a1645bc27785bf0c7a190c9098de302260e4aa83c0eb1c0e53ee25a926f0f524cc2994c0d305ab0bb40e293b311162254937908b000e030a157c06105aa4ca415753fb8fc208529e6c8b3111619dc2f986150b42135a1c9c39300694eb67ac926f0022499a850c2d721414ca602e80830aea12fc05b85b70a12135c8b784ef0ace185430685bf242638ec089803504f218a41c98e470d22034a909c1eb29a6368c008950711313e5e08983fb29f51a469d9875305d24432157c2d5055e0182234c1c92b890abe72f84b5199e020c2ba91c5045e1454321916f0ace16fc2e494d31c764e6c0c682af08d2034c25483f488d3397c25a95d08727546c11542d58072018416a81c7017a1ebc7be85750a1245bc2e2808309de16dc02e84d70c9e183425f80b7209a471432186250c961bcc2ba916f0b8a17248e2867f2766034c1c985d31f16418c3bf876307ea0f1a1c9c57522de17248e285e9031a0f1c251846885ab00e40308393038e02f416a87a8872700e489387a91f2e020c2ba91c5045e1454321916f0b924e6c0c686910b9a1b041c94691810608bc32185750a2a45bc2e4867f0d821a4216acf5905aa49ba7cbd5331b110e4e041857509de190c089916f0b9247149cd8f8b24d20abc1f58393296d2ac616c905c85ab12d400892671de1018609080eb05aa1aa47cb80611baa4f2c6da40619f2e048403082d51b2e38b435493c510ea1f5c8e68e3910fa1fa443b87a1210600ec0bd8ccd0cfe070c2f985f51ec2086c2d0874b03ce125c29086c115621dfc299853f23a6134c00d81aca3f74ca48f451f1800e4d128f2c35d226d3e5e16a80611daf020c2ba86a90aba14248b784ef0b7e18bc9e2887b10e6231c43587a5a15e0c0c3d291369b2f00e43d5c7ab2779219e82087af0fca06fc8f842d580c2048407582d51bae36dc70581bf0a1615d4820916f0f521ebc2df886b1efa159c9d985f501a61d2c2fe875b0d821d76256877e8d27218443342d580c20b5471781211daa020c2ba850b22de16fc01c8d1f1a4619fc2b381c7017a1ea43d7886b1efa17fc2fe93b303ce1d6c06991372bda12b418e875c85ab070c16a817b0d25230e38986f28d2719fc03081211cc615d4041850b22de13bc31785bf199e33442b385ab03ce44dcaf68303063a1a4c1ac875b0ebb1b0404185750a1613bc31e864322de17242e2875d0ba61a42349c56711861a4a2d5c2150bfe21ac3f042d580c20b542d54ab18d822ac22d5c1211b2e13140df90410f5a1f148d087af1efa1ea493785f30bea12ec00684b90b561d346b988d110ba13fa558cab100c60204049828321fd2ac607195ed2b210b562b390410f520b548548d7285ab01840df90410f5a1f148d0803b02f60b523aec3c70cd21dfc1f586290c4a418c1d14691a38a3e2c23442d5898a048427f82d510bd11a68ea8785063a124c89b42d58aea142c04184ef0c5e41043d787e50f5a1f143d888c7211606fc10a81e701c60c0c349871d0eba21c425d8011097204b40958709112d018603086a901d60b542348db32796374a234c0eb096a11a46d4804523f511a635493c510ea420c55c42d580c21aa42ae812105aa11a476793c71cb911a607584fd1dae463471642d58d520b5423493cd1c5511a6354855d229e11a42bf887510ee1e848b4800d104511a6663817b010615d48e2855d09ea45bc27786430c7a17242e293c50d221d6c3608f8b0efe1e1483185d303ca39540e08ab085ab1aa42ae80eb09fa00fc76b95450afe21d442484cd0c2a0b542348e2485ab00fc27e86a90aba15fc43a884910ee1e840bd8099050655ac266417787024fea030c12102ee018476a8e631e662f6c787406181d605dc0308dd71c0e573c6f7406180c20b521ecc2d30ced018625f80b701d605dc0308083209a00e40e380bd0f5221ac1ec86c1095a020c2ba91c5045e145431e916f0b7e17142b3906329be) (q (ReplayFast.packedGroup 6 0x1e3c08491b1276a00348e454b9809a2fca3c7c0f10f1d52d63db855f10451e3e3c7947f19051e3e0f4855f00aa06dc99c87e1111608542f981750b421e3aa3fc55f03d245143db806523620044411544385e2015cafc539390e64ef299cc7b51eb23fb2975c001000646c2947c1f31955480e1da83b906f60dfc8d2c20703493fde0f981c71fed205e01f8cdb1a124db49c9805510ea05d442488170f1d46660f98eeca22b48843da887326d92fa637786df06f208b41c282e90c3618b45f450df895a118a813c37d06f2437a7dec57901f53306168907098771ec43c9920295570a94ad447d18e32325427d8d808e3313f43e840a7812a1c640534aa98ab600e49a481b3002240ac8a4488791ee221c2e140a78ab603ac05b837d06fe029c0738aab155212fc041803500ba30ec65a8c85288634c261dc4bf016e0df41bf8083006a017401b80eb036e07ac61d8cc1198e13f48cc4cc1897e156c81184f5204d30ee8d28c7a9557156c05380e701d6136c25b8aab036e07ac5728c7b051a325441187e310ea085490f81750b6e3ef2572c4b70ab613ec9474aab996a4bac6424aa98ab60de464d8ccb1a6a408c0e3914909fa1ea43d78d811eb21f9402e85b71975029e07580a7190632140f5900301ce31ea053c0e701d60ee41d581910ab60dec1bc81dd15ca1f8c43a8899243e13d427d80a703d632d468481c7187605ec697821b155210245554ae5876e0ed41d583b921ea1f5c88a8cb7239a32c238cc09501d61c6490f887510ee21f487a908301361e843f49339222a52d40738cb1038600ec0bd91691ec251fc2fa821b00d6079c210874b19962b9466054b581d6320c63d92b1038632549d6d5bd0be54ce604a8719243e21d42ad933921ea03ac411800701ce449c63d5339812a1c6490f88750ab6408c8cc80e723fe332a8ccd21f10e602dc1be837f097e020c01a805d00aa331c25a8515279e49bc66a4719816e15e41be837f09ea466499c84fb09fa1c6425f8083006a017402a93cf00c2364238cc37906fe360402e85b721b2054c66581af03aa452438c8d6ea6734664075837906fe4ce464d84f7192a01742db953702a6185431481d5190e1a4464753398ab602dc1be837f097e020c01a805d00aa325463d9289896a3cba8ccc0e709ea03ac2bc919918f613ec66593cf00c233528ccc0eb07720eac0c884f50ab60dec1bf81c7187607940d2947b03ce151481391150f5e3df4a4585a11f79445682091e91905409e05b837d06fe4dec04185bf006a17fc01b9121113130ee0e380eb07720eac0c884f50ab630ec641904126761ea43d785a110d63df42fa874b1f7a4dec9fb8ae49f7b13d437883b9290930ee0e380eb07720eac0c884f50ab61bc48a484fb0f521ebc43587e51efa522c2fa85a10e96029c0f3948515cb0dec1bc913706a60d6423140a78bfe3d842df937b1a3102567d0855b15ca343c04a8c8b014e32f482087a90f5e43d47ac8f7d10ea473490f8d2d09ea30ec03b95bf1572356261dc7b5076a0ee41bd837f19c6081c0f981ad258e14fc6938d5c814f029c7d08095191601345f98d5d15ca343c03b95bf2bea3562053cfa1012a322c0268bf31aba2b9468780a7076a0ee4671820703e601c496387b7210630ec91f8d69824e17ca61dc37b06fe06bc0d881a51a592fce1be837f097e466204acae51a1e3e841be837f02f6025427d84fd1aba356425f8bf300b200d40318083038648fc6714bf381162f9e2bc8102812b4ac46ac80952b1632f204ac4bd02f600ec7d0837d06fe016401a80631ad20252572c55b014e3e8457284bf1712322c5f3904d006e015402d805d197a34fc6ac84fd204e08dc8144be79f422b945c48c8b0ab6018c0418ce324421edc3da90f510e64dc46ac914b23d2155465e4b89897e0df41bf804f23312b966ae8ae509f613dc6458d590b6e30c2572c37906fe2b94645804f243e30c40c588750b42052c5a2d0832a012b962ad80a70af20de490f902315ca21d465e8ce321061f5c5f38d55039217d42f984150b4251f486c8d2c95cb157c1bd90231dda32f40f381e917ee34b2567c0772b7d2b361e580a988123ef445040a7814e15e405481010206322c5a285a10b9a175c566937b1aba13ec2ec837906fe2b3c0bd8d0f00aa4452566c3b507720de46968203159a06dc0f5926509f613f457281091aba35640648e591a1d2d160548c8b0af2040c0538b4509ea177490f887510ee026c3d08b890076070ca3f4b899a1e0154a864b4599160eac1dc8379227e356427e8acd21b2343c0c8817b159d02a67d08579168a02a45f98c3b1ab22e24826804d009e32f461fd2f11a1d2e261da83b906f201dc03e8ce3040e35740f984f7171130eeadf913f00ee03fa618c04f03161e3a5f9c379097e12f44f88d5d09ee3562054cfa106f2027c05780a9097a27cca8685a91ab12d162d0857917e606bc0db8b451a592fce7d083b506fa0ee41bc837f0be622548458bf319c603fc10381f3250a01344b3806300692fce7d080e500ee32f4adf93311ab12d161da83b906f60dfca3d81a50a8a081c0729499197a34fc56ac1c705a24e7a566c3b507720de4696820303d62e2204fc09f01524132562d28519c50abe3818733108220f440d88290712405408e819303b9029e7d0857907560df41dc837b06fe) (ReplayFast.packedGroup 6 0xdc19985790202027c0468c94813f00dc2bc8095013e0ccc08080cd018e0314471828926be0de41bf808d10661abc8dd814b27e2173c6c085db26f5238e199808d1a85033601b83330af20334080483387720eac0c883b706660ad46a18c951a2a0a2454140cd87560edc01b8333013e0ad404a80b50af20df41dc837f011a350c64a86af05be0a2401e898327e23604041803500aa064468a817b1575027e04a80b5006e0ccc2bc837d06f2015c0668833209a040406e88e304c6185404f48e386660ed41d584b106f60dfc063808d034a35b4698849d2a5520ce01b80cd012a15e401388330a8a0ccc1da83ab0962031c080947b011a34c46b681b5093a24ea419c095016a015c1be837f006a12fc3e8803706f2098c12d86590cb61abc52140cd80ae08b404a80b506fa0de41bf840705ea098c12d865b019a00d425f87d113e23f1452240cd80ae0de41be82f504c6185404a809f806e0ccc2bc8101010602344718d80812b0df41bc80591066025417a862904c5025601b8333106601643e583b7076a0ee404f80cd00ee0c9c5be81ff170a02546868ce11a560c240d881e9018e2b8a5c2c37906fe076404e814a812b02540664b7d83ae480a04ac0370f9601dc40b8063012a33cc2af830911d62cd67aa93c2812b00dc2aa809511c715649d740cd90661f2c06688e3006e15e46868c870d5e2b040418d4711b313ec46c4ac186660402471c83311c603360ec80cc91c700dc1d583b706660ad42bc87cb00c60ee41bd837f0322238c080808301ba06945608289007a2a0c68c86af27e12a0e0e18a82958332146418c9b096e156476548e3818e027a3c5c875023f12dc74d409f970a15e401b833310661f2c0319467166a075c0ec809f0202020c06f83b90756064401b811f0f16320c68c8289007a156427d93e10af91e2e023817b190a326c08484b70ab2463a08fc3ab076e0ccc15a8abb120a2b04471833b0ab2528a04fc83328ce07640eb81af006e0ccc3e58063097a02d41db83b50772205c03b809f013a07fc193913f0b42047c6848cd903d20c245be411f843e0de40238b8919b634d418484b711da2b045eb87b7023e1e2a5c4c6ef0dd61b7c37881090be6222c7ac878927ba12dc67b4b85806e0b141638b359066519c0ec81d7035e1f2c6958d0d275a018c445888f1eb21e849ee8ce100ee020c6438d47154713ec8b448338f9600dc41986af1546205c03b87b30f82339a551c833191e00dc16686af0aaa1f2c19985790202020c6b790f909f6185446c8aa31a2120ce5c2803706660ed41d584b100b21f2c2bc8101010620cc1718b3505f200dc17186af06fa0de42c0887b10264edc141911d04c12e1601b8333097a02d41718b8505f2027c83c4b85876a0eac2588b358dd61b7c1bd83790eb24da2471cc9b0512351a066c5b72375029e20a82c0812b185485a4037812a029c01b80cd11c603c465548e3806e1bbc37886df0dd603344718cf70ab212dc81580cd006e4bfc6708aab058a03040d98b8891c7205c655807d05624a0468186a929fa4f2c66c4817816a52e23e5c0b5097a016482640cd806e0334655944319c2320447184f509fa13ec6758cf30aaa44fc72c85a119b2070c3e58037190213ec67980cd195613f467585551cb233640bd84f5038644fc2d0944319c200f4096813302120e1466d881703ae339a471cc81016a0edc1be83b906fe487c43a887710921e844028ceb097a016401a8063011245a42858cd905ab16dc89f40cd8ab6320416a8ceb00720b6405f902309f633cc27a90f510ea1ec43f991fb277a1a9c681863f0cbe199c30a862905062e1467040378abe033401b81b311c64bac05e48e3806e03340d99396806f033401b8071166a34f4697803909f6238a697cd2f190934f659a803700e203342af922317132e2406081af240534be90181af246e030259ac2d9019900de0668037166a32145f4c2d900ca48dc8384b35806e03342af9203166a1ea45c8c7b52152488259ac1af208245240608c8303aa0bb46474037819a2cd43d48b890172480c0d780bd018200dc02182c517e62aac6a34b89a5fe34ac55582ef058a41cc6974b498562559a59ac7b524420034a3640cd971203c4066478f85e22aaa066c78f1712205c69e80b506fa0dfc59a81d303ae48d4031807100ca326c6418c8f097e00d402c8057019a32545f48c86966b1e3c5c48b911a79205e9018c85166a34c48c684fd102d2cd637586df06f60de4a3382f306ca1d64697875303922d0c59a8409169134f65c4878f0abe1f84439888b23e24ce49018c8526da16049de937109ea13ec3538d3d1a6234d431f946706c2199a99cc1af0abe4db427a9339190a4dc4a808d30a6734db427a81af03a6075c99c9501a2aa44fa99cc55f267234549b88c82a6734ce40f98f6119294ce68c685a908d2323a8f8c0f11711472610f8cb5808e56ba5c8c55f0f6a07cc05a92c7228a34d4a5c8c8497131e3c65a928f240606bc05c8b890f6e1ee43da90830fca08548e48c7b02f632c40ea91f09713157c37786df076a1bc41dc92c701aa4514665806318f62e245f995bf1962014466385bd197218b430d85a9040e2e423c7c55f03d21e3c0db947f18f64ce48e4c6f107721f84439888b042a4db49de85f302ea13d466a85a1250252123c7c1e90abe))) (q (ReplayFast.packedGroup 6 0x4d8a5a2c7c3277a0b1443a8b4528cd586e6f980e91d1a019495282d52a0e3afa952c52725493dde28d8f76ab8b13dcae25619ac2a3c5ab0bc571119d48de91b90408e8b14dc3a252a58a2a148478b92a51e295856746850f0ada561c2a885531e2a392c9988a870f51584e28796111d1a3434317856d0ace584c72591e90f621ea4463886b0bfe079c89b83030c0a49bc34684b50d4e3c542a88590ac2758440748e8cac23019452f52098aa6233a8cac1f323293da691b93309aa7011490492209a9f353c78b8f691aa6034a6a7c08b1a9e4a927b4c50f23d2071c3d687a1241618547b48434a54b37cc069855909f24a92867d1e9038e433aa5ac55f03d246c406a80112969583e2a980d3277a21d42ae960d9002208c185960b80264ae2a07c2df281d58260f992c2ac0f092cabe426f84de00d2ad4c60f006926fe09189beab3b186cad452a7896a4a9a098d59d026158169e5854eac07142c68647478e8e15f2117c22f0181580601e8092a1df183c1154ba1a1de2012373c6d90dce18b25c3cb9f170e1a145d05357a6ae1caaaffc22b2236183c32f55fd8e6a1d7a054c3d70dfa02a2afdc6050f0923e6342875f0d62233447c48af8d061ac446588af11c218d4364872a8e8b3e3c1ff81130bda1d12afcc3bb075a0ad28d5c569235557be2af907326d957862df8d278ad2071c69355cf950e1ea48f4537d8366410c3d4937cab9307ac0d98fc326f957160389114ab770c0c85755af9f4e222a8aed15d02591f0e3e193bca72301ac9c8517385a645ca98fc569263d56a61759234ab4b1084a2853cb8a724f2a5fec3251e9d2f962f685eb225510a62cc85970355108e2118be5085e10a461c4be588462ff42168be48847108c213841f17d94d5e9ab86b0ab2308d4a894f9f84d20cd47cf558b8dce1ba42e583c10c9155f61f09440aad70de41f083c6985f10ac20c8c2eaad31bf4102c20525593e961698fa4aa93102c212841d1865551616c82d31c8154f635786a91e3554d68dd8190aa5713d490f5403a80648827b6c03d05123db2873c0530a1a01f405950c583d6431214ec29d21cd486e35a921a8733016c1cc415f83de057a851c03b214550461639410aa2f03a4a0452e582264b92813c05f204d0e2e384838a9d73011475c41a380f2068aa26c3db28994c660b193188e8b02e43a252a180764a82a86c6052009541e0bd91faa41f04240dc920ea5f720341a551858b424612693cd2714be1ea497d55038b424632a80c5551cb153d63b0869aa9070b1ca4154c9838601c494254b98c5240d2a51c06506264d8a894c55f00ca44a49b84b918ad22e42862d1cd036205ec86250af8d5242baa4cc5671ffd4d069cf87b121ea168481c8875268151e6286807d055a18a48329197a60a4f042999196a8db540c68650798a4a41e2839c87520e621ca877d0ef0be95026073808ca7c3148433353dd8a164d2a9e5c66d248d43062af86af218215fa9ddc51526954e462ac84fb27214ede8bc8f66a03b3d9c80e9046a75b34ec19353978d72181469053398c7e4ce48a3535f8ade233a99cc3570ccd46ee02e91baa66701749d353118a224012961c56b25854c062e585e69dc73b8c0fc8e8ea4230f3459851e3a3c6484297cc48f065d4bce23a9300a5d7218c4735235808a5694061522385d60b9477d51c1808a470426751bb8a3646ea8fdc1c3247d47c60fc91b71eae4b1a8ddc5b721f54636a4581c7250a2254000908b224d3e5e2f68f96a29306fc7e19040a27307cc2f9888b112a3df43da87e910f2036410b833d278943e60849264a153185426c508d87da4c42842c2e506123cea83ec08d01f90b0e7aa82c2a0e71f5c3da8feca0471aaca5e46d58b4a1b5274dc6af050f160414388749c6b3d4ca0c4be38d5a15742c04b3783ae4ff221bc2c7086d2cc61c392e905250e2e1e7812707152cbe59782e105ba3c0a597cf1505ce3bea20bcbe3082e2cdc597840b16612cde20e8411166d38a671481b91c6935be16c95169adb0cfc250416b8b3a05ac08d4d4780ae4be269ec2cb283134d601b8d889a634bcca2f4d2f80be0a9c8134d2ba1ea449c68cc00710453436041857509dd34260028f6a99ef157c89c4ce18a2a532266dc87b2775323e1be837900b609825ebc0b706fa0dfc25f9408971303ac0464a83a10a0d2a04ac3b90b9500de01b83330af22a0c046837d06f21abc5eb8b89159e350c02880950f6240e415694f4812b2a0c5c48bd7006e0ccc2bc808d159e350ca4c8545012a0b940609333035e51ec6984bd7806e025490890f510ea186204aca83012a00dc1998579011a331c5c48acf816e2b3a5c4c095006e2e161998be69577237c3954a838af200dc199809501fd0aa618582a891c71d9c3be43f7a0fa3d3a154c3091a05027e4fe84091429025601b8095013e238c0728817009a2aec1fb8b850ab22a0c6b68ceb0d5e0b8c24e830903e60aa25c2ccf30f831abc2af87c095070df41bc85591506339c357947910ea21ec80d8813295e54d430a952e9577350c6a38a8319c10fde026837d06f20bd41fb48e3813e205c04a803711c636042ac8abb01ca33aa55dc2c7043e0c240f9807101b5238e01b83330af202344714a8389ee23b43da8873243d238e35794f9211a13dc1848cf290670c2484640cd80aa07640a5409f812a) (q (ReplayFast.packedGroup 6 0x1b5c7c5827f2add09ee241827b1a71256e1f181371f81090e360824292af10645884927926a09a4494424384864c0c0f185dd0efa0f8c7d586d706f23e2c25386d928ca3cf4ab786410ecd090e11696210c220ccc4a5894104860a9c4ab4243924e256c0b481372c42497405b8b5307c60de41399285048608947c586c12889249e5a9895b03c617542ee8941045a5884308833312960a9c4ab8359124e09cc1128afa96a71844b10816912b6062c0f185d50bba04dc7148b5301ba49725a9c52701f6020457dd62b16ad255e494894312ae1becb14938504d6253a4abc935125258944a149418c2258840f185dd16bd24c65a98afb2c322d52493c94112ae249cb128930ac43266c87fc13d03bd39de1f196209c53351c1b293ef0282033a4cdc0b903c605a41f1837912b604dc09e89f70356121492e85450bda17744cd8f8b1e7a02043a292852add266e36086d70e46266a4adc1e307c62542308c6c10c211b86112825e8c230da4308871312b61b84391892b13371d643be495b87c60da43088713073e04dca32825906ca266c0d781e302d202bc28a895b0776588c06780e70a6a022493c495b83c60da41f1861128ca1c4c1cf80af02d20d6409b81af2c5e19344cd84f51a7258c47cc80e700c646940e480d3222a210e0db8e768c231984a228365133606bc0f1816907c658a405781910a4e14540a08843019e039c29985350a721d14b1580890d4209cc3088648908704dc0d783e306f225dc07d89f70356424c2a287448397072c0e688428397072c71449518a5a0642495c5dd03c743fc4cd836d06b20d941b490ff03c60ccc4a583e31282249c498892b288208b4b12895692572544495867312b558e61349384ac4b09a4b1256358c92199287fc6c121fd2ce65868b3908322d5245dc8bb01a543feb1a87130dae0de433484a71e792d06b1c841916822c7c87f8af6ac732bcc5818b1921ff09a4b0c44e98d423eac1bc86690cce43fc942862109d258b2b1ac3e31f560a9ca1f84a707c60e7c09b90311f5605a41bc8f8b044a58d418c808104e614f42a280e30356080ab1ac3e3073e062c1bc96351f1558de1048fcb2b8d58d681883e3073e3eac33387450a7a14d44678d4701f558ce3a28666ac6303ec4bb8081035615149424cc3a8ce330c4bb562f81ea03bcb1191a512ed497624296269987330c92e81aaac5b167c3a486f2ac571c8c2438d38851f0f6c9c1828eac53120c392827d1a712a4e5498a9524f1589e8d281feac4712144fb8976ac4304f40c85615827a0792a9ec2d71ca9072e0e581cf037a388a0e5c1cb10853f061cf86dd02353ee65b48b3d08322c4a3a2c2790e8905a61f1848102d254f47d54f958bde292a3a2c27f04e505a62408fc107c658543a283ff1f723e540138168ac33571c37b96229f2b58647e083e309020ffc7dc84b12c2a1b641cf82670dc242244348f9504e61b041f184b106f20a64199822d1296588452c89a71536589637d9384ac473f2c3945621ac42587eb0f8958ac431bdc39488dd11ca23cc3fd95c7130e26847c889a8ac3f17bc52a561b8bba19a2b0cc3e309020ffc7dc84b12c2a1d1418c8206ac2b54f481855df8ea63e02661c1c70392330a3a2d5df09021d148a68f8e8e8b14fc2a28744ac2712041ff4b5795d22d5c2fd8b62abbf0f8c240839f2a7b1b641ff536da61a3c843548f1ea61b1abc3558f36a5f3175427785ca82d312047ca820702d212c404080eb006a016c0c84f95844a3e52942d27928c909ce0a0930c84df09cc1374fe384e2038497c4f7787d24e6405693f29e371cd4479830b262d3c5e27a95de9d1b093c17c4e4b83d2410c9fd46978d2e0ca2695cf7705a90a366a7828d1e2e145c1468f1b1e2d0a366a7828d1c9603cc06980e51d1a34acae28f149e37353c1468e4b01ca3a3407980d300fa3f8c78d92851ff707cc2af87b710ea226406c8ffb0b014a166a7828d1c9603cc0698d2b22b63c527b9cab903862254770c7e904290a366a7828d1e2e3b8406980ed2c293da605d80fe9dc334ac7f28f14851b34ac78a8d4f1dc23a34076828d01a53b866958f151d7f01c47b44d2b9a9e34ac06980f31dc134ae6a785231ee621d48418d2b1c96466c16a85a11d7e35560e185f29a573554746855f1ee634ac43a4f739ee63b867708e4a9ee735547468d4f01e61554069855f26da160427a913f0b4254f49408f1700e246f475f8ef983864a12770cd551d1a353c02980bb01fe147c6abd50321f535566a780531aae355407680e500ee034c7258ee11e2e15647b985810afa1a9c27a953d2796234ca6c9459055a3be4a12c2bf25fd3dce6a780e5284a392a770cd4f01da034c2ad850d26f616fc0728e4b038e01dc05b84bd1ee621d443990f5210621ac89390410be6368c0218ebf0b423b8477c9555206a044c1294f739a9e03b40698581250254f26a7cf7302063dcc07c85711a9e3c546f9c551119d353e7b98e4b1be6353c07c84f509f23c5c9bd93cf0b7e584c78d4f739be63dcc78a961b01a603a4b0c80e91d1a019425a85652c3b455c910561b9ee63c542bc92a5811a04027b9cdf32c36034c7b98ae51e2d3dceb0d80d3254a231430a913f0e2216842aa80b51aae35542d7912b168a3c6c2b990a5217e211431f87410d361a9435393cf00c60c0c9e28e8d1ee6) (ReplayFast.packedGroup 6 0x3d4432f4739872a08ac139470581fe0274071411b82d6046c2cc85de8db7070c7154479839a410490b8132848716642de41958a7614d413740cb88f20652051c3e30146032c0f1c3bb096100664a680190069076e49e893f006905a6057858d0205032e05181690ef23f7438786db0196076c39c8243090a078cb158b57031603e489b85cb0dd21d62123c685262d05a636d80cb03b61ce41f18247221e266c5ac894b02d258ac121846d090a1ce436d80cb03b6266c0f18b25169e2d7c59d8b6116c61c1439488dd11e63e449848b5d0d0e2d6c3298ae916be254457e499b848e1b6c06581db0e72090c24281e32c56028c0b4877b13362b8c59685fb0ba62c8a4cdc3e3129611b4887899b13ee2dac5a88b6516ce3e444ad910493ef0f8c236910f13361bfc4fb8b6f167e2bac4a88aff049602b4afc495186e61c6c13483db12a200aa4fbc3e308da443c337899b96862ddc5958b6916e22dd439a8685163e1d7a123c6db0196076c39c81e3014605a44fb8af71336091c3bd8b270cea19bc58b4b2796860adc58d4b1fabd623da57bcb0d163619bc57b4b0d859a0a324fbc6db0196076c39c81e32c56028c0b489f7051a252c1f18b0d167a2c9c15b8b12961b519412882cd16032c6c5868b1d160e2c0c58c8af30e023c6c46e802a93ef1b6c06581db0e7205a47dc83e328ca0944116894b02d21ce436d80cb03b62ce40f1895b133627dc5ba8b010e3a2c6a4fbcb4113ee2bcc19d8af7a10e2c424fbc419066a2bda4cdcb1f16561064581495b8df61c045ba494187b609a4149471d866a58e2274c3db0285032e065870f1a021d6437487770ef2090c7ee8739090a078cb1580a316ae172c0c591370202154c69040cb8196062c065814107c6252c36d824321fe353c39c848503c658ac05184e9056a092c06785330a72154c08091372a2e1c743bd85dd0d424db45a68b710ea6255a38ec77d0cba266a274c243077e032c0a086db21fe256c39c848508da078cb1580a302d213a44a0871c93372d2c4ab875316c1255e0698dfd09f63ca238ed0ff16c61c745af8b3b15d22d645928afd263a0f6c1b9826912a323740f78fba92831decb0d44e987c6252c6a780b50e26443c06785330a6a14dc29c85530202545c4a0877b0bba13a24a0c5390a661a941238bcf0519091e59d895716c1032e36d90ff0e72078c0b493ef12b6091c1f1819101160e7c38986f5045a032a495d3612c69032e065939912562bdc57a82b715e524ae4958b6716ea19d458c492b8e520f6c47287fb052609a45938b2b0cea2c0a123c3e30322022c1cf86f527de015c11680b52732033c123809d128224d44ac892904d21ca41ed95108db7090c24281690db615240d481ad206204f438993ef27323d148e346dbac56028c4a584970db63404818813d1cee1b7438993ef12a21df4b0a93990a5a1a9c02881750bbe03947a280f304be172c7a68219051a034c2ad93c5125621d4b068e9c92a31b6c09e90310e261dec2ee93990cd11b6e36d877b12a20f8c0b48243090a27dc1cf87131296069408c87392c562d5c2e584db273206440458b5f169e2d645a58afd098e0d8c975850292a305a4121848507c627dc4a846db83c605a41218485035214fc0d2802307c627dc1cf87130db63f74b1586a10efa17742e98bc68e73090c24281e32c5605a41f181af0e721dec4cd89f7034a06a41cf85d3004614fc2a486db0e2617743508bc789da192432f499b8146078c39c877b12ee256c121848513360f8c4a581af1a9e02d457d8e2900ae545c06785350aa60404056809d250a14cc5e34e29816a0f8c9f78fab02821b6c067822b0a6a154ca8b8273013a04024cdc0a305f20f8c88787390ef6092cb0d4739835e090c2428169133627dc39c897698cf1aac1858be098af315c2f78c669a9f136488794668e73266c0c58738998702b433247398e7206bc4a58169048612144cd89f70282028c1f18cc30aaa4a9457d4cc3835e033c080910f09b2023457dc1c9036e3baa39cc7392c561afc3be4739835e0f8ca2080a30eee1c3c0b4899b026e05040f1962b12960de43ac873915f602b41258cc3019e14cc2a986a11a9d2beeb1581e3048612144cd8169035e028c3bb83e328821c3c3ac8739215a02d409b814112960de457d8cc3019e14cc29a85530d422f1c93c809d1a9f040404681c91a9e2f3eb078f2c978f19a486a80af16a7038c0804afb81461ddc1f18243221e19a405785270a2a198408088d30c91266e0518243090a078c1f1839f03221c4c36e894b015e4e642ef88db226e266c46a80fe93370f8c0c880f30392034c49581c31cd524ae3e0828c8c23034c0e781bd1d650d6e5e385ef179d090e1f180a30961078e05183e3090612c2051c2431336256c29a853b07c6028c94281e306b64fbc0a0874504de55ba1adc1e30486266c4ad80a30a6a14ec112894083c7078c2ea892b02d258844cd895b06b649743088afa92830f8c139803527de01440c8435b8486266c051853306b624c4071435b848614d429d83e31336256c051928506b60d54b1486609263121410140a383c6175449581692c42266c4ad8e2924ba028c4a583330c220da45a9822d0a2a0224133894116ae1db449886fb270a2bf2714c6112c42078c2ea892b0102037457d4b5386d20f8c1bc94651f56)))) (q (q (ReplayFast.packedGroup 6 0x294389839524f2090c0518395089a113c02680cf0872027405280b50a6a49e429b80af01ca129405085df02d6236e10381a89057011480484ce8e7302ac08c81a90bda50fc389837925ae0cb231cc4c1097a16f22a5c949128e49e2274c25904921c4c1bc92790a9a152c13d4373814a0f8c0c58fb4865b0de469c9125050109ee3a490a683ef183c1394195897a18b209bc95b0dee2d52050c5d90146113421c877303ee0dcc05085ef026e06543928673174e302c6048bf1180a513423d8681287223720cac13703ee02842f783730ee6028c25285d9089a10e469c8267032a022c339827a851f51341ed8fd684f72e9c6058c0917e251341ed873108f6237447288f30ff61d7c3558294832b028c2528d390ef612b409b8fa1014a1c4c1f181910bba0e543729632826f07dc05085ef014612b42ec80a50e2611341f18251285217740a0813704f60ad42e98605032a485437284d304de26dc1968a3484f702940c594288143028c25284ad0bb2029422883e304f6295c52c828f17920944a148141026e09bc69c82b50dc6028439c428f8146101c22885d903ee09ec21c8c470ee6236a13dc3730ee6028c226843908a209ec5fa8c4f18a20a3c31c8bbc851f028c228843904f6286c50c84ad014a0f8c1289429028204dc13788f484f70dcc3b9877b01461294256845107c613a463a86fb04f634e43928c6f051e0e5441588f583160ad2415c5dd287d0a3e051845118ea113460d80a507c63ed4a148191045a2f54045834104d60a3a13dc0a308a231d42268c1b014a0f8c133827b285206445ea808b06823f6213dc3c30146114454f8aa1089a306c1f18141026e09ec4a844e986e607dc3b9877b01461294256840708f61cd449588dd09d21d7c47a882b036e4c2a274c0a308a21a14340899b09d230acb148c6c93370294051845107c6266c6148bd104a209c405682b493370de4b148f51175d24ae41488f312550dce0fb87730ef61764051843908a2101c4cd837311ba20a44798ae30bde31cc4958c4c95c7317c62287352616032c0c989311725266e63885ef18b50dce05185d908a21dec39486fb0dee31720fbc0a3080e113c25684a50ef6114421c844d0ee6266c58c8b6f162e2dcc5b8873303ee237457141f788f61c6c1b9882911e60adc985875f1652064c33f893106522bac133827103ee2bfc1ed8fba9633028c2288439089e11343bd877313362c7c58c8b1b163a1bdc399847b16562374479875f1f221a04581962916292cae3948b18963f028c2288439089e11342ec877b0ee6266c3398b7516aa2ddc4ad90950e6a11ec47982b70ebe2cac340962916d92b8e37b872893372c1c59f8673168518e61a083db09d2237447288ab0ff623344cd8c1f2c52312c13586810c720a5435884fb0bba310a4cdc34104d20b4cae34951856e30b2495c0a308a2101c23d873501964c2c3af819312622e1c5cf96290d022e7246dcc6318c2236c46e820891b71cd441480cb26162e540c989308f8f1bec3944745a8ce18b213dc48304f64c6a372c4bd098618b236dc10113ee03e22a1c04922be16a43e3435b838e1b6a055c1c7164902961ad80a3089a02ac0a2939917360f8c0c880a50dc243542a191c7299602bc2ec85cf089e10e4372925d26f624aa372d62b089e10e40d286e5038e2d5a372d62b089e2c945ab435b81461134055814527322e6c1f18191014a1b8438a844f28ce16f437284a51a7108a60db81c31d5d02ae0518451089e11341f188db028204dc1ca8ae3019e1d1458f899b06f202ac2a9822906b6254426b818b059a0404a8b8efa8e8b028c226844f11b6050457180cf0a6a02d405584d7072a0da4aad8744965b07a45774b1f815a065415a499b8146113c055845107c60de44cd8229894a08a2571c0ab11b605040518395026e113c22883e3163e2b8c59c899a95c70f8c46d81370282028c1ca8b1f0156135c571844d089e11445968e4306b62ce69bb818b0cd20db40814b2d8146236c1ca80ab02820f8c09b8b1f16724ddc5964b39889a113c2288951095a2c8a1adc95104660d6a596d37515ed2c9e0768b888e8b236c05580a309460da41b68d390e8a198a592c1c3036e388a591c2cd1f492c06242820691b70f8c0c8809d014a4e6405580a30cd21dec2ef86650e4a11341bc84a528b21b8432183a10dba236a571c0ab01461134227843908a20f8c16c8ae32732064404586650cd258a43b881c716322c4c5798b0316021be47f04ae38176028c1f18141026e0e545718b1f815a0da480882b5020615c40ca88ce95c7028c16c844d089e10e422881c715c52bde0818b8901fd2b8e0608b1916262c6c583892d15e61ea437c866f07b62c5c395877111ba2c74479847b24de4c2223cc04108f1175627c819c84531dec49e40ab814612b42ee80a3089a113c21c845107c602bc0558191072a0e5c4a8899b04520ad41ad82332c56028c1f180af03220e54226844f08a212943be8d3902d21634a3381012a2e3512114c5dd015e1754114877115c6149c0814ae3826e404c0678535032a1d143304229878604dc80980af06f21df40b4858d019e040429a85370a720204b16822904e502ae1f18141015606424fbc553019d266e62b8b5892a32c4460885ef18050d6e1ad8afc8a9b15349f5454b8a96151401a493d8cd2) (q (ReplayFast.packedGroup 6 0x3dc0778cab18f607fc8dd8cb083ff0194a83408981ce07fc3e583b7077203c404441ff80b22f5c0ff80f50a962df416b80d28a9701645eb8cfb102e32842aa8d370a96396468f454ba2e23c5c80541ff80b22f5c40b86eb0dbe0dec1bc854b28ce03d40ff80d30a9a526c3ac836926d107fe67d8ca1076a0eac1dc81d703b234dc0ff8d1f032207a4446454d9a9a519c06986eb0dbe0dec1bc87530eb22fd45f683f1070a34dc0e98d1e8a9701645eb86eb0dbe0ed41dc82f30eb203d406380d319f6480c0e487531a6e07fc59642a98a960aa464586631a7e01447d08bf31aba19b46ac83b507720dec1bf80f301da32f46718045245e01c46969221234a1edc0d79120855319b46ac86631a7e0aa465e854d00b630fa2a6c5270cda0aa465e8d590a9a357427c806b007e198c69f8379266235cc0e387ad1a1e482c21a87a10c2a16849b7454d855232f42b68bd72b9e338a154c55305524e5c3318d3f0cda022c02b82a91ab20edc1be83b906fe545c044854d0cc634fc3368d591aba13e42b78057007e02941db83b506fa0de467183270aca1a7c31783a910aa216c42487bd099a185436d82628553198c69f8057016a022c3368d59076e0ed41dc88b51aba13e4074832f05520224826852713a922d66b586631a7e015c05a866d1ab212d425f8bd7209a338c15480630ad64562336c6631fb634fa331c66320be19b2331c66301e6152a331c54b045a19b445a935f045a19b445a85270cda08b417d80e9076e0eac15a80a50dde1b7c1dc95870c92022433187cb0c5922d62a982fa8cdb152c11686ef0dbe19b465e88b50c5a03a41698d590c360edc11683ab01e60ad464583b5064e2f7c154921b1aba13e42938bfe916b016428e87cb28ce43ec0748063035e1684562466d8cda22d428e8ce311b6014c6ab48db817603e245ac21f05a608b437786df0c5a356430d87ef05062352336c22d0dde1b7c1db83ab2c2e154431680ed056a2352052c6c1116a029416288db1a7e0b6416b8cbd051a015c33686592935236e16980a4916b0b3405248ad8c96195c68647398e72554a3a2c0e700c11ce681c8cda814b1b0405246e38a1e343236dcce3076a0ee41bd837f018e469489e8d2c85530aa46b5831319c5029635f80a48cdb015c17a9496814b029432986db0cba19b236dc0371ac61acc6d080a505061a9c67d830d0ad64ffc1a5800100ca01c44078ca11b2a43d440b80bf199d19b601b80a51a1a365436d8d1f0cb219b4ae58cce8cdb231433646db806e029432c95370cdb02346c4434980a2543a117c607115a21bc30e40a5806e152c1a486b30d4e36840528ca1051235348138d89011a328467d91750f6e43d480d9071199e53c411740a5814a090c67d40a58d6636842a5866d0d4e0294026805300a2333c6c48bdb1a9902962b5830d01a21b8c6c490271a9a011c36d8d95014a411ca3087b70c2a4a1a371d1810c2a186ca878d4c8db7205c79d8cce8cdb152c1a486b3006e368468f866d19421b8c67d86db1b12409c2928739102e03fa39cccfb061a365405288c50c2a4072371c07729f91b6e68f86e3191e353430d86b30db63682371c6b31b42185436dc56b096a4eda336c2891a9a409c6478d890c2a02347b38cfb11661ed48ba460f91663e0ca0843498692152e01b8d62869300dc1a4449f901e406ca5e44518e962dfa1b9c22d05f10d261b983490d4e127424f8451035e4202228c0d3092e0dec1bc84650eea2ed45e68afd038655a21b9c3490d66125c1bd83790e960dcc0698465035e368424c849f0e9a1d3c2b3854b105a11445d8898b177657dc9378fc52ad234dc3d4804703ae030c667454b8ace0de440d88e10e5a268c5db8437070d11462b383b7076a40540f5830b0652261495a434988a2034c3598da10d4e0dec1bc854b17662ee44c78bc1255a23741a48bc50ede2efa1a4cf1b069249bc406454b86f21dec5da8bcd07a255a40e18afd08a62ea2228c75308a22f0c3ba8bbe88a3101c1da83ab09610dce1bd8379081e10845d8432d9eaa4d8a139c80f04b320048d642499f064f0a121cb89159e3622117c0572a1d05a601e8289047d05062af9084823722d433e40af86122cd447640a59ac6333c6ca8d4d23c633ea051c30919f5028642280170a16469c29c866d09a613542ca912a813b0f8c0518451089e11340528713014202740c88145072a02bc08d81410db602dc25286e51a720204139860f0e8a040c8dd862c82371c9c37187230bbe1d140b4877c815f12b4051409d81420294051844f087212b404e8373015e08bc7d0811a845f0e540188545035602ac2a5411b815e0f8c0518373072a029412c8249013a129425680a1089a113c21c8451023600d20b5c2cd18cd046e12482510e260de431486210a5a08bc0b5877d287e199cb1586410486046c19680ed171207dc9b68b16865b046437985ed11b5090e39c824301da081a121caf706b505ae30a864b0d7e1acc1968af702d508beb1486670d7e2bdc0fb835b162107de16682d91c9905ae6648d171ab636346c982e5037e08ba057c3e301460dcc1ca809d094a0284227843906f2008c03d8077224a58ac92e91a50e4e02ac5ab409d814a1c4c051844d089e0f8c05a804d019e027429a80af1f6a07dc3a240af81461134227804d019e14d404e9467016a) (ReplayFast.packedGroup 6 0x1cf43ac4bcd8386389a14bd383052d050e1ee8fd1028523d616c91b9224d1f3e2c988f50f9e16b25dcc70304620e1c9748bb89633064c80a435586aa2c625e4c34509412f1e8fe8602978b038407f4bc3818e0bea45ac19f091622d25e0c45b2c0d0d7e1f2835f09612ef623884a097770f7c22684b097730cd4a254bb78a46419200ad50b00292ed691c84f29767498407141a38b7a068c88594fc97630f3ca244baf8252049448540af9d423ccc78f80af1e152e9e1448afc966302aca8b82288e0f1c1c11a8b30973f05649df42058dfa048c1024b9d8e4a09f41e34b958d3609f43504b93a66e3fea5c6d41d0c052e1e238826907a64942475c163126100161728309210a001400082bd1eaa23aa586c2d716192e0602990fa96ff1c9c2f3485790ae487a5bec21d2a5d2dde2af959496eb05bc2e54b73a3ea40849a14b718e4e1c942754b6f8c5e2fba5b6c12907112dae0b184931ea12da61f485e685470a8c0a64b6783b24ff25b2c0c702952d8e31390a696c314d429e88ce96b70f44ab44b5993de3f145174b578a8e130c260853d0c4e1934a7a86f296ab1c3c1cf4b518ab213ec2be4b4f83ae0bcca334b4d84d20cecae34b4384da1a1c1264b41827a4fba443c16725f11b2e134833905211b1e36788dd0e561b1c36588870ebd1b3e47988830ebe1b3c2e14b3f8aa2134259ec0f501a6039c0788e831bd2019459c8f031a56541c75b4b3b97224fea59cc06509fa445259ac31305a649ea196c55f05b20c4c79d800500020cb415e4b2d8c060c0c3ad86a0965701f428c80b2963f0b7c1464b1d87a635b2065c73301952c661f2827105692c4e0708fce95c74774a0043fd8c5214841fe4ac7a1ae4d0a562c18b055a5532555d04311152a8629980ce8c8f021c32384ee8af7435c2bd4a9f857e0302541ca832821295e4009410946b401431f8fd494331854968460f8c1e3d9a4dbc55126bd11e60ba847893470b5c865461985ca186443a90f5017e001c99b499b859634248fa498f8ea646fa4c5d4cb0de51c163828102930b1c0c210838692b73ddc1168fc492a311647a24947833e24ae070820082e305c49ad48f582b6060245ac44b21c522362d090a88f9705340a8839503c11bbe3a591be8cc713e41d4437f876e0ed41d583b9036e32da1bec663055203d4331854d055222341be819d18f600fc1bf85110f96133442387b5116a1bbc9bd48b5a4ae32aa3e5c3790c2a186c9c48cb886ff0aa41be819d0a9a31ec446837919960dfc655928f0f96401c428c61527110dfe33180ef05510df6331854d05520df442888b5193603bc02283b507720dec1bf8c81245e01c464291a5035e490a45ac4f901de2fa4679485198f613e4665437d89ea198c25a854d05520df463d86ef26f6469c655928f19aa15ac8d746ef8b7e58440778caa86fb198c446854d06920aa437786df07560df437883b906f222d4428908b11ea18b4153825b00b606442de93a891eb0114446854d05520de49c481c723d2030c1758c86916b198c022888d0a9a0d2415486ef0dbe0eac1be83b906f222d430a862d099e0a9c2d0825b00b606449d448b58cc622342a682a906f24e2445a8c870c360bac3028c0c916b01142b684f5038e573c8df874b0ea622d40778ce6916b0dec1bc90de911b0aa41a486ef0dbe223431682ef0dd61b7c3ac86630552029430283650f0d2236331958d05511f2e63d8cb9199632ac30d928f200d1e3e2b588708cc700dc33182a9199e067427a854d194213e46ca854d055203ec3a293cf1b41198e01b866301a60d2437786df0f1e18b46a6861b0f9634dc16982a905e6153444681d9036e2c4a446cca107560ee468f819102f62b1a3e5d51716f91e3ea2182a88cc7198c01b82a928863534336c61b0d21198e2a68037194200fc1548ccf033a0bb405f84f509f21ea46ca87b50cc636840308be919f5198e9e7925719f515363c786630cda153415480eb0f9600dc6b78cfa8f1f153433f82a906921bbc36f83b70f1e205c3168649014a0ac4abc47cb8cc61b6e01b8cce8cdb0aa407b83491a6915362a680370cc636849408d948cc703dc154454d87720aa407583b5040e00dc1a486ef0dd61b7c1bd83790a9a198c0f9866d01ee333c3c7862d1a9a186c1698b8105e6034c3ac8b8c8cdb0d241548cc701ea34d2331c2a901d633ec07a8caa8a9b0aa407580370a9a03dc67d454d80e248843db90f50a9a540c618454d86924cc48208d1486930aa42a6866d2376022601b80890cc6353455582a506920b14177861501a607443a990548cc7022407580430cc61b6c69b466399f60ed41dc837b06fe46940d786628db719b402986db17e614ec8de46db8112010c0758cfb245e3652336c08901d603dc01b8cfb1a3e071c0208663a24e1ea43da9043244234dc03180b92b7d15362a682a9011203bc28e8663190219b402e8d568cdb022405d83b50772320c0e682070c0a02942a8851d0dd60ed437883b906f60dfc2c890050a7e4e543b381ad03ba2d5a331c54d0cc60eac1dc95348cc70aa4044854d23d21ebc7be958529151536154854d006e34bc6a68089194200e416880bf1a5e353404482d10f621ea43c990990e8a368433680dd108a198a336d1370cc73e9c6ca454d8552022401b8cfb17d232822a5c5d70f0d022601b8089199e))) (q (q (ReplayFast.packedGroup 6 0x4dbe4ac841f13fd4d6e52284c715014ce648884c712314cde1bc870f0de549e639a847b098612fc123875f24f2274a98dc41d135d0e1e1e5840911420e1c1998372943b285450e824713a14bd697a89fca6172a24afe8a10a5f31c3c5978784a5eb280c26184bf048e1d7c4e7867f0d023d244fd483d88122284069883d0d5250ba976c69d14294ba633889f8a5af27fc20e89c8a5ab287420589cca56b11d42378a1c937727344b185fb13754a3e5ba85e2a50f052431c5285951249ee4bc85fb14c149e633f86811e9228aa926c4c30982418c92686f2a4c7007c0188943029a072a930c8e90e59224600f8031112149761e8811d2ad149461d983bf096149362a280310e7a06ac4bb52438e1a18e2920c70d165d343e6878948a45f27fc11a8a809ff748bc7fd8a98a45f1a143438a8a890b12140b19626a43729ac53989f50df242b27e6c3db04d63f3290bc25512c9006600c895ca3fb29ccb1c89dca0274d5c33f9012a3c7023474a51dd84d6571a8e3c6a91ca546e637e90ac9e9b2a5c4fe8421145934e67a689a6989b1dfc69c8c29989a30a28d7ca8513f2108451451a5934e19bc4d05193a32619bc5408fc513f1464e4fe8fc51529462e4d68fc513910066019801f004e00c400c866f12a945e62618c9b04a21c4c0ca48c3898613041bc88c2a2eb42246265171936610844d64c4d9f9e31328acc7230efd44961008172a24302349b650ff84a2259638986e483f33b9c7938e9303f2437c4b250e3897a12fc7528ea109f2186c6e482ad1d11028e0518d58a1bf0c2c1898e92a197093c3164c5f898612fc62f50ad87a24dfa854cc3313592fc62a2803117e206b284ec3dd07aa28ba84cc7030dee27fa84ac687262d40ce1389032a10f2a6c9d88a84a10b0ec49f950818c363c7a82fce8f09ee3a4a5bac4c1097e2dd282ac4bd097e3bfc77e84f71df540be51689e5152a285423883d7081e4b52813c7990941326e64289cb1936271a642cc850ce619c4542502188e20f5cad2501d81163f62809c6e70ecd404626184bd0dea1bfc37b862d1501402e0c881df02c65252804ca45140e27c420a8b5aa00f058c5804ffb8d062a427fac68113c53f8e5318a990bf625f27f0c22d0c593f5e47487991ea93f3e210840f13d93f2e50b8acd13fd3e965ad89fc97930f4c7d288411eaa2f2450b82951f9651327aac3d31ea92f261e983a504d62f242078a129f8328bc5158fb987b651341358fd69f4b23843fc944d052a09ac5464f5588de103c5e44f5188de103c2504f4d931210844c848f988fa23e278bc22d197117c60de85f08d2f124434b427b890e09ea5b5c3e916d52db63848b6c86ff071c1bf46cb87a61b2a589c35d16250f3e1e78ff4985f1094617441b8ada5582065c41b01952b0e02a8ac29e2b0d5c7f1429d86460a725c0c37d1a69147e28f8b808c8f15cc3234d5986fa356265dc1b319752b2e06e8aca9dd71adc99c42af882a0aba714c2d32921388e15692f48fbb00ec84e41b183621f726b9c2df24c535be0d580aa9adb285c4e482b713cd31ce2c58102846f31cc4ce8989046e260a696cd2d14953456134826b13c510be25e84c10292345220cc419125e106c4d74419885e106449c4439887213a213dc5470a8a0efc240827a9ad729642638a849ac7292454484c714b535764e084c71371355e4f084c713ad353e4bc84c712dd34fe5208653132534e622390889a6f124cacf4d2f8bb2084448f4d2d898e29aa695ca7d098e294a68bc4bd0982345638a85bc9a1f27d40948a4a975f2ebc4f981231225342664585bc99e745e48584ce792ce04a44b74ce3867258e266dc4dd151532f616984bd1db60b3477d80f101ea039c6f58f0b190240bc7424cb9898612f4118823314022a14389862c98bb00cc00f870b18b932de153946e9967151c29e8cb1890655ca64dc66f1381323e29a801f06ca033a645c01f0062052c2ec8152990f0b64a9e4c8594fa19d454b4c83897a08a2640c4bd097e3c2478584fb1bd51a5626184bf0d2a3d2263ad5d301a531ceada8231046627e2638cf151bfa0a247814bff97fe0c4c1858e8e965f1c8c39b90a6930b0f2c4c242db965e395472682db1c8531be4d0823513f931b600f80310b720e5c0a84c678aca0012631c2df1381318600f8027248130262a28c08973f2e7c4ba4c5f84ea192262ec70f04c1316e296810298af0fb48c54c5186860cfc521865b1341307e502893b183e104cb0389ee989f508411fc33d047d31364f784151409312e9268a20988f311c205840f1395311e4d984191461311662289b3082227ba622c40b081226b2621c90f0816241a5cfc20f14492d0620c89ab130626b44b18269168227245cf8906987f30cc4d68a01083227b2619cc33135e10ac50d4c33882210544e54b9f8e360f6ca268b9f11d130c6a8e88a2985b41cc2c04c2b868226ca14bc3db052d30a65188a010812286a60fc93b140a106c5184c1b85a64bb2608c15b07ba3f443954c0d80fa55fa584d3bd28b621ca582cb052b2e2c22605c84b10ee4c3a604c031034e111c0d64c058ec21d22601d53f19652ffe79083091d452fd626195a897e715a48c94bf1890a12c25d8c12717612fb67e98bbc97bf120c1ac909e840b0f741024bdb851a1abc17e80e901a52f56213841f18652f4617a9466979f) (ReplayFast.packedGroup 6 0x1d0c0a4835d149629a4212840f135d35761d783e12b252fb64a58abb02922fb48ba8b13049e0d8417c4bed93fa19cc4d64abb92962aec4f7814913fa101c58984c3097a19cc4d6824f06c218b438889f30bde2f0c49b4b1393fe27f426184bf1312199c1a28f4b13f6273a55dc40702920d745258a698e46230c3b084c3097e3d2c62f8a69145a2a544f289a1067227ea534c72311861d8462f84bf09863d2c3a18a6913a6279c4e889871fae5132534c72311861d8462f8a69067a0cec4c84a69897e130c39188c30ec219241338c5f0ec61d0c25e8a69145e264437b83db051e586427e822d202529a64fd8a17056e485c4e449fb8dee0f5c5f6872a9297052439184c3097e2a5c54d8a011186252c518876107ae27ec2038a4b1e96317c4f489a7067a2ef47e9820893f727ec525c71309860654128866693f71c8c461876114621d0c50d8a97098612fc7a5864918be27a41d7833d221e0dbc623828c92971dcc53a4887895a113422790fe82931dc43b7835d272a28944438421081e109c55d84251496101c3b481491f9e26b45348743091a2c4c46e89cf11560ce469c865313f609b44a5824d0cb246ba4a5c67f0ecd052626084bf2132357438a814912963d4284cc723097a230c3a186e704aa26ba6aecd2d06b92aee39184c3098224dc49c87431f62230c38a9016910f4e5451288872132357453983d7129227d47ca8abb103226141c4861b023a29ac9c1c7110c7135765399395110e426451283d70e5635749ca8887014a289439184c3097a130446f881927061c4437986e7045a26144fa538391be28949ca8887103229ac4fa861b13093e269468f89296529a653489fe9abb28949ca8887149635742d48a7316b627d26aed099066629544f983d70e56237c40c89851aba196435f8995067e26e40638af69abb186c527488786ba292c4439383085e0ccc1668d5d08b24e029f5ca09098e28429c1ca25110e4fac1ae93ef202e08349c150179286131c4a64887a72a289439188c30e86221c80b8a72a7df051468b50178dee0f5c3978a0d129211bc39588dd1052405a9f5c91704222522443ca4b06661c4c26184bd003e009c443862d04a21afc05992a4910f192c26080270a7a04f44438d170bbd4e563b48a749ea30e7c1d893009497292c5124b138e864224a1a8b131811292e1ae84c309821da45398a7507ae1bdc9ca86b314d61cac26388e914961e647a88a0d1f621c544fa84212b222ef44cc89dd06d609c4a56539594e61da453a86f707ae029439193950e56292c46f88e910321e647a88a0d0e86123446189f50842512498384a1177a343c48b847313ba25d4070819f28794efe00f80270d821afc32c808d0202081c0b180b2a7074e0c6a753978e162cba9caca7307ae130c26092410e2229d47d886f7141a1cac7e98f5086bb0d7451e538396ea177a9bfc4c1097e4e3299ad2ad11d21e6420488a101a653e47e251098a6a007c22b845521ff033c57b5081898612fc33f86811e9229020f1c3af03c5402613886669f23130425f83b10b95314633989b48e670da405692a486bb0d748408a450e6629240ed83d707ba0f4450f891113e202740b38163147217ec4b641db948a290c5248033003e009c0188c51143e0da43bc83e5148e1bdc398872b11ba20a44798f9113aa120c25884070ce626d45dd843b08a6281c80481db08f606e480a4c51948a290c52484c30982125c3bf872d11ba237c47488ab105223cc40c879918a2101c87f8a0706f61cf488489f10e1e1bcc1df8868a21343fc503873d080e29242a3853d083a26d434e8ab70d42275451f8c5f1686290287fc409081627c45e089b498a311d4250833d068627544da8bc10d3a27c450386fd266a0e2439a90150ebe504488491cc8e674204522876b0ee6291c50f86f707ae1cac47487990e660ccc1b08357136a27542128bbc8e671ccc1ae8a43210229143b58a470ee6287c37b83d70e56237c40c8c510ce626d412792171eee27c408e8421071131469bb8a428e670d7452190810ee61dac523891121fe28dc9bb8a4506ba1dac52386f70ee6287c1eb872b11d21e6446e8829098613043888fb1140e1ccc2078f5108de40541078c51119226d490b9008a1ff244450f8a47148a290c40f88df10324c1c4f890ff26ef19bc51f5081948a0d74334835d1486264c8408a1f0ef21dcc5238a49289a23744798f9113aa1814241835906ba02349bac667064e1904195508193260f6c1ae8a43068a3e7c523876b149211d439688e90f321284203870b210227c490b8bcf136a102c5035081880e1c2c2048bcf140d3e7e24b83db1486130c019801f0982009c018874b289a45643bf88df11d220643cc8f55140e1d0c7d888c30e2227c451b842127aa3f1c5b68473136a076c4b6844708010d762c7937f132629141ed877b0eea1dbc50f8a47149211d437b872b11ba239447488f30ff61e64984835d147e4ddc9ba435d948a264c1ed861506ba19942b386a7097a12cc34a89d50d960ce4a8f908086bb0d741b389d51f3e26d29bfca451a7f0a0c69f877b0eea1dbc50f8a4714920f5c37b873108ea1cac46e88f30ebe425433f89d51e2a25b42fd8a390ba6083c48853778d4e1dd4523877b143e0cfc4da921713e25354a8953758942109421089b5242e27c29add35b14a9)) (q (ReplayFast.packedGroup 6 0x1ca4046810111ba23cc34487358e62194c53c90950656355a344c1230e324d6c1ae8d6b0dee1ca447287fb0116358c3998149098612fc4ce866507b61a543248d5704ce1a244a092dd05291cce38c935b0e66293c37d91050292048c1ae8d631ad61cc4399867f0ebe4c5c23a847f13c228a46a7877b263217a2399c67f0292048c6b1935b06ba131c38c8d6b0e624c7446e88ab11e61d7c98b83a513ae093434a8a508e33052426084bf0eea4e320a4c1231ac64d6c1ae85470a7a34ac0a4871918960f5c23a87030cfe4d343508733098e4ec446e88df11e620643af872f0e6a206c9f589f30d3a3cfc4dc473388ea0f5c52787c711ba23cc3af930b0e5e1a7440d89c113f20d0c20e94508e33052409187790a7a14d42c885470e061a841ac910917be17a2381c66918be197a0a4c65f26b60d746b581231ac634ac3bf866907ca0da462f867f029219bc52741499ad61f1c46e88f3261217bc23f8c9b202e54546a741238e661c0c091935b06ba0524695872309861304013853d097e19a432f8f4b18be19fc38c80e31a9e1dcc3b08c4b07ae355c19e837d0de6083c37a888726ae02b42bc8fcb0201221e99c89128e331ccc3028b750e06052432f866902460d7425f85e5015a2dac38c955e8e67048c0a4892b0a6a14f42c88fe10f0e1ccc2f44123937e1c0c53581230e0605244958c9b0e4626fc44384c309823f8432f8c5f0ec21bcc38a8787090e14f429a85910c3619bc8c989fd080e10b4534895482471c0c0a4892b19361c8c4df8887098613047f0865f18be1d8437987150dea1e1c243853d0a6a16443998a9b150a2484500861b215a3f14091840714d225727f0c703029219a24dfc9bf1f971c0c0a4892b0cd234261b08c9a9577442c33449bf8ee60524381892b1a121c8c261801f0982009c25f8abb0c0a17640468101016625347e5865f05423d2c32487610de61c544df8a2f1a5f34bc4ac49bf8dfe1ca44748799137e24ec4aa8937126a2b4c2108bbc937f1bfc39488df10323f844f7890f07a210b44df4fe1884e08440e18b5b12153f2e518895d042224824a6ca29123208444a64d958ea6464a55dc1490e0624ac3028aba9a130de436f837d066618144ad8abb95ee031c64d495b897a1304684492b8ed61c0c1ae8887248234b2443c53d029214d42c88703098212fc1dc86690b9600dc1ae84bf1b2a13e465080ad0bcd206e26184c1266d1c0e0a48703110e206c3b68a2c90371c0c9cb837b0292221c50a87230e6e230c4fe881b081224aa443c81b0e064e5c1be87230e6e230c38584c3097a221c1a2834312b626b4865898892b724ac2038ab692571c2c26184bd1f95221e44387030ed62892443c76d0e05206e381939706fa052454a870b098612f43b68a2f068a0d0c4d290cb13911c0e0a48545098612f4260888707021c0c3b98abb080e206c4ad8a95145e2a6c52a83cb0e223ec450b846308ca11bc06385d9123e0abc2de820f177a57644bf892b13cd256e0a488870e061dcc55d840710363f841e884c3097a4ab47e288e9045a1e644ad862d177a1c44529495b96b604747e2822d098612f425f862d0e22275c7a5866706ae09c44ad8913041e25bc7f3c0e11fe53f8626184bd14421c447e5cfe11f89206e55d8407110e1c0c3b9881b1fa628ba40dc149110e2aec38484070796206c54a92ad11be20648ba481b910e052438187731576286c2038fe71fa60f2c38484071f96247c84c8841103645d62d48388a1332ef425089e708e64c644bf4fcb87961c241c09307024e20647e5883f0bde083c5de895912fe251c4f34fe7910e2aec199833d068a0d0c7eb89c913ce2694138824f1fce404e05693f89fcf168448f820f12fe2dd42f24fd7880e3f4e2d48b5a9437101c54b8a9b14621f1c5ad88e9023a049c09487991242257450d8333068a256c4d34a1b87a228c4203838128a222842398a1b1302111ca298d36977b0cf45de4abb86ba221c38187730c2a2aec7e98a9b14623f3c204908914353f4e3b983811fa628bc210860516cb12fc1628615097a007c260803101a613dc27e8dff1fae295441585d90e22395c5b285bc9faf007c01884bf0b4216a47f38ec89fa70e0430a91751f9f2d6c5f6c5a922be070c9574abb8292221c381877315763d445f6894b92962a527a8c381085645c25f6c149110e1c0c3b98abb098612fc5f686671e96343e1b7828d188f0b348744bed89863f145ad822d032a1c445f6867305be28b44fd828d06ae27925f6c5a913712aee54b8a9b1462272c1eb8343083a3f1ca28828d134e11c41ab89e88e071c0c53a4a6986ca427c00f802714d11c0e0a48787090e14f429a8591110e0d7400f802714e629c41e892ad11be20646238bed06ca427c48b8703085a29a44a44703858a1c0c1c08615097e034c1c48bb109ee2aec41580c71cad2fb65f68a70988f4ab446f881907a21c0c1c0840707122aec2298bed8ce626f255dc11d2706343a4a5c6731391221e4a58773110e27d2534c0c706be02cc08148878a7a052429a894b0ee61644391801f11861d8444383df0e2612fc7d582511496564cac583c1013a179a4a5c94b02921c8c1ae8abb17da27bc46187430ec228147a88a4b188e29a27a8c4bf1f9d2fb64a58abb17da052439184bf11861d847a88fcf9aba443a7a8c7231186) (ReplayFast.packedGroup 6 0x78c92881490a8e007c29e8031097e199c21c95930d4232cc2588bbb07561b1c0a88f451406293a4c0c96f124a17bc4c04a4f8a8e151426184c11f1e1d24379862705f1280e2a280311fce069a363c36509620eac0f192510a8e151429a84c3098214f401887110de61d247c7832701c2069c4678a688873151c261853d097e2f7c84f86a12ab9032e0a4812306ba1b1c3bf80cb0872093c25684a51776132622984c3097a280c31644398506101c30a84390e261c444a584c914a63f4c4fe44c9880e293c52c8a010992306c7e24a4f8ce626e47eb89ac8873130c0ca822d04a2462c21c8fc51297252c54d4439940219cc4fe40cb82461b1c3be877f0292130c00f943f08721b7c065949b0329032e1bc845301961b7c1bc895a8873048c363877f095a12940a485470a8a130c260843908a62eec21d87490de6280e38880cb819626feb0f8a9a8197114c065848593e628042f789368197114c00f803102a6151421d81ab080e12f45ad92ad07a2237446f8829103226fc5b68baf1662282452c84850196339a4dfc5a9128510e609186c70efe12b425584a5080e05241ae85350986007c333843912ca065437a8711137e10f40678b2313f326e44e489ad125e04a45ad49bf8a6a151c261853d097e26fc1e086490d420c9c467808c937f1df425f83c7173a099c6b6890907b600ac47287fb125626fc14982c7138e0cec4d549bf89fa13e414486051e1d24ae80e88869213269c4c186731341221e30292a4887300b40138031087251ba363c149098612f4019801f097e1c2c31686650d8e0ccc15382ef2ae20df4333943f280e44cc7a446c782921c2c26184bd0c5a14d429e88cf0409199626184c107720f14831436b859a389a102c08d0a6a2bdc08093fd05ea0ab422e946e8293052435f853d029214d4a3a4149824605241b588870292081409185470a7a1dd433487030d420d5c952436b86d608120a4c20502921c9432f87750e650526495808b0d8e0524102870d0246130c25e801f0982009c01886f30e5e1cf44df86650f0a418c35986c1164e16f408e88a91f52062c83592070ca6179c7d58f43065627d495a8ad31ada130425f890902ae172a484d31d11ba239c479879714ee06043af89090d0e246a4faca2f140a27bc6228b5a8ccb0524102870d098212f433285bc937f08143ba8027040a052425e870d098216f47d482b1054241ac454811d0bb21734261892b0de61cf4397808b0d8e048c2a3801f0a7a00c4381867f0d421de48318b2715ee481c7a18fab03a60804193846d128325044a6ca2f1446243c37c8c1092832b4c4a0891f041e25fa4a0c6f9263a237446f88f310321d7c97a92d5071124ae36383b9076a029433480370c36388a363c149040a1c3425e84c10d8e16f2399c72519862dfa363c2050d8e0dae3bb86690e060da41f2836a8d8f0d74399811d024605241028a81151228a423a83d70e5a239c3cb892b123229ac3ba85cd0e06298433f815b0d8e13e40c0492b8bb2221e3c287358d824a92399c11d0246052410286650e0e1dd45354707950228a41eb808b0cd21e1405689190b9a1cb4530868991ce056c3cb81808ccb009c45482050eee19a4381836906d732cc88484b0840b0dac0918149098612fc344877d0f020db4359808d254a022c10285cf015a199480386490782099c04e871913ea49ec4cc83cd0e0d1c6654e8a89140656644d4463994ee25d42fd8a5c840b1ccc09186890f021df41b6836b254a081415684a5051a0b3417c89bc840b048c34487810efa0db4359808d20660f94329836b029214d400f803115ee12c439a80cf1776052c31c86f514d60814539872911ba22ac38c8a76840b279c48489cf040a24d239ac77d0ca61e0425e84c1018e076421e85bd0dea29ac6b6872911ba22ac53b89dd0e332d0c53646898246151c29e86890ef61c643348703011a3ebc3504695887a033a344c1490bb20d74091814906d61ccc3bf86c1254a0ab41598af7014a151c2a285350986007c26084bf0d12033c4a6861b0d2a1c5490284410e921bcc6a884f71a911a565ac8d2f1f8a242c10889368d131dfc35386b30d824a941568af7011a10bc34490550c362a245408a2913f230dc23a94508d13031c0d784bf11020ab42d08689158e438c6318e888d13031c34484f701a6315c2314689818e06bc25f8881055a1684259868903ae118c1f68f892bee3b72344d13901a50dae091814906ba1a543bf86890e660dac95282ad0d4e1cd430d94eb20a91cd68d7842f12991cce00f80270166559c95246898d1217640a446958d12101c0a4877b0e32176434a47198ef64de234ac01f004e023408080b307ca12c465987028d13101c0918149003e130401384bf0efa1e041b692a50d2a1a241f3909f027e12045f881de8d2b048c3be878106da4a9420381490066007c53a869527de02b484f826109020be420c46958efa1e041b6801f0982009c25f868981660f9425883bd260105261ae81490e321b046b586890d7e023457b869518961dec696469586ba131c2a280310cea26e40639017041a353c1088201110e48640d546898292130425f86890b1e4e32344d35b06ba048c6b181490e661c643608d6b0dee1cc4046872911ba23cc39a86650d2a355c98b81230e324d6c1ae8d6b0dee05246b187330d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc4aa402d8a6a007c013814901521b0401686590d7e032c90b81230166340487f4123829202a4360802d0196485c38586bf0eea14d400f907d019e340494385e8819702a40a486c1005a1c2c32c86e50066007c12d86bf011a1acc325877702461514013803115ee0814063922706563e4c7cc81370196125209bc0a902921b040168659003e009c35f92a5016602343ba80a5024600c493a81870e4e589c31c402d8a6a14f4467802d03c614d400f8027011a2bdc95280b3026e077c240909f04f710ec34a41df83c6007c01380b302461e042ec81df018e09ec5188a210bde24ea13dc9bf03c608c424283d30e5a237c40c81230f02078c13d8a5912ba107c5b6427b8dfa0f4c39688df103202a40a48545097a00c44c28421045a0e24373864b0196069ca1a8d151256275c19c8129126908c64d389950bde24a20efc1e3003e009c05981230f02174c0a480a9014a14d426184bd0066096c067862d2ab6192c37a81df0462297424593be8463022c13d8a8d139227fc96b826b0462484213dc01f004e0d74244894728b226ec133833f1255077e5188a2f132227bc4d982311ea23f1209bc123029200b495281e3003e009c059818f1f522bdc04680a90a6a130c25e803304f604dc067825b0c5a192c35986f5065635b40ef8bf10f023d8c1c38a31132227bc4d989d3185e2ee21c3c35d1306263415b898686bb3454495833f21d104de0918149015218541ae85450062031c0d584430f0217642e9820114ba280c53083d30e5a237c47488190f32132449b8939026e0e1a264c4c9081a2f52264cfcf041a259a221c4c1097e1dec9c1938c84f700b40a4827b15ee031c17a84c908c909ee046802d03c602a40528149098612f4019801f004e096c231864b0d6618b4aad832b0ef61294388828129ae4a92016c1e302921854091835d0a6a007c0168027006212fc1c0921712ca09ec2748c9f01663ea40ba8af7019e06bc2a18d2309ee346a13dc149242e1c4c0f18535003e009c57b92a5019e02cc221903083c702a432c8148819702a40a4854500624efc94882008153048c00f80270196078c13d866701521dfc3be84390166221a41ec34518550a46494893b068a2552054c0a90a8e09ec0a4870b052251bc33381e30196048c29a80270a7a12fc46789090d42357441e49098a6a14f4467808d004e09f419383ad107b0e7ca7e92a4852309ec25e94e284f720f415980ad03c6032c0a48123098212fc148827b05561c441de948485230a440a488f9898612f4891483d852205240f180cb0246130c25e95f922460aae883877e8523078c06581490246189c15682ab04f60a4444387848ff328842d489f4852314d429e87790b224a9213dc77f096207e61da827a83c70ccc1be80a90292048c26184c1097e0a440fc81e30e262594a1f8667045a1bcc39787f90efe0dbc39e8f490cfe20f41ed92610f321ff4ae388f9074a28cc4e692d5163923e61ed95c7074a440241eca9d145e272450b92b508161d7c8078b1c8ff305240fc81e30e260ccc1be84c30982048c148943f0de61cbc4b2822d0cce0d742a3801f004e14f401884bf06b21a8432483c104ce0274059963715262a744f3891f0d0a23e404884f71c1911f6a8495c683f3048c0a4829106660df405484c3098207e44c189a513522684389943f0cce1bcc23e86c78ce6269a23ec72f0e7a263423e8779133111f623d89830666130c25f836f13223d241eb840b0cfe50c42504291898612f41b4877f0e160a9c31641f9897a00cc00f825b29c624220f1c4bf09860a0c0a484bd015200cc00f825b0cce048c29e854729c61dfc1ac86a10c92099c25380cb0dce0ffc3be862d0dea0ccc1ae81e30c0a252c7ec84fd01a60b3c85441e3866602a49c2894a8153052430a812306ba151c26184bd0982009c29e84bf058a1b1c3a5870b242e18b4116824f287e199c0f1878503f20ccc1a982f106fa1a8437986490e5e1cf4133847d0b4216f44ad882b0c0a04747d481af1f3602a404882911d5911f60a486c70e16130c25e812303c607e425f862d049e199c29e854706a61a843248267287e1304199837d0de61cf4397822d242e032c14b40a9934a26344c880a913110a5e3c28605052e26a44c3898d132226244d0847d10790a5e1488a2f144258944e94291a56a0f4c14887f70ff223cc4208a1d11424bd20fcc12303c61e140a486c70e16485c06582fd018e256c0a486c7019607e4091853d0a8e1c2c26184bd0c5a093c25f83bb2b261a8417e80c7091e0c9433f943f09820ed4379872f08da0ef40f18785045a485c1ae85cb14062d84080808b14ba0f4c530872d052e2374a178a5a94c34dbc5b242978f8e1bec46e829711e60d143af8a989407288c51985fb12d507e609181e302921b1c38584c3097a18b41278667287e032c30a835d0a8e14f45018b2703f24dd435041f9964e0b142a284c3098200c425f8f490c920f041db86f30e7a0bf406380f30356589c2e58a6103f213dc3e18f2494c329745278fe294bb265c4d485fb12c1293e19d834513a5275e4ca8a210672275a501c0cb05fa545c5b0810083c7052426186c70e1612f4316824f0196048c2a385350a7a12fc3bc83650b2202340f195930d4232cc9ba41e386ca078a363c0cb0292048c3bf83651d1a032c091877f06ca) (q (ReplayFast.packedGroup 6 0x28c350812308ae06bc055802d09ea1d2c26184bd097e108407e951701e23d1c44084350e1618b4a378d011fba3f240e985e30b7e110c50683f11cfa58446f144438e8e29cc4cc962513b910d62a3853d06b21a8426184c1097e55bc32483c10b962c0431c442593fa4ba44d64421845a23e4981823681fb151c29e80a306b21a8425f8881095e0d9409180ab004e03f407580e316ea10842f181631a02064465b811d11f208dc90d4421897e00b409181af09ea1d2c2d084350e8e072a07ec0fd0059048e05580a30a8a00c41028785081a323c1ac8365095a489c21f8977024510361cf802c87472554494833b12690e7e29692a4840b081439a43919292245c1088a2483bf2f3c1c38a02826f01c45f940ab8062077c09b802d0156116c38785d70bba007c0a683a30a6a009c1c895171a8e447c08043918a8a00c40ef8137005a02ac22d870f0bae177400f814d073e0ecc40d873d03562f043ba83a306f208b43bc924d15ee498c4ac892905220d4c37d89272709077e09b80ab06f22544063840d07660e440ef440d805a04dc05580c708b606bc3ba8bc10e1e028c27a874b0a8e1514261853d097e443c5e78af728d60d4c35086610c920f041dd8881040e103420ed0750af9103657b84bf039601148df41cb9cce048473140ab805a028c09b840d083a1dd401885dd003e175c0a68fdd0a6a033c387854501560e7c1d983e110361cf40d592630396257c497829112b224e420592f2815704dc018840d005a177400f85d7029a108429a80cf06f213d43a585450986130422290630356109430a80ab2416300a212c033003e097c1538af688431c3c1bc84c309820e8c1d083b320c5107609b840d005a007c29a80cf0062177400f85d7029a3f7438783790eea28bc20e85d114451076487815b1276151c00f853d0062053451086fb024a207c2c98c1111ba022c441924d020603ec2e1934d024234a2206c1370e1e00b42ee80a3250e1dd43bc840d14662884517890f145a207c46e88f324f2281445a873d12d6206c2fd87271445103609b845d0e1e1dd43ac872f179e1de4a5f928706f200b42ee80a3097e174410292a51e8e10741b7840d12ca2d5c210848f01c24b041984421a5aa26ec20589690bf6282a20ec2a72af9103696a92b5098600cc00f84bf2ade0dbc12f8f490642510433f8f2b0ebe26ec47b840b11c2285c504881f1219100e19f833513a506d6517833f134904de01685dd003e00c409b85d702a206d41dfc45f1e8906d601684bf040a1de43ba80310bba007c2eb81510ba204dc0d780a309ea1d2c2a384c30066130429e81b50caa196c34d826311024a94199835706fa0efc83181e51e8e545c20988b5250a186c83b88750afa37bc75d929b1d110efe9528333014652fc203844b1ada1fe456992b525961cb20dac4bd098606d4a3781e5224651bc11b92a5167a0d761b791ed082506d626184c108be51bc47c9445046e418c01b8d4c826f00b42ee8779026e06d439e85d7128624dc49d88ff0e120d741e7881911be4ab44ac41b5826e10343bc80a3005a151c29a801f0a7a00c425f814b0bae2ebc20187750eaa10741df81cb019e10841a98f470d421aa40da8eb488433aac0de828c880700c400f814b026e1034201841d8eaa1842201c7790eea1abc1dfca2d0422247209bc02d003e00c409b837d0bba052c2eb83bf175e00dc68f43bf8062007c0a580a5128624dc4aa88ff0d5e049c68f4137881a1de4051802d0a8e14f43ba8137269a1a8434d86550a5a009c01885dd0ba24a941f591330642449209bc3bf081a1de4051802d0986130425f813707820f0c1dd90630ba2080c50183871e8d04de26184bf0c921dd41df8779005a14d4019801f026e175c201865b083a033c209826313f21184aa2441d86c24a92201c661156e1c2c26184bd08c24a943168353109904de26184bf0c920efc3bc802d097a02c4201870b156e118409b862c88071dd433043bf881a0dec26184c1080a100c1df9062881b151401881ab081a1124913440d8a8a51ec01884c3098210348319226881b103429a801f019e00b427a874b19160674601440d8a6a007c87f40fd8a5a03ea051c40d01461c8c39b881b005a03f405892a5097e0da48448f4708273114502931b13d9103601680fd01621c8c26184c1254a0ccc1be906281fb03f420380a30e461cdc40d946f11f208dc26184c120c6462c166837c81fb103438686f5014612fc26187690e461cdc40d946f11f219847a59089046e00b427a876d06de03f46238d6d051a16a416b90ad1359103605184bf09861da43918737103651bc47c86611e962cbc1be876d188d028e3b487230e6e028c20680c7040a41f4199836106fa429c62e82fe881b028c3b687230e6e206c0168389897e42247a3838713de2814209893a870f0d7449b840d13d90d7620f8409127103f64f98a5514124cd451040a38eda1c8c39b881b005a130c26090630eae117c1be8333011a0ccc1db83b50756101c29a84c3097a14b407e93fd0c5a0ad4193835d0d5e293c051898686bb2a544fe8fc5056f31bc53e42058a5a00b20f1ca9714620d144d341df8986130483182fe829305245188f5113dd05260a48a01083a272a0a4c42522e104de1778204824724bc49a82b71271032e51889ef085a24ea054c95d125e) (ReplayFast.packedGroup 6 0x14f42dc90a704ea1584244867f0ec21a840ad815d04ca247c48e8903122a248c1ed872d0bf623940d1890084cb00b425e8e07012205fc4d089a5132e26a439685fb11ca25840d1c8cd01c22b04358415d8a8e14f401687610d420c0c25e8d350966009c018835702023c7c19280e102e60b348bd8265043e32020adc02d097a181469a84270b72429c3b085470a7a1a6c5ca86a10cfe1cbc08e85cd004e022c7d488a90a0a0e9c1ab864f02b621940d1815d0fa62aec659839e891300b413a811d0b9a009c244808b1f52317c24a8a65122a0f7439692eb0a0912260168605097a09d479b85610b9a12cc703806b0912170c090961d1d41170e01684bd0c0a4db2244c91d0902024462f89a084eb00b425e86051a6a109c2dc90a7023a173427d8275091238242748dc5024237d43568a63152a24742e083dd1fa21cb2274c4b31725122625e802d0ab204742a384b30a7a1d8435084890cd2185427483211b8a150e8ab923089d300b425e93af1be912262a3853d005a1d845ca86a1097a009c01883571bea040419280e102e61abc74d956b064f3e9454a427589f600b425e86051a6a109c2dc90a70e5e04742e684c30982009c29e8fa909d209d462f906b1152193c15888bf0cfe1d840d1893d1eea11b465984890efe418c383944105f225020d1c02700620ef40b980e1064d05760138fa9056200b425e86051a6a109c2dc90a70e5e04742e684c1123e2464491931d11ba23cc3af846d08ea11ec88581a3129a2434070840307f608020adc15702b605747ba8900874f299448a8a6707ba1cb446e88e711e61e5c1d3875e89d313ec2a3853d090213a4532891507ba1cb446e88e711e61e5c0c0815702b225c4a7a872f1e2a27641238a670ec6442a274c4fb092b1374546891b07ba1a243964427805a151c25e84c1004e14f425f87270e4a1b5c6c2934d032a364c2de842716fe18146c684fb192e3ea41588d5b0d5a120666d8a62884f12f426086d70b7a065425f802d1b0a14d429e85d903161644200cc9709f636321cfd09d03010e6e13082b71e1108161cf8920832b290c0168547097a14f43928723269a290452486811b25028e01684bd1a6900b60168205032a028c2408d090735081624081950146081426184bf005a1e1c3bf86610bba3d2c2748a29150a2a0448c899d13c20ce44fd8407084e103c1078495142210044bc44e9897e130c24080a3040a1dfc0ca86611e9613a437f91a50c3619bc51689e519c62a52274c4bf0986120405182050efe06543308f4b134e2a6c0f189e90df209a430d938489930ce44f2449589020654051801888031d0c20044859466257c1088922890300b4360839a832b065432b802c832b065405182050a9600b20e5c3451791065629a853d119e072c90b80a3040a00b43bf81cb098613043898fb10c9a196c0ca822d07360ccc4a5837b0f8e239447487fb0f32112c24089a723ba2a3a240c673136626bc7aa8982889726848ee8a8a86f7296452986731371072e051802d040a1e1c3bf85dd0c9a196c1f581cb06f64222202c5470a7a1a7c8e9437b891a1d0c051802d0ba208148ac85470a7a1d9c34f837b128e0384103846b07820d4c193437b86f6028c01685dd040a009c0188173089644cc235840503ae2bda225cc092869072e01880a3005a08143c385dd003e054432684f50c2a151c29e84bf08961204069846308ca06bc063920b15ee398c17783531c8e1a7c73381cb166a387a240c44b01460814016864d09ea18542a3853d0902118c23282c5035e031c9058af705de0d4c34f84bf0f8639247328c0b1009120605182050cb613d48ac8615243e21d442484cd09020124a378d11058a2d5c3e18ecc8903133440280491d6d112e10280a31851110e2ae855f1d3910660388a5e840b0814016836d073508160518419040a115c64d4205840a00b420c8fc908860d9406384458a6a14f44678c5a88871c442618033003e065432d825a88330814222802d0bb6028c225877d0a6a130c00f84c10a7a00c425f84430e224e0c7d8814b112212048878419119e3d1a240c4c3072a0652221c0a319360d94221445786ca114c9c0444b814629d4222c2050bae00b21d3c3a7030108d611a91b8840b0814221c39b005910fe4e58cb9134d10362298f44873f24743378918873714d429e88cf073d081610285350a7a0da41ac836507361dcc25688cf005a12fc7a39089014610341998c3f087e2594116875123fa266221fc0a3081a422420c928f087d10362068a9a887f007c019825f18662d04506439b86ca00cc1b4802d040a028c00f84bf07ce12b48448b611e8e30fc04e81850736493c12f443594ea3e544a44205840a00b42c58435073d048e00f803102a2048c85b4435840a028c01685dd0ef60da41ac83650843326c4a5864d081a10844f286731355108621a8673139a26e448387310842091a21aca9914a624745458731212a1086478881e881b269c52c89e913963c5c37d871c840b00b405182050efa0db41cf44038762434a13dc535003e09ea102c0a30b1a1df2091c01f0062419a07ec959127624dc1c38fc48147028c293802c815743a420189a106862642051c0ab014603f4102878481fb048c3bb80fc824700b40588369254903f607e8333081903f6016839f0a8e0d941ac843f0a7a))) (q (ReplayFast.packedGroup 6 0x2b4016877f092e05d426184bd097e3d240548439037a3b4c79081b103863bcc1d1821b03ae1f8c9388e60815300b43bf84bd01e20d9425681e506b602a20dec02d0efe061c04e818b015a125c0ba8095097a10e420381a3037a3b440d881c31de20e8c10d81d70fc649c472f41bd8d5a2a544d089fd1f8e1f0a0d1c095005a046c25e80270a7a12fc78f8ec11e3a13a482f80e501c6219c7264195838e48920aec4c3097e3d2c804415b9ff627947fd8ff513d504a600c937e8237006451b8a450df6290c08d8195012a1ca405188dd214e23cc3978129165e1cf45248a07048e11ec4ea90810ebd04a65218a4726ee291c08d8a43098612f43168c51045a006451b8a450df6093c12a899313e23e7c2f790ad143e24fc08e840c8237291437a872911be3f7c472889d14861bd40ca8019146e00b400f8031023604742d686d30b2628e40948a47147a174c0ad81508253047452286d90dea1b7c01684c3003e1304018870b20c6206c51f815313e2187411a8671045a264c7a189b4823702545218195003228dc01684bd02361c2c0948a3f1da219c43578669136a0d84760411b812a237c7ef8a450dea006451b802d097a130425f811b1d9e3b442d685590b2628f42be8a3910e6174c2e588531222055c991814282531b6436f84c309821c2c831881b147e27c4094893f1e8a19c44da411b803228dc523811b080e05744f88129085624fc7a289b482bb291c521815b8e264dda08dca47003228dc2f7893f11ba20a4521874d0ce626d47a2840d018e111c50f81dd140e11bc58c40198032290c08d870d0e224ddc523411b803202540518427097a130485385bd023a046c2ec8a451222056c1ee84c309821cdc3b98fb1148e287c50386f7081e1cac10888df127e2064217944913e1056e00c811b0bb2244452283dd0b9a28e42138a43012a028c853872f003e009c52481db0bf602cc4c9896d04122374479824713aa4204070875f020211d41ac8a1e8237006451e40958a6a14f4a3a4019884e168401685470a6a12f4260853d097e00646c088cf1e6602542ad811b214e16f40ad85f311163df43da887902ba068c9de8f1d0ed63cd4350832106063a7c0f98b8e834700b425e853d097e057478e93bd1e6a1d8445f83590efd056e01684bd097e07240ad415d805a12f425f8e9b158e056e79481b71f2e3bba08dc019097e12f401685350a7a233c799855b0b421c3438885b90cd23b3c0e18c9b158e0d8478e4095897e00b425e80190a6a14f44678f33012a1c3438887870cd20da478e86af14e1025625f802d097a00646c08427214e02542f384bd005a12fc2a284c1004e14f40188b750b960ec41de891712ea2e7c0f981eb1d3e3bbc07181ad07f60d642584095897a006401684bf1b02109c85385350a7a233c799811b02b6317c79a8a7114da1ab43418f1d06ae277200cc5350a7a02542ec8591005a12f400c8d35023719a438886670a6a14f42ec8591097e109c26184bd0982429c0ad95931e920f041d783bb23aa046c0c585bc8237429c2a284c30982009c29e8031032204fc08d80e311d63e5c0d5925b1f621df208dc101191e03ea00cc5350a7a02542ec8591015a0e9c2e78427005a12f408d84fb02ba1c0c0ad90a70e1a16e400c8dd282b7130c260853d0ec2056c0d1415d805a130c25e87110c5a193c85382a7090209d49b6411b8a6a14f404a85d90b2202b41d385cf084e00b426184bd0236429c0ae82750c5a193c153936d0901057629a853d012a17642c880ad074e109c08d90a70986130438182650ec2056e45f906317be1e1208dc5d90e2216e40ae409582b60c942f380950e1a1c4438a87870e06197c33486411f220da415a822d1b2a29d204ac5350a7a056c2c88325074e00b425f84bd0bce109c2d084c30982429c04a874b20c64904921873d12ae1e1408e811b1c0e06f433494b705ae08b40fc8091134a260c8dc8255131107e6116891f120e46e412a890a837b00b425e83e506d22fc477881bd2b5e17da08dc5350a7a056c2c88325005a109c1d390a7097e12f42f3809524821e1426084c320c6255c3a584fb0ab2046c1b48e9b1be9046e25e802d092e14f433494b70c2a08b40fc88bf06060d646fa86af05c6046a0fcc667005a130c25e84bf1c12564c7a486a904ce268454a89e5061658da04ac4270a6a14f42c883a7214e12fc3c3809503f2562c1938666874f00b425e84bf0fa23622193c369004e14f45ba90c916a50c960ad84c3097a007c01380b326aa447c15982b1064a18b4193439f881a1e1a193c427098212fc38180950b960ee41de8665248212c43c24095898212fc0d18095214d0c960ad870d0e2229ac538866f14e909d62a3853d0ec2193c34d42658e06068e3b090c282bb490c01684bd1da2006664d81c30f0e103400c415b8b4200b425e84c10c0a056c2de870d0e22057404581a31da214140e182051936218c99d817d11ce397c39680c712b1068e2ac801f004e02cc25e84c10b7a1c443868d17005a326c1b081a31d821abc74d83268347007c01380b3097a13042de870d0e22326c1b085a10ab200b425e81c3267617cc563888b1c9a1ed407292311d1d057601684bd0cd2057427d85591ba6326c0e18361158e37d20aec02d097a3b44703817b0409056e01684bd0c0a34d42e684270a8e) (q (ReplayFast.packedGroup 6 0x54401684bd03b20a8c1ca95b7120d04f6480820d11fe04f41a18907018e3d1460481dc827b11cc25e81a3094207cc203905f01ca0792093c7790ee62484491873108fe1aa43af4125803204a405484c1097e172c0ab812316ea0f7439688e70f2e060408e812512de082c1078943144210343bc837a824b047405484c1097e172c07e835716ea0494093813d033e24944b3942912a225e43388962833f04a426084bf0152172c07e835716ea04f40cf820f127627bca148951145219c44d9419f877a1de4201819f126e2eec8bc419f881a113c4d6815d8ce6280209ec97d12aa27f41078a2d089e100a07ec123098212fc094811b0152172c1e08b750ba61c9c04a80a30032130c00f80270166199c33495931e9612fc25e83bd0762055c01684c3098204f41a983590efe418c434895701fa04740cf815d188624320aec20f144205744c8419f920225bc4b0815d8122050a09ec67f02ae040c0d1813d12fa24044b7896101220d040a18963024a031c492413d834604f448e89131246240c3e3847f068a237448788f30ef24c24490413d8346040c1ee820b041e1cb446e88df11e6206409e8403052228b44c880c7107904f6081802d0a8e151426184c10062101c831877f04f61d240d690a711861bd43138c81197a04f40638937079e250a09ec9cd087e11fc9844123898212fc0168129023602a42e583c116ea174c04a8019097a007c013897f123e057409180b3134a04f404895930642082c10781eb020625645178ddf03ae100a091c91f077a0d5c105820f12b228bc3bc8123081a252a0aec1290152174c48f802d16ea25fc54a80950a8e12f4013853d01c604f41078a2f0ee60da4350936c827b04a408d80a90ba6247c0168b7512fe12f400f80270166269404881f31b8902a6094802d01521dcc3b580190bca0254051811b097a009c29e84bf027a06c40ae81db0cd2077c19981e3018e03ec07181631a6e39dc0c9819f189a255c0ea82ef032252dc1e486f5046207e44f78a2f140a4ab44e98477286650da118c7730ed6296450d8a0083f304a43b9902f162607e44f3898713a211bc9ea41f988e22ef44fd82af142d078e199802d0ee61dac2a284c3097a1304013853d0062078c07d80e31a6e06ac7d8871319160d6c49b895d12762564810893483c700b425e84bf05e6485c4ab908901970e1c06541df8206068c06381e313ae17bc14841db8a8e1514013853d00620d840818101018e038c5b58d370d3e474c0d5415d836202a400c85e5098612fc7a5815d06a6199c32f824f202506c608d8095025200b409e80a90ee61dac00c85e5098612f426084bf03623d2c0ae86670cbe292c1f4835702920ad44ab86271f62118a0d8c7730ed614d400f80270a7a06c419980ab020604041f480cf01c6058c69b81d3032106c601681a306de0a9c64082d322f2252c4d989ab139605244fd41a3805a12f425f8df51e3e13ec78e413d825202a43b987230032179404a80a30986007c01384bf015a199c7a5813d036255c405581a329b21d94a2c41b1827a12fc26180a90032179405686671e96062c0458129005a1dcc3b58095097a076c60481df03f203c41ad81dd036224a20fcc53d004e038c01684bd0e0a3b8c063898083bf14f419981bd0e0a031c11841db897e130c05480190bca02b43338f4b030e04a401687730e46025405184bd092649d410394d901d6068c0de936d134106f652784c91459068e00c85e5031605d401684bd03463c8209ec4bf098602a400c85e5015a199c7a5802d243a062c0c3808b02521dcc3b58545097a00c4927813d1e8a08c40d8835b15f603940d581a7091a081a0d8c3a312ba2564493828e827b052468740a98032179409e80ad287e00642f2813d0316063c05680a9012a028c09484c30982418c33480fd96aa00b43bc8545097a00c438588f9179e08b4a3783bf03562bec07e413d815200642f28095014604a408d84c3098206c40c68185037a077c831870b03be429c397802d11f2063425f84bd0ef2151429a801f0062255c5e7813d191606ac8878afb019e321c497413d845a06140c680270a7a04f420981db049e031c98c80fb02060784199939b04ce0a5a0efc02d097a12fc2008d84837b151c29e8703269a06f20edc5450826031ca3541bd812a028c2a3853d0e0624f435091d7063e04020d8c095015200642f280a30a8a06f40ed83b1077a058c0d88869201506c60168545097a00c40d38afb0361076e08d84bf097a02540168129014600642f280a9037a255c3bc85470066007c29e819127320ebc1f186692b2623e438586a104b64c641df81de837b130c26090630cca0ecc0c840a98032179404a80a30a8e151429a8033003e1dfc05481bd06d2040c08081db27323ddc1e2840305ea4ff421e844f0e922d8c13141db803e009c29e8031030a02740a990d903b623ac5ef80e2837b12fc25e8095023602a400c85e5005a1dfc1f380a3003e00c4a1f86670cd206f4ac983c10776064404e815303b6255c5348c3f28de1b9c1ff41db895a076408141bd805a12f41f385470a8a14f401886410d4232cc1ac8bdf26320f1c081818504f61d240d690a70452189c65e89bb081a06c649289450bf6257a054c77f0032179404a80a3003e009c056943f0cce487430a80a90c8232cca2c40a98316) (ReplayFast.packedGroup 6 0x8cc12c8874846b125c01684bd049e3cdc119887510f643d440992ff069a0d441448234849f125c34382730699091e20389cd089a1c6211ac02d097a398470480e517fd08ce00c84f5005a12f425f8fe90afe156479a42319936006426184c1046208cc21d87870efe3ec42eb87168467326c118866106c2006405885470a8a14d429e80310466115c1aa81ab0d3e233c203802d097a04049b68a9512aa27f492e8b30846700643c384650b16031c08142318cc20d8400c80b12bf21514013853d006211341f0845908821e1c15a81ab0b160f0413881010406038a0aec4070c5e00640168547097a14f40ae8c9b046619841b080b11df608c422683e10f0e0ad42c582711e161a7c3578f0d06162792119c15d1936101c3178661049608c68c98a9b1f8a28020aec6c1029200b425e82311df60574359830b1e1908c601980190cba007c12f82f5088a00620aec0190b1a1a9c38f84f5005a12f425f8f091a823c2c77d86b30ab23c342bf86310c6621d443d88732036204c46388532aa2554c1a694150d1e1bfc23a861d114a3eec03985c109c1052600c8033003e0b140a4815d190a1974105c25f03bd07e601684bd03c63bec1718f0283c70ba458f41df805a12f416b81df05a63c0a0efc2c50a6a007c01684bd2b6e033c0eb8cbc82bb0524317815d0cc2077c16b82d30369077e16682c50066007ca4b8263054e076c16b828c836b00b426184bd0982350c7818d4520c505760a482c5003200cc00f80a50cba1da43bb86c104be05740f181b5067e077c51441e3805a130c25e84c11ab63bec83182e90519077e01686f9046606061b1860726e618720aec149005a26744d289a913221be430383d708ea1cac47288e9113a1e6430e82e905be12820a4c18104d605240ae822d07b60b3423e41db858a00b429a84c3097a007c260906308ba033c16c8cc882bb0b5c16281810506067c08d862f005a151c26184bd098214f454a894b272e1a6c54e86811b26418c7964149858a046c0c084bd11f21b9c4b2815d080e0524b098c3e82bb077c0ae81da83bf0b144a5415d9f8e05720edca951f8e27f20cfc4c3097a007c36f949b0c59060608d80190cb6060436389a083030b143178019005a151c26184bd003e130429e865711f2196ca4d89a1272e1a6c4d486811b26418c09ec2d71e59046e32b801980321b040c0811b027a0064353802d097a12cc019801f097e1acc35f8f371e66381c78f8563033e0a0c1448f0b03b60bd450c825e83b7006401686bf023612f478f813d1c0e06043598f37033e0a2478582830d4e14d400f80d3093a0b8c0ed80cf136651bc3bd8fc9080602742f441db893a00b42a284bd0062031c18595230576203c7788801211a06aa0d8c02d097a3634052854509861304018877720c6317406990a7093a0b8c39e89b3140a031c9138c74833f00b425e8d8d014a130c260819f0ed21ddc83180d3093a0b8c4c88a331366194c0638a2b183e1a1c34e89d2833f12fc01684bd1e66381c03585630d4e06c4069819f1e1600f40ed809314ae1e7a0edc02d097a363405285470a8a14d400f803102ea05ec76881d918da033c0a590a7089a11043a4876f072106c624e82e3093e0d420cfc4bf005a12f4799806b0a6a12cc5b3819e830304f400c86bf0d82040a09ec0190d7e12fc01686b3110212f4360813d1e663c7479a934310ea21cc87a88010f6a582474f80e51336397209ec0190d7e12fc016813d0d66220425e86c10d4e060478f8f37036203947509609061a1eec463868d09ba10620d8c02d097a006435f81811cbe0afc01684bd004e4bfc8208f0b20d63b420c0c0190d4e4f1443987b5246206020d1c1c503130bb406041818d4e4f1443a90f510e61acc360802d097a009c0c4818125fe410469e8efb20d63b020c4c02d097a12cc072926f1d45060601684bd096649bc730413d80321afc00c802d097a009c25f813d1e661b043598a3d1e3e3cdc3bd92d91f4e291450f87b70f5234fc8238fa913263a84768833f01ca459c72f413d80321a9c00f80270b0628f443e87750ede1fa45238a45149234fc05981750bb2174c51b8a390bf617bc10a4129867228ba093d43b215d04963de878e8237156c259811b02473cc49de411b80321b0404a855b096603f67989342815300b425e86b31de5025601684bd0d663c8200cc11b012a00b409480a90b7e00642e98123024e2394430853d16ea009c07e80e3024a04f42818559097a007c20c8dc5223e31840598e8501e20a0c82f86af26860b7c48e897d10f6083c0c4413d805a12f425f84fb2c223a7a092c02d097a1414b088ea081fb006408d81290152174c26084bf005a172c1e083b116ea025425e84b3060603f41418357024a022c08181a3056a04f4799806b0ac206040cfced102f600ec9668092830300b429a84bd003e00c40a681d316ce3bc406981eb293904f62ad86af268624744be887b041e204c1a741258032046c09480a90ba6048c09388e510c200b428181250a09049e3e3872d07ba244a092c0190236025401681290152174c09180fd06ae2dd425e801f0062049448e891312021f1c46e88e911e61e64093890f07ae083447f813d02a206040cf80c703a6241c1a181a301ca3b8a0cfc3570206067c17b8906833f00b425e8027223e0b6a0c0c031003e)))) (q (q (ReplayFast.packedGroup 6 0x27e4fe80190986130454b8415085a28544aa8fb1018e31cc3be402b8cb60062013c0950032196c04a862f005a151c29a84bd0a7a027c013802b0a6a14f4119939680571a6c1234027812a027c47c822d02920064199802706b20d4c4e48983033e09ac9cb95c70f0a1ff42eb85dd11d226e440f8906804f0ccc04a809f11f208b4385862f005a151c25e853d0d3e009c90b836505de0bc4051802b131226444c392ad1f8a1a0c13688dd0812107c73088ab1ebe088c31a40a38a8e18bc29e869f005a12f451789ff13ce1a0c1188f2d1b22429c204873d142d00ae13595c70fee1ff445588e9255a00ac4e786c90d0618d2013c033004e18bc1408095013e23e411681491392260c0cf89ab06de0f6c13593970d062d3425384af139a08c43fb83c702ae1b4204fc1490032027c19980a30af2162c3c3835906ca27244c189ab07b609ac45740a3813e052438f862f005a151c25e8033004e14f405180a90efa1e1c39184ad06b20d9434f82811392272c4c189ab1f1651341ed826b0d0642240ab88dd1b1e26bc23b8fba8153027c1998095029218bc00c85dd0152022c2eb80af06b20d4c4d989c91396260c48389b9289a09ac46f9619103208b49838965135902be00c85d70bba151c29e869f015e10843b9836e815f006425f85d70bba007c018921706ca05443bf91d3015e3d1c7a280ca815f12f4013853d05de0bcc37380fb25ee038a054c09f0666025431780a9242e0d4c1b2877f080a02bc4d289a71a7226444fd8986815f18bc0578a9b14021bf47e640af83963f02054c1491392272c7dc8982813f02540a4862f003200b42a384c3097a14f404f862d12ca1b5c36f871116c24db434d869f015217743b985d107d602bc2968100815f009c01891d701c205ca054cb61003213d401684bd0a5a02a477d8df51e3e156c01e8435204a26f40638e4c815300b425e86af1c0e3c2c1448998813f025400c802d0a8e12f429e8b6101464db49a68b56812b18bc054809f012a1a9c33086a719360d8417c86a719360d8400c802d0a8e12f429e824b015e028c9b6934d0d3634ec3b090a70e2e0d7c2a540af993600642c5877d0f0e121c1af4095805a025454a8a7d0df2181c057861d10de57ca057c0950c5e198404a809f193602a411680af06660c040638955003202c4afc82ab14e200642ee8773040a084451640af813e025454b80a9015e1d4c14640958032163425f8129015e197404f80a9029213d425980950f66057411681810ea6547c0694181805a2a6c54289a70df206020aec4bf0f6600b425e815d1e063a6c785415d820600b425e84bf02ba034c6fe8c71007a4fc4794415d8ea6272c06381c912b90256146824f012a1d4c12441298a5a006204fc129013e02be0a4862f0d8208d44e3409f825202a4317802d0a8e12f429e815d013e3cb4359869b0ed629c204fcb6102ba04a43a580a9029218bc00c84f5097e027c05780950f6615fc83d8874815f052400c802d152a29f44e386070df21ca446e88e511562274451824d0c3a2684136822d01622f044f28f4306aa1a74057409f805a151c25e853d1b1a3cdc359869b0ec21db4844881b013e28b20aec1290e9602a40a4801902ba16343bb8249049e034c0d882f9093a26ca0d8c02d097a00642c6865d20ae06c472f4249803213d439c415d825202a40a4862f152a29f44e386070cc21be40168bc113fa4ab4472889d06e61872094c02d0a6a12f429e86a7025219fc341815d048f233c9b6415d8c5e057411ac3610cc105760a4862f13560d5c33041298c5e1a9c0a4802d097a19845b0812926da0d841ab89c9138226ac98e88b111ad04a600c86a70c5e02a43308b61016208c40a485470a7a1a6c3b0869f0ed61db440d8357005a151425e8031020604040709089035a2bec87289bd018e0e1c5ed40af870e307a054c5350986130429e80a9015e04a40ae823120c608ce46780a2846300b42a384bd0a7a4d346c9415d815e14d426184bd098214f435586a902ba12b41189063119e2e02118c019005a12f46c6858b2981057601684c3097a13046ad8d5920c504a60168407029215140188a95138e116c22f844913fa25540d58b5b023a320a057c02d003213d426184bd0966130435380a50b1a418c6c686b32962364a054c62f0032057411682310cba08d405786c1012a04a405482550d82006432e822d02920f5c11988dd115623cc123899d134e261c1268267074a1a5c98489a8848f1a9c4518677049222ca054c62f02ba08b411880af003219740a48545006226944e4922f08b211044ac81ab036e02a2094c24702522692123c24704ab28a46188990848f09b419c83d7133a4ec4458824c815f08d400c862f02ba08b4118865d080e052405783030d0e091c4e489b3139643a44fd4247803208b41b38255018e091c3b785dd0909091e0638019086a176c123425586ce0bea123c22d17860e42119d08720221caa057c62f02ba08b411886a70292091c1198255097e00b425e80190b1a3ccc199822d09ea02bc8d680e51006381c3d08f6c84ab00b425e80190b1a1a9c72f8f87051214b470342338cfe05241194247848e093e00c858d005a12f43608f1e848f19fc3538232846b0064317815d045a08c432e858d0d4e052401684bd06da1dc43598247046a025478f86870467) (q (ReplayFast.packedGroup 6 0x148c03b80530aee02dc8de818b0b6e54dc4548fa90a720a8432c864f269a34ec2f283c721de05c200cc0192369099e00c958e82e300640b84265803209ba131c01926cd098600c904c84bf006439d42538032094a12cc0190a9d04d600c8134806b006401a41398032149402982ad016618a49e08139044a0956113963484a30a0c15082b30696424c8b6409d8782027414d424f86065592126c62f27421332124c24901fd092e156921c849301dc83542058c2a0b3c10242478d5e52f211acbe5046908de00987f5047508d69e5924707f61d54602423386160b249b593d114f508c600c8be52c09088e9e88b78842350443c984b727ad082e46094a0840b3ecc8e441f9911e1f1405741dfa256184a0edc7252aad072e01b81b0837b18bc9f041b5843e0b4c9ce93c28363006402c93cb0aaa02d419085770362153a053c67b014e08f20d8c55500b2148492388c50e821a920cfc5e9028a179a0c0c8752036268a0b9c30b05120b1c541416d8032044c02e803482bb1a64a96415b86ea0ddc3c441578e2a0f841d04149817217b485241458e22437209ed44727ce4aec28f864f0b9e439a099c2e9025f0e14a798cb4825300fc267411b8032044c02a9097034e4b941038f2b02c605b4906839d0295032e16c8e2e815f04cc001812e81570bcc08040a987c20944a3240a3803209e413f803480670f741ed83d115b22efc61a8145285100c627d8f6c805b080c5d940278a1a4dea00fc50f26f5006600c80310ca200b425e803100321634353802709ea12fc00f89c306ce00cc78e8f1f0ab234c42bf8df510e6214c99384e31d1e000407284e51c9900ce013803100661dec5364033804e00cc018801f003219744cf8a2b0672278c051876f14d9028e0138a2b00321e042ee891b042200642ee891b13860d9c2c6894f018e2f14107897a806700c4013877514d9007e00c865d0066007c162811b041500c601380190062028c32d86551516270c3388a78814700c40138019005a151c29a84bd0066007c29e80a90c9a067c54589c30ce62a3c9cb88f90d36096c0ed80ab01460d6412340a3806202a40cf8027003219344e18a8b133e19cc5478033003e23e412d81db272e2a443858341151a28ac05185d714a24bcc2058bcf142502ae2a3853d0d3600b425e815b027902a60188c9b0062511433080a9003e00cc12f80190986130425f80ab06f2206c387930320c61cbc39e8fab01460ebc1f185d703be192448389b9139227344d9867f103e4ad486340ab8062511433080a9003e00cc12f802d097a12fc11b84251e1206d46a180ab214e1cbc39e81df139227344d792ad07de23744798f6f0ebd02ae018801f0066097c11b81b5080e109437a870d01560d74199803106b2077c4e489832c7226aa055c02d097a3bec0fc89c9138e260c4dc92ad067620f446f89ab17be20641c589068153007c019825f005a130c25e84bf0e6e1db47a5881b01560dbc11b8efa80eb1d94350407388aa12c2018cb61025200c403980bb058a009c03a82c5003213d401684bd097e381468e907080e712f425f8019006201cc013802d0a8e14f40548e5d018e02bc35786a91e3a3cd41a9836505e60e2435040af803200b425e8033003e12fc54586550c9a0e6a054c4bd003204a40188073004e13d40168033003e02a4439885328be4c9c6d98dc501ce37d43578a8b0caa193413082b71bd502a601885592366006204fc0eb1e3900c601382c5005a12f40188e5f0252027a018c073004e04a4063802d097a12fc799801909ea007c0188e0700d602a442d87a722d200ac76840a9897a00b425f8f33003213d49c5409f805a12f404f8e0680e701cc25f802d097a3ccc1628027003213d400f80310252381c035809f1cbe031c05483a910b2216c40987a70f7a02bc05185dd0bae05348b48ed0815f031c25f802d097a3ccc2a3849707be323c2268f1f01a623b42d18ea11e6e234c25840a9897e00b425e85611e65027e25f802d097a3ccc00c84f520e21ea4429938a80e70b140138019005a12f425f80730a5a01d472e855b013d01d600c84f5005a12f42ac857d10e6214ca2f84e31b6600048124073a42e0b14013801909ea00b425e84bf018e01cc03a8f1d0d5e2a5453e8a8b12aa1be432a89a1263a14b44728e05113a0a24784861d05ea182479487b30afe21d480d88010f4a19e203ac01909ea00b425e84bf01e2039c70291991d3d01ce013801909ea00b425e8559025201cc03a80e70afa21cc429945f264e3712051c37925f21e1a03ac4bd003213d40168df510ae517a039c559004e006427a802d097a0ccc3578a9514fa2a2c698857f0e364c7432a8c9310e623744d0885307b6138c03a80731f7611b424c8bbb1459027e00c84f5005a12f425f90250afa010c02088751e123b3c87a8395018202560e88f288057054c2ed814a804f006404a8657012a052400c84c3097a009c54a89c7242e27f41e892ad11be206401588f90c5a2a5c3888a53013e2ec45ad8b6d123a04744aa85dd073d027e54b89fd080e3d3421683651e822552015c62f012a009c54a8149138e485c01589a104d627f495688e50ff6237447988ab07a2185411686271f8a112c14983330116027c3a5867d117a20540518a2d037a102497640a38c5e125c3b6834d15323fec84a86cd0c69) (ReplayFast.packedGroup 6 0x167a167c6dd27190ade24b8786852f0a0c5db4291838e51c2139c52d0d6653643ad87650bfa49d4a82426d85060d149f680b284d74e8c89540fd89b603f212ed075278909561fd81aa83970bcc0ec9466826707641ca80ad029d048e19a8c2081fb00c409180fd0266072c15686290a4a09bc2bc80ff0ab201dc14e86290a4a4f041568051006e54dc12a8bb7164a05d42ec91350e661a9ca2c858117fa21f40f38ee084ab18a429293c1055a014401b829d00ee2edc2ec818f0e6651645658bfc839704cc01880fd061a15643c5930f1c3603ac9a18e4c826700c407e85590f162d44987857d1b6613d4314934329de36ba07ec30d01fa03c48b580e70f162d449878dc481fb45ac95f84f70266156425b80e501fa3a3a099c4fb09ee156417c41238062048c13981cb04ba04cc018805f04da18a46dc8525055a09ac1488e5b05de349437082548523149431482ad0ab24a74143426b8f82394a12ec1cb00be15e471093bd0c5221d4841809b04d6369c29282ad278216842348e1901fe546c1778e1121aa09740e180b3070205d4057426b8c521aa446c95371c21072e0e5813304d5072e0e58e2084e745ac139813304e60a44ae287c101e23c82148c0712b8a0a5c70442738396156475195f5261e39cc43a901b04e6372c156829101e23a52148c6af1d363a7417a8395279252ba139d30f10ee1e84439885310ea2124afa8e7309ee08b42ac92b3059e168474d95211d3909ae038834f1cc104e673981d31cfd048e0188559096e09cc091826b295636e4314852501d604e49e08e531c6216840e18ac684d7048c2ac84b709f6550c13641238ab212dc091826a84e745ac25b8ae52956156425b827301d6578c70442738af2023417b8f20827302dc03b813884db18a40358b5110ee1e8455195371c6109ae11685791cc24c3c0468b2710ea21cc43b83331b72212442987a1059d08461f694f682ff0bec6074031861a00c20adc6af238d04ce95593bc823f062c08981d520b500c60998031023e056c0bf8e150422064c70a8cad1952156425b821f05a60bdc70b82b10d6e09cc30a93d71f4e53748bd90390f26222c70c867b05821d343a783ed08ee0d9480a95a71c2220c431781c30c161b542f942118a4a388416982110f86385c30a8b4882ff384c2928559096e367ca698e110b7e062c148415b806203ac08f852500a604cc2ac84b7006e15e417b8cbf2956394c13693cb179a15dc71f8b23043e208c8bd87cd11320c0c9e683f70d4e079c847411f8266047c70a82b71c35047e2bc8133006203ac5c482f71c9900c609985590062369c70a84fb16a20adc01e88731c364e44429852102ea05ec99183611c2100c6099826b00620bdc1b1815b1b5a15640bf811f10ea16046d58c7d18f212dc10f82d322f61f34412887129ba1fac44588071b620b041f6847706ca36a40e1804702be17d433794372b5608f4416826907061efa1b2d14b0a6e57620bfc52118fe0bdc1b183210d6e15dc2ac84b7006e06dc41187e3113222fc0f58da30c0608542df875b02ea1a8494b85e482b719fc25b84fb00d62d4443a887310ee200442987a128be45a4317871f20da14e41b2803d2722025c0bf8179050a056a1b2d14b1c490d8e2ac8daf1c7e13ec5a8803d10e64e44429852102ea05ec1b142918b6e1792018c031052236b415b8db2852319fc5a8887510e621dc400884910a61e84a2f871f05220adc01e82d3198a4e4410f93c3058249640bf817925b50a461678e4284d715e41488365066604846dc8cd31c92335c27d806b16a200f443a887310ee4e4440088530f4205fc0bc945f012e09ac0da43658ab20bdc6d78e3f1ca613ec5a8803d0d5221cc9c888d910a605d429083639c4e4c8c1b0c5b72a090a462bc82910242392415b8e60852315e40468290806315e4199808d0061094603b825086bf05d48324133861a04ca1a0c74b092e1dfa11ac2d7068104ce1b0813306be15540268559006e149485a80e50c2a0d8c88e82d30f860d041b28b4f19ca08d474a436581e20a321b1c525227e16842aa90b50c2a156425b93af01e239d494594e686bf15542ac90b501ca18549d7835e86c304cc18682f706c2039415b80f11d1d0d862bc835d17120d7e0788e8086bb3a140758efa86ab16cc7cb912a869f13dc88a415b82b606d2099c30d02650d063a980590aaa44fc26a85a10c2a4434234433f969e0402193d23125064eca186c559057712dc2a1423187a63d94365413385762b94186813303971e2c9de413380b215542ac81cb05ee047c43a857d0b0213d4353913f09aa168430a8327046237048a58dbb0386011c2f988931116223c3f98f590f8a47346de8b4f0266370a118c559006e15dc10f8231036209ee19081da846315548a5805909ea135405a8c8d1b9e08c4023827b1bb50c9e6fd832581ce372a0e5cdbf191237c417b81cb1bcd0bde2ac82f6861b37142ac80e705f337d417bc78b268504be17481c1025d0b6e18592b8859f13dc035803f2722517c04b8f9d09990aee3c5930e856f4c3c43a884928550aae223836e8537006c783429789f64452149c03f20510a460188e4c85031684932427f86762f6213dc4b7239a042444f87d909be1e3213cd5ff006900c66d98e4316a2380401842758392210a139c525056209be35b866884db))) (q (q (ReplayFast.packedGroup 6 0x19142e2906284cb2f8419c8bfa84bf387c731807117e6387a0cfc57526f634342e685cf0c1a097c0cf424583e6527200dcfa90316094c122801a82af118420b40ad80ee0c8c93a90ef006a006e00d85e4806700cc05681570202051602c8bd70289055e056916b02ad08de13282b482af02b40198521227e1684462861505aa055c166852105aa44fc2d088c50c2a08dc2aa805907b6189430f80b504f215dc1df8d4d1aa23aec8e193cb214609642f68ede84f3148416a913f0b42231430a91ab04f10efe14485af0b4215dc2368ed5077e12dc2b088bf06064622236c03d038605ec2f98893111e1fcc3e2915c8883003c09643db9e723c4c76c806b0512070c0bd85f3106a580211bc567046e0b1416f82e328ce3c3c75d80d303ae12dc91642378ace3d9c45c8f7d046e355475d42378d560a2401e8237276d055e6f78dd707b6055a20cc56710d621b42ff948f29310dc61448d78815b040c019c0ad08324a0407288170a4a44fc2d088c50c2a41e402982d508de09e401986ab1e263b640e18157808e11042f9403380fa014c2928033242a5564392864f0bce51640f98b9709be4c64249848b11ba30946358f1b189100ce292805300fa055c2df87270b92173c595910b08da07cc52f8b9709be31a461e806d00de2c04474871b00660dc44134419815a1064292913f0b42231430a907905aa039413c8569026e3c3c76a8bf3008e520c006882084f33a247388279008e1106a5d8892883302b429280e5083215a4462861517e600349684419918a185475283f7896e158496842799aaa39c2056c38309361aac26480ad25023c4c73380430d564a046d08da500fa014c29281c7224e4e7c8df87a90b421d4c53f8b9101a614cc7548c0d09c24182121c4b30c860eca056c0ad0992391c24d86ab1cce398c2b084b701fe33440298ccf2796087c411917b11320c0c20c40b38d3e11047db40ad893602cc07f818b07a2061c0c786ab00a6149405b824300ee02b4a1f91f504f2475c1fb84fb0aee4f2c3508489248d13ee29985390d3e110432083b284f31ea47d38f38816703fc292805300ee02cc13c85e50b4216dc1e891f509d31ebc7be948a8543071c9cf4279854201dc05b80530a4a00bc13c44e58ad2001224dc525093618a46a541579736055c05944e397de009c270c4b30c8617241d944df89be31a224dc4c90a4a022c262849b0a0a0bec600449b8992218c473849b01fe090c5f7864300fa471402980270b920ecc29284b3060230543e3949e893703fc43188e70992138406983010ea6303c60b8779182a2fec24d872c89c3218c47384c909c202dc02985250b6e062c2f2802f054630543e38c06805f00bc00d44e190c6239c26482fb182a4c7439692ad18260f247da8bea89bf4c7439692ad18ca0f247da8c3c89930b7c1728e46898704ccaaa44578956129422b44c18b9e4f02237c07d0b9a1764278864f1655051605a85550aea142c89f88c5010613bc31e937b028a173c312825f84be17343be873f08de096225fc61505be1f0a25ec521108a469c31f8573002e1c9c2e2865f279653d489544b38b8a343431e91c520c6222425285cd0efe135c3b1912a89631aac0b9449f824a4b0a24cc5a10a12135a24ac1eb178d123602293a489131d0412c44859d3a495c7014481a822391223fc0fd1e39111628a8445089911762e284ea87af47148e8429389fa0a4a019c3d70065006e00d845c887f1c8c21f42f78b6e0bda0a2c727028910d62ba843482db02e40b64031845a00c223ec05b0f9511ee28a8eea88e70ce45c344718b6247e2091d4e502462efa04ec09d24e91046844841087170e2c72743e387c6393a1efc051268e02cc1ef90b288df1c8c3a086f30b36165c2f2445d8b3a05c60b885ca88b707ccac1445983e607ac73c44578ae6191c22acb71089910f60ee843d29ed113691c92cf078d105e20b80d28897006ca40443b8c8e10ea19dc33b168e2bfc19c8b288677112c19e833b15f1112e57a83451641053e2dc814e888f07f45fe44458e4e5232220c493091e1a8221fc70d1f45104621f9369185e30e42088c40887f125caa493688877518c91c9140887301948fd4435810634342e884f2874b021c1d2442f8a124dea216c75b0ab63fac2be442b833a109e27a934a883f4a8c042841e884b16fc210c4f5234d107e79e8ce0883315dc350947707ed0656032819488271f8c3f087d70f6a40fa207c517228110360048f5a8817013c1d3440989ea2a1a136c26d068d10160f99148880307a446443ff8abe30b477243fb808648d411e85a121c10fbeaf78ee487d7435c9e243e3a6763b0a1eecda7033a37121edc1c31bad0f4602180411d750f3e1a48b80877f348c68f86f28767442ca2c43a981fa381c0359404874f02e40898034874b4eb434f43a3807e289c266437b8172044c199834900be0bbc1ca837b2996188c98a436d854e213207ec36d01f9099e1338bb2873f0bb41b0439d8f8a0e04057439baaea41aa1c8c5af09a50e2e0e8828c87130074652426f854a18a4292826e870f01c491b4383855a44d21bdcf970b7651ca1bbc5a10bc10dd66dc80eb1c410dce6f880eb1d1500c6018836d85b20d967d383638f5250621b0c1c72bbd0d3e10d8175268d0cd692a92fe861b071c17ccf7f01790bde08a914b0a6e) (ReplayFast.packedGroup 6 0x3ba40db94b51192392c004806d02863b1a066c1f3096a145c03e8b9125ce222c2df8ab9242a03347634293a5020a4a12ec55b0ea6138c74793b303923df412e88790d524dc48f192811b81090e78f808d1d2607cc2b48f1f096a138c06985350b7e1514793840f1bf21084121440f80fa103a2a2ce930f1e1ef486f80d88a6b07cc2b492e6899700cc2658535011a11fa29ac4cb006614d407e8f1d16723a4229ac4cb003600cc2ad80fd1e3a37dc74884b503e652ac792852d29b2138c146853504023b940db94b51192392c004806d1d86050e93281d902862bb229ac52d096a1f34411888b0f6e2ae49108ec300c6033683580cc89c74ecc5c8888a899700cc78f8f23096a023474983fd83e615848ab92c6848700fc25a94e90f3a211c40284cb233a3bfc2d095211d89056e1418c1a803700cc0ad84e30036040c07e8e4f079e2bdc726824301fd006e00d810287c73eb46fd438b81064a8c89042938a2a4a8c31f91a700c6197c2df861514be37041498e8e803700cc0ad801b09c502b6354853480370f3c07f80b7011a01dc00d80ad0487014c28b937b0b9234348e28077048502b600392812241001e0e3855b000e51c200dc55b079e03f46af8f1d00a6148c0e3801b1d860f8c9e390410082168435487a9237e40d42698f2510d61d2c299853907fa02b200dc5230b6e047c7d490351dca0a0c30a81eb0716006c77e44e38066056c27181028a87222ca4544f197221ea2271caf71e3e014c07f80771ace0f3c29184e300ee394479184b70ac213c4762853da0564102278c5231f4239442db811f1f5240d477382830c2a07ac1c5801b1dfd0e2e17593d282b700cc1c5815a89bf43d443a84df27890c0639284f082b714f42a18e4d02060a3407e8e4f28f24a0471f830102b6394c17484e087170234019853d0716150c70b8b391b5d0e2e1c584b5051a150c0e48a0f2502394a2a1c39f051914f6146839f1ca10e2e07e828d0716393c022898e8a6b29bca5544fba38a361226fd28126d910160ba8404892b03f470e4141808a050222dd2e5230641fa21ac2ad1655102630d95192519060e8a692e50306081a12fc02506c9091e1c087dc848b58442129114819b0134aff83a680670914066803304be10d4357855b01fa4f1443a887320361f0424a824708120bd4a5382cd138910262ad845b081248cc79644c383d645ba24ad01b059a208c4d189c505ea3a5a243c7c11d3d10d606682450d5e00cc12f8487278a21cc0808495081248cc26144098d5e137c28a843508124dea261c6af278a21cc435887b1026156c7048f0d05be0a241a583030a2a11b224ac6af278a21ec409887510021fb480d80fd0ab638147848e9b05be00f41448f2906a2125c10f882321620b0411c89c50e960fb41c080c708c9121e357855b01fa4f1443a87c101ca3a7cb0683a888b73a6c79443dba81e3c321d4c0e506834a04751424b8ae6549a122d4a9019b097c019824504960f6c06682cd068248cc79b930d16de082a1a0ce071e6612dc2b0806b29ba3e9c069879d0fc2222c17a83411de2075c1d4936d053a116a1a0c1eb036e125410b85f50eb60d0222dc0d305ea36246c68b3703ae14e446983a908b63b440bd803b0386446222dd24b20fd0ea6069822d2a522c5c1ca81c31da103361ed82450066092c703825f1e16087c0668f3324663cdc9868172819b381c144803d05be12dc2b0806b29ba3e9c412878d01a61e743f581050752580411c8ed102ea0e0406643db848a00cc1258e0723563a821b2c5e906ca179a125d2a5048b097c019824506120394750424588b6023412f83db048a034c184824b0d56121a125c2f5059a303c1258517059a01f425a92d12302155c73884ed0b9a130a184c5690611049625a8124848b09149d988932072408c243d2811d510f6e24392811d521aac2b383da890f15a49408487096a3c4c092c1252c11116e046845b21563a94184c1f323220c24264c7b701b1116e046825f099204dc22d84fb01a514160c5954c89f7533c5628e7088b70b8c3a993b303921274a4e8893111e079c22d8837109610cc1f68bf71ce2457c125c615049513262b081371d12121e30d804b096a479a241c787090e1df21edc4b50f363a221b2c59502e1097e12f83db00660d9430c841981fa39721b2d4a904bf0f6c1b2808d04be0b941b2936521161ea404684b507b610621b2c3db0066397c79982e506c910667d390ab10e10f6e57b810308321abc0198483278a21cc26483db1c35132635793c510e621ac43a855b099113864e294aa89932004411801325720c0c28b846c8907186420cc103006614649408af71cbe3cdc17280ff283234349bd87a9081318bc2df841884e715cc20440ad84e61a943bf8483015a03fa0cac5332a6e5554327906082ff00e40ca4033806605fc2ad911d23b1001e00394a48937231426c85a109ea15ea1c1c791111a11a20bfc033020613240bf80fd07061abc9e288750ab6126a26fca6f2689126e72282df05f62714411417f81fe00cc24d81030a1a1abc2ad93c510f621cc409886b08da2c8c013830306960a0c87385d302fd132630c8032893751e4081448ba6862dcc68c8874891318bcadd446da6f64fdc89b44618f0e05743c244178c9e40d21edcbf3077f0034a74420b8ace58341054279a6f6)) (q (ReplayFast.packedGroup 6 0x39b408992e513be0cc4ab8424783863d840f381a7020a091c22542458af20f3c122857f1c110a6629b9096848b15e41e7817701ce03f41228d931d460a6479a851524ae58440f987b90b7e1f9490a84e31ec23cb476982f303ae015408980cf1af614cc29b92e5089909162bc83cf02ee039c122842701fa51fc2548459084a3bba254c55f01fa1adc223925703e61edc3dc88010fca226c2718f610c063ca4767875b05e6075c02a80cf0a6614e482793c2888f15cc28a842d96e24d2a213c0fd09f63a7a122c579079e05dc0738245084e03f46c28e9f1e6a019492b81f3222a1ee427a87e528fe0a9c33584e31ec23bbcab38f291d9e189c0eb91f308b5109e07e8f08848b039c213842d09f60194122442d9e1a156c75181f324ae01943db87b92806420c3f2889b0d4e4ecc7b08603054e3cb4769875b2a9a12b4a3985d90f09109e14c8459084e109673c9611084a3bb2213d47f09f50a66751947f1de5088e16b822282ef05dc6d98299088e0b9e2bc8060853305dc2bc83cf1cc20a6470d855f05ce0db65c8887285cf03f472e8cc9084e15f214cc0fd1cba0c8489b81e70d6e18fc9e7854109ea10b20bbc17705320b9c6fe83611bd50b9e17381770a9d0b9e14c81770af20f3c1b684a905ce03f4ad892ff0f521ed42ab84fb0af633da27dccef27750b9e79682e709f512a607e85591e110db614c817723d21ea443587b10f2612a407e95b10aae0db48f4436185ce0d8214cc1770af20f3c14c8deb0a8e37142bf8e09008630ec97e457f81fa381464b93ba8a8f15e42a380611c11151e07e8e0525fe0db687a887506d90a6601c87ab0a8e05dc2bc83cf053247a43d487b501fa15fc92b8e9e8aff15648f487b10f264f0c2bdc3030d6e076c9dd45599a8a4eec786454782ee151c2a7d5b72bca41c22a3d1e90f5221ac3d88793095203f420392331e1203f48f482eb1b0635fc3d88793038e087c7af93c308ee47a43d481c70072156c55491bf05421f3438085458e9a50dc25d84b924d512a607e8f351e1a12a40f385150ab64fd49bd44a9a9fe44da1b6d52b279d05de0bb836d0a9e398472a81818d5206049e24189a1ea06221b6c36d0a8e37f21b6c36d0a8a00e4254832d1d2d155e1b08f2886db15e403091e90f5e3df407e836d24664ecc796454581fa15147948547990e0d822a2c2a7190e151c27dc3611e5912a6354904a86db4ecc79441778af205dc07d42999fee3a8a0bbc57902ee0a640308e6082ef15e40bb8061038e03f41ca805b06da3814704808306423d3c0f382d901821ea43d78f590fca3df410a817520fe377ca73909126790db61ca82ef23d21ec481c8793054e4e246528615043a0b6433b82bd0d4e093a15cc321095a1aec1b641778af205dc6d98e2b0572398403084479c360f5e0328313071b4d8c3da9392857305ec14c84391c350a6607e92331cb905de1ad8579079e05dc8a780610a8905de7de80fd09f605dc15c8ecf1da6374c0418c77064247a47a78447212643d40fd8299095221d4a09884c857305dc1ad80fd05de010415c85770642155c7028c77226e0f5c254838d0dde568a2abd0410f5e1f943d687a100823d840bd81e701c6018cacd8092857341043d787e501fa382479a8f6103ce44dc18187b10f261ea416c82bd0026521a0bbc35b01fa0bbc0ee81771ba62aa47574177a0821ea43d687af1eb21f147be81770aee0c842ab81e70571155e82087af0fca400c7b08dde8573010489b80e31dde018c16c8109219a24b458182b90f1905de0208e091de605ec0849493219e04ac3a581768a9f03f472e854b854e151e35b8ce08a8b39b489d8dd282670e540ec8133071114d602592c888b7116caa544cb8ea64cb494644bd8ca619648308533260912562ac934e89130b9441544818d66006a237c2e11f0a0302210c87510021202206c0fd1c89102616c8b7687fb4a0424a43efa98257a20ddc1bb2002000c2064293809610220a7c397029d0a0602186a2819b120c47140ad9116539a00dc0ad00360334019828101fa15541e7814501ca37dc12c8ee5218a452c761425981fa357c02c8555016a14848a59247227e3b0c2f685a103860fac3548f250aee4f2c12c4281806602b400d80cd01ca05147918df900d635846b292d31d8a070c01d817b05021e7c3f1809322d23d8410d83d309ea07d40f7913f0b4245ac2f98eff111e0a143e287bf015e21041c284a0850315848ff40ad8066006c0668293050215541e785091cb244fc2d080ad1cd2070c1f586a9097a3a52056c0cd003600cc14982810202033400d8509227e168446285551cb200cc02c928108de02b476381c31df217cc00694e911150a0607e8555016a0f3c7488d5f09c60a34140833f03ae519c5c888731116487c27a90b517ca44fc08d85a11aaa3b0a140c3ef1dca13d4a5a913f00120a02149c0cd003600cc74982931e463a4c0f985690aaa142472c913f1d8a16840e185f31df2222c0068a870a8a15cc7934293896e0ff212ec5bf081d090e423928c819b006c01984cb04860334046838b0ab6160443d8873118e21ac9198f210a2a2fbc244846c819b00cc00d84cb0486097414682930a6a12d40668421096a07cca5591291bf514d6747936d28060034a5240cd896a0334210d4ab23c5033625a808b0ab607cca5580cd0402) (ReplayFast.packedGroup 6 0x454114c5790201088e2bc848082ef4f140b6c57902331a9c00d411582ee045408c816d01ce03f40b68db50446156c1cf82291bc2071c16c94190f5207ac8a842298ab637fc16c94190f621e4c3d481c70642515435382291bda0a9cab6422985b2064c64e8c990086087c8d68f5f08ee46fc3e6874f0a89088e0b682e71c1905b60b680fd1b8e09146f082231bfe072c6ea95ef036e08a2111c55f044509166e38579067e08d62718dfe82db03f46e3816d03eb0b642789418835b03f4706416d81fa36d208cc11502ee04640738177022a05b47d6811882db05dc08a811902da07d417381ac83eb04640fa82e71b720464285951b1be2010c0bc92fe835b36e46f2926d1bb105b60bb8115023207d408c816d05ce36e46ec9041008206b20b6c083238a0dec0b6911b2c0507d617381df1c0504662bc83cf02323ef405081f4845307a427a91b7227e3d648c24149a2c218ac0a441f59b9615e4285913f0b4208d4701833f039637946ec81e9103a539a0f6c4f125fd077e1cf8db8823304640ef81190aba5404285913f0b421aa42c08875210635549d98dd08233254c08c41b186260b4c10f917b001a036a08cc1f11b4d04560bb811503623b5c08c41df85e6519c0d786a90a1244fc2d083ea83633ef408c850b227e168446286151689069e28483908233046407382e68233365c354855d0b0221d484180fd0af20f5c70e93b31d320cfc73d95bd29cd04560bb8579079e07b408a81190362039c11485091a1a190c9bd85c90b7e039c2ad91c5034e38c40bd81c30b56079c8f291371f160c0c1a98461043e0b4c8bd85d31209069e07395370c2a069c3488e5a834f14249bd85c5238a54dc8958d0d0c96193c02e86430b9216fc073855b0aea3e5c71e81b703d616ac0ba8f8b0966069a0d8d1e9007206b62848178834f0fd42264179a6f616fc3d78f7d0f5221ac0e38575238a15e41e7855b000e09148df8231276617f43398319063a0d641a981f5261211343e688fb0792409c4d84119822a07b407e811901ce399208cc11502ee03f46cd8d9d2b5a3c441758039038e47a487a88750f5e3df43f287a910d61ec43f9908b0ab6001c8df85f32766487c3a7874d0cde21c400984bb097208ec44b817901220a2c41f81f50942433a08ac17703da3eb40bb81ed048e56b42bc83cf023203f419085770d6e076c0d88e39218a38b402e85b72a6e452c45f93cb225614dc34f88d3022a167c320864f0b8e3e2c925836f20b60a8c0f041198ab603f419085770d6e14840ed81b1117e046472b93b31116225443587e9034e079c0fe81fb04623d8489685bf1c5a0bdc89541a78aee0c8445f86b703b614840718023002e01fc9e592470d421a7c46985370eb618ec89685fd238616fc0d641198aee0c8445f826b0d6e076c0d88521034e079c0fe81fb1e7a44b49f08be50c3e44ac88d80dd238604642cf816d0b7e38b40bd85aa834f0c8435b81db036214842bb80e3034e005c01285af23864f2c0ef426b86421adc0ed81b10a4215dc0d781c3039238b472b805d0b6e044c6bd93cb029a069c0c280b2848f05dc0f683210af20f3c8f48039038e1ebc3f290f510ea3df43d4886b01fa15dc2ad8aa92916487c00391bf0b4213d4353874f0e9a076c3e684bb097205e40f380e30046005c26984d70a6e14e4350875b0bfa16fc39088a7035a22146998896835b06b43a1826a82f3156c07e8f61042a085c11886030b5a05e423a86cf10fd069e19081db0aee038c011801709a6135c9e585370c4a187c83681ad2a96069c21e864f055509162ad87a921ea21ac43a952b08d908c62ad85fe83db07b40bb4229ab5a39220f6c57903da03ea050c5730a122dc435b863f014234ec20f41ed83da51fc11880fd1d4e091473981cb04523a72122c0fd1d4e00ec0bd8509227e16843ea4231a18a155407e8231229639ba118c579079e15cc02c850b0d6e18fc5b8841f279634ea0fcc1c303f211a20f6c579079e07b407e8555046209148a58eb0848b396475a8d0b277508c607e817b046210e473d423182f610e402c8cdd1cfe4f2c23d41ed8ab607b43a981c9046a13d420e42298a1208d20f6cb4f0aaa15e41e7822901fa07b41a983671afa070c1188f4705aa3b22118ce590a124d2c76641ed969e03f411480b50af20f3c11881ed1e8e35c476488c517ca074c08d4231969e03f411881ed969e07b2114cb4f0af20f3ca3381d301fa08a47668ec91a264f72114c0fd28ce06bc5a7822904630a1c74c4229969e519c0d781ed8a1244fc2d085f3088e222c3da848482ef05dc12281ed01ce08a20ccc011033108a66e281f186da4ef20f6c17701ce05dc1228247277a21d40f6901b10e61ed435489a329463a5a0f6c2f303da1aa416986c109c107b617993bd10e61ed443a90830aba07b40ec94a31cf23a140db9153072a4ee42fa41ed8aba1aa49de887b118e1a2c43e87e910ee1e8443987b510ea026c114838d066251fc0f881ed062a08c4757438d8aba1aa473c845922dd0a1e032929e848f039c12386a90aba0f5c143423180ca00ec0bd91a1012608c410d433180ca0e32143c2871d2d091e17981d7048e1aa42ae858105a621d480d88012aa6458c256957a848f0f5c0eb82f301fa1aa42ae867f016a3a1474f8057166e160429b887510fa026c3f482a7048e))))) (q (q (q (ReplayFast.packedGroup 6 0x4540b48e1c822b01b42928629056215742c0887b118e0c4c91540378aba160443a880101fa577470e91731c89009e0138579006e045407f403780da009c0a09479006e01b4286807d056241940ba81450c2a071c06b806d01160b64a0c87b10f5e1e4c3f28215043607cc0f78d0506e635e423993c2828301b4a3c814082d30b6406a4037806e01b4286807d024e022c15880f120ca0dd40ba814503e6138c72d8b3b0c4a187c0d781c3036e38c471e835523e6060a0a0c55b0d52160443d88c710ea420c03682b101e2050416293b32a8a1b04ab88303037a42ba0a2c07d0a1a465a0a0c06d0562143455f87c2804f01b42bc80eb004e006a08ac01b00da143489f88c500fa12f432590650b9e5562013c06d0a1a3434013807d0ca6192c260906481ab01b40299419038e4d02036c06d028a035417b80d5028a01b408a81410f8237120a0c0d500da04540a284db0d5e020c9e2887510e605044358e0902d216fc1254169900201b408a855b0462079c89b88230606582a0a0c55d02d24ef206ac55b00da045424580d5028a03f46da814501fa327464c806d022a1abc0bc8407278a21d480d806d022a1abc858874f028105e607e814500da04543578dff0f66088a0b4c87510f6406c40088c702f103560a280d502d2369c03687c1022906a62848a8682f301b408a86af282206020b4c55b00da04548d193ae82831d340a040d58a1203520a0c8012036156c03681150d5e0b34a5788230c2a004c25d84b909364ae4160883b036e0c1cae040d59f5a05140a08db90ab63434317806d022a1abc9e2887b10e6231c43580d5215d05160a281ac8287050c5ee4145828a01b408a8333045105160a2816900da045407e8179066615e411081a8828b05a4036811501fa05e41998579028a06a62408f3482f305e428a8bef246605a403681150ab64d0c439886b10f6231c43a8801203608b432180fd0d5e06049bd85bf1b4601b408a83331de63a6c2ff846d1e5a079c59b81d7295a14dc0d441798a2a2fbc317923302d2156c03681150d5e4f1443d887310d60354463881300da045435790af07b505a6290916b028205e4462861502d106060c094ae844308b403681150d5e4f1443a887b20362004463855d01fa01b408a86af275e060618590b1257252843a78221030105a603681150d5e05a407e806d022a3c4416687c2844701b408a86af268621d4841901b070505e60368179022906b60368b8502290606117863682f30ccc111414580da045435680fd02e63c220a1d09b17f1050628588c51a1a192c0a240d5860611b2036c3250f8206040a0831905e60c040bc84f7064a157c25a806d0d6e050c0f988230f9a45dc3db889911161f7c06a8b8f0c062ae47f6806306061d6c6ea95711bc2150402a829f054e18ec11583a6828700dc223406d8302050418c82f302f213dc27a83250abe0c0499484b51c1a07cc03681d710461f3497387b7111616fc06a8ab900c637642768055154101b61929329060207cc06881411bca0804a5a8401036e00240368dd90286392a0bcc3250abe0db42be4141864a157c180814101fa0cc49a1887510e643d4a278db504e643041924141864a0c0499481ad1b7205040bc4325860215e41928333011a4ca42408dca864b0c0418c8579079e0cc419280e701fa111c6e3432586620c64180932906490cc62ad830102f203f49448db4860313f41f983008547583443a429184e22eca0bcc319060204542bc83cf066215e41e7811506020c640bc819d0ab6011499882910f521aa415184f50ae610b2151cb911b9505e608a84b526621ea49a281150632011499890f510ea487c27a817883030c6418081150af20f3c0c080fd0546156c3a984b505ae1f348be88b310e619ec263921e8547111c6ff41df85ae2c6a0c0c18106320c041ac811483030c6418081150af20f3c07e818103be32446d8842b1bfd077e07e839f088e36d20c0c301022a12d415181811b62110c7974181860206040ef42a386320c042bc82a300c2380a151c1150af20c6418080d1054653ec0ef435981ce12d41ac94ab09c6380a1acd4ab1b950d4ea9988b2866312d407e94ab1b6a111c6dc431982da461c08a431582da10220e2c1c51d910c0608a84fd2a810bde07e8e0485cf500c0008b7685570bb46f442a39b4e01846dc4287801a44ba0a4c0590aaa15cc28481a7118a2dc40a440afa2fe02ba135c1e9247a44f212cc2e90f85091e01e803b1d79091617582ed1e0905de00893d8824f1c9c1804115822a049c6fa8177045219fc07e83e31bed05de08a81271bea091c6fd855d02ee376c35484c282ef03f46fb85550d524ef443a908320364ecc1468b371bce468c1ec4127822a049c122847f02ee03f412c8ee502da09aa0bbc0fd1c9e00e489390f510ea05da135d3c5294a21d400887d72a6109662bc83cf04b109160938115048a11fc07e816d278a21d4290916b2036231477e861507b1091608a812701fa3a4424a80fd02fe393a0cfc1b70c2d049e09392330489049e122819f022a3c842ae85790a2a4dec2df812703ce17fc44d887922424f12093cbef0c5e3c842ae8579226e0c0c89081270b01091e08a8be6848b067c08a8e8f00ca15e408c9402833f045412291c5016e15e41e7850b1a1a2f9c2aa88c5227e1894325819e848b) (q (ReplayFast.packedGroup 6 0xbfe0028d8c85ef001476c42e7800a375a151c0051c5d09ce0028ec484df001479b4259800a383a125c0051de108c60028eb2845f001473e4229800a3bda111c0051dbd08860028de283f3001477a41f1800a3b9a0f6c0051e7107160028ed48383001470541bd800a3c3a0d6c0051cc5068e0028f22830300146cc417d800a37e20b6c0051e1505a60028efe828700146f74127800a3aea091c0051c8d03f60028f12813f001472f409d800a394204dc00519a102560028e7081130014754406f800a3a22036c00519f501260028cf8808f00147524037800a3722019c0051c3d00c60028e92804f048c0a14007866600ca002c0311fca001430c8030800b0014018802700da15e40238037009203ac1c58006809301b40138e8f0ab60a94aaa8e6d008206fca3886a90681011e0028031004e01b42bc835d006e011c075838b2261011e01b806d00fa145c0938027000a0d742a680311d1e4bfc87a8875277a4eec7514037800a03f4013806d013e3a7a002c0310abe001401880d1017615e407f8031205a01b402382a5006e00c4940832d00da01f406880bb004e15e428b95552476101476940478062011c037804500920bac0b68b76809300c4023806d01fa0cb4024406f8af201b402380370062009c77d84df25fd011e018902d00da00dc03e803101fa157c013808b008e0ac4940851901124bfc3d490f50f6a21d49de857d0a0653f40f992212ace2194769800b00de18543fe91490fde05f414a408981fa026c35482e6808f00c405d80272b6d00de01880fd004e00dc78e8045062900de01b806d0a9a00c41528047033a13d40b493650f5243d43da887501120bbc0f98d53278a2e3c03186a70606447ca1f884d09460272044c0fd26ca01b43d787e503e6354c031906b223e05d410a91490389011e03682a5006203f42af80271b0a05a40f993250f260cb479a86b701120c0c296804705de2134251809d07bd022647a80890f51011e0f980fd01a202ec013806d0af2011c04a81a30f521ebc3da87e5244208540318175247505a616c8030806f00c401b82d9025713c49b24037806203f401381ed1e1100c6013806d006200dc0b6812b030205a42ad93c510ea0a8c8ad83a882d3060401b816d0062461c0b44181825601b401b816d0062009c0c0928101ca3a3c9098e94830304ac01b806d02da00c407280271d1e5314748412b8abe00dc0b6836d0b01026e013806d1e124a0478640499e023bf201bc06d01e200c62bc803715ee01b42bc80371712022c0188049265206b2024c06d00a20ac40f9804903e2026c94084352aaa05d47b98e30813701b429680fd00a20ccc2a682b1199a399435b956d095a0c6c18f927521724d1a024c1f300da014415881f10a5a060494084352aaa396c718817500920704ab38215247e18543f1800b00120b5c80d809b10020b0409584150cf5060607e84e31cad00c60368579006e2e2404580311c2a4c4c0d64031806201b415880370ab612d40f881810c3606f4940955517da38c20dec0fd03e6399435b82d310461f3444c88b30c0619ec3ad874b0eb900c60368579006e2e2404580311c2a386430d8259035b0ff41ba403180da00dc99480312502138c72d403189c600c20c0c06d081a4a047244037804e01b42ad803702da39349e280fd10f621cc72e88c72502146473090eb28da386a01bc02700da03ac70d803703e64a045848e6082670bd409941798b52073c265416980da039407e8027090d05061c281f8822b0b3471940d59c2e0b8c70c40898f6a3e0c4779362808f009c07e8f28806f1064013c579006e12040134037806e02ec0368579011203ac013804701aa045415282ef01421494a8d862924e6060486a85a1070203f491d84791cdd04560368027250201b4075803701aa0b640238407038e506407e87b10f52422c7438cf519e21e4c7ac8043043e0af416084770ab646fc438874d097600443a784b91076499c416943681ab07d401b404780da009c940803700da03ac07e8047073e3a62023c06d004e09bc01b855f01fa02ec03685790112014c16c82ff008e1a9c06a8d711e0a05a429282b100861ebc79d87e5038e0454aa740d5873e00da023c55f2bb900de013806d250201b42918027006e03c407582b104de03f470e8e4501aa38e408f821f05a638b49b081c3008e18540f98b910fc21fac44582151ad208f206ac55f00da06dca5a81e90826050201bc06d004e09bc03680f100da15e404480eb004e028401880fd09c63872018ce410062395a013c0fd02f2009c036803701d63c9406a80e51cc9035635782e501a905e607e895302f1060631490fc82f300dc013817900da03942ae806d01d6393c3568be310ea21ec80d8801118e13140c04179804e00dc116806d01d60394727842117c505a672b92ff1e0900de01b802701fa05a479287c11d4d05a607e8037004e05a40bc8e910aaa03f40369079216a12fc7434179a77a21d484193b30aba41cc2aa86a901fa01b483c90b50c2a1f0c162946702f2075c0f18f0482f30ffc16f8edc82d31aa42ae80fd006e009c0f88e9128ae387201bc037004e01b407e8ea702d203c4732416981fa009c036918d0b42149493981ed1e2100de354803682830854031835e822b125c25384af069d00de01b80f100d900de01380fd006e) (ReplayFast.packedGroup 6 0x19043b284e7249616fc88b407586660df429382a726c2185403c8527054e199c320856f119e14e49a693a924d20614925913300e9053e0e393210f521ed492b81c726421ea402284b5029d01ee06d838700420ccc1be807b02e3149c2b78605095a233c3c28787298214e43b294e3053e492c9d485b1087e0d5c9ac414f838e108c2b291ee80f70ccc1be85270ade02ec06882a700564f7ca1f861500ca01e62d081c723810196177839500b6096c112844b24d211f40c2924b2266128c4264021803601e406d802102da0cd418a402181b6067403c802100f6019427c81bd05d6354a010c0db033a13d403c8387056253f4012818b0042013cab395a70842183431681710b72179203cc0db070e09ac03c82bb062901e6068814f01a601e403d82ed00ca354a03dcebf038101e606882a7033a13d4a1f814f01a60114135866b06660f3c0c5906b0536018c03d807907320a640e88f5b03ce53dc8448bcf28450a6605d81f3074e3d6a135c0d10aca42aa0a7c2a701760bbc652802520d603ea0a6c1af0b42470206dc14f0856036c0a6842c829f036c0a683090681036e0a6826b01b603d414c40db829a09ac07a83f1029a0e1c13580f507be390c0f985690d7a15bc068814f2b6e087c07b8db300ca495c06d87b90606226c84743df829a09ac07a83df07e338dc07b8db302ef01942b4817723610f7e0a6838704d603d435e856f01a200ac14cce552766222c3da80f724ae36ca015c11300b607541ca907f28e60fac01585d907bd09ae0a6809f070e01542b483f102da03c4192806524ae1edc84188010532092c9d9826b2362539c0698175020a1684a0b429980aa074c9d9821f05a6034c16082f307da0a6406743f18ad20e1c06880f1064a495c5c887b711161f5c41193b30022034cac08b67049614dc1f541e381a6078c1718168878b0fc416b8b06829b4b140a6414f83aa480c2a4954b25ca081c8c183c502de053c23890be829b110c2158443089a05341848dae86ef168414942438c0a1e1a0a6c14d03e60c241c3818b0a5212d4719856925ce0fcc30285bf06ed05361c3814d096a15a418487cd29b60a320a6c1130316013c83f81d5029a16842b484b506121f341218e3e889b110c07b856918fe0ccc1be84b510461edc9dd935d2441110e221848101e207cc2b4833306fa12d441187b7258e111c0e0444386da15a425a843d904609760f985690f6e226496385ff04ba06b2211d0431bc10e1e21e8423060215a41c3806502fe38ac07a8bf31d8110f60ff8386887305d4ac2443385063de2212c0d101f1108e9628386883f15a48ab9256870f107c1c384231c0a374c21281371be910962b284b7084a14f46d9442581ea0c92211c423070e107c75f931f1ba9108e21284230857154c9af442388460e1c20f935d17e636ba211c425070e03d42118da8884b0e1c20f81c1299e0b9a1c3c41f084a10ac21c83870ade14a421e8ecf0866410221ec07118ce48dc7604439870e03cc216c3091c9910ae20f842501ee0e1e240831501e20c041c3809e884b107c212842b085a03dc2b78ebf1d8614a4a2784338f521ed443586b92a1a14e42b481f3165a3c62216d31f084910ae212841f08563afc0e2442b884a107c240819d09ea0e1c2d487c9285a18540de82a52acd109620f842501e603dc21583091c4d10ae07b842b0612393a212c425090110ae0e192bc884f12743a98432884b107c07882a3299e06b220fc4250856109c940841f1ba637ac17591670f5215cc2878a86883f10ac9408427084a3ae4216841f087237346e7932b289d10e620f95cd0872379a20fc615083d10b69408333080215cc213850f085910e62d48488885710ac213c42525020c940a1842702fa04644194427871a0e2c9dd44258a96109c21c9281084a13946fa442589ca10946e74439884e152c94084e502f9109e213842ba50210ac21a8db28857143c2158da9084b143c2b98424886b143c215c5532a19109e2a58480884b2a1ca664423896a53a4a66411b8a3a15bc2a886b50b2218fc08d44218dba46a220fc5110c7e1ad432f43a58d6a4c4429c856f0c7e0e94a13441da50203e20ddc2d9037510662d0851e821b12740864415a58e07e2206c56f0a2228d2204c52b20090b867e180c084db071c24e82e108de50643d887af10261f941364405836e071c1b340af851a078c3a981cf070a02bc33d43d780ca0f5a200c37d19290ffe01c8065228a3d6c3db81b321ea330476d42ab85a20aaa135c1b704d50ff60eb80d287eb3d5c06c43f3836e07a4adc94e683b71a9c00340b383b602ca13cd1c504f10fae0ea845a836315ac0d8420b8d56082a05cc1d301710f6e2118b048237141c1ed402f8bd64e8a014c029005d02e605c811a87c71adc20f43df8a6e16421ebc56b07ad0b0e16180d887b715b42778fd5002e4e9a1ebc3131ee245ca0abc6ab1f110016002815687a300141e840cb800a032a1d4c00521bd0e9e00288ba87230014a44438d800a32821c5c0051945034e00280d2870700147334375800a36821b9c00519f90db60028db686cf001471d435f800a36921aec00519fd0d6600286b086ab0014280434f800a13fa1a0c0051e3d0cc60028f26865b00146b34325800a381a18dc0051b0d0c660028d8a862b00147994307800a3a82180c0051da1))) (q (ReplayFast.packedGroup 6 0x12dc0d6814d0546148c00691fb14be3be40ba85bf0b42439c20b95588267053c0d58021026605dc1184133826603c40a781f3035606c40ff839083630084189856b07e9053e0a7813301e206ac0d881cb258a0b9a0e5cac9004106c60998b4f06660c040ff82e0835704cc05a80d100aa138c06981d905e6033c07885370362072c08981ab24924b941f6820703ce00842b58019043a0c4c16141cb804205dc11183d7044106c627180d3036204cc0e5802102ee092c010813302ee03c49628220836304cc27180d300aa076417980cf0a6e03441f54177850e00342b58177050d04ce1848133004203440f181d30226138c0f980d3036204040b4818b2835078e01080d1075215ac0f181f0850f15ac929878f00121f7cac04133829e0c2409941e383c600340bbc011236104ce0bb828703ae04ca143c16917a20d04010856b01a20ea48bb87bd1e3105de13980210ad6000406881c30266075c1d4832b043e0b4c499917a826707c4139802101a20ea490740218002008411481f5070604cc0a780f1169e0964962826e8267000419340218002008417b8109037240343ed87b90ad20a1c2984021800206dc01081f5070605dc12c8aab0be616849d9813301a5008600081f507060bb40108001063e0c9e1848330863f00040fa838301e24b1412c42ed800203f417b81b9021240343ec884b05da14bc13742ed80020bdc08481b9201a3d6444581f507060bb4571825885db45548cd4021a5a60082170c32501e20d0215dc2c505ae0ff4a3341e989f213320f1c1e9104613220e7c2e927c504c606981e30ea6073c1c2867b116e1f1409d8130855703047a9933e832b53ec0b6414d832a46f20a5c14b029a054214fc21f07f50a6632c801a84d70754aa592e51e56081c1e0845484cf47541b4959284bb04f407c425b8f6a0c4c78c4021804209ba122c175275108d628d90f083a307444c741e188d2414481141bb80c20e0a0d4c0eb00c209620d3c383024206b20c4c893111e0e740bf4183a0a6092a0bfc30b0d5640e440987931ece0d2c7b5861516f9054e0b9816c825702dc133411f8ace10da06dc7a10f8a4a82065c6ab20462b5ca924013859600e42b3920123ea004c8ef40a98ad207cc5c6925680e30ccc1a485210d6e44ac8964001804226dc06d80710042000405481f30ad22fa40dd82208153071c08981f30b6e2fa41cf80d303aa51cc82d814302ea0bac170400180e2036c05d80a9080a008404581f3023a13148c6812b01961ea43f0888b224e085410b85f500020f543a7815281971ed4ac484148153008403891bd0a6e16dc81a85230316036c02e80d10226047c0c1815101a606bc0548fa900c648840c487b680e3036c0658021038e2fa4173904100e21ea42b981a88197036c0e3812b00e301c4065412b8042014c291918d0b42134c29995e1081d032e0e29041246e0efc3d4407183e602ec0388ff9246e032a06dc02101b64b4c095417183960402095c0db01a203ec095840506ce047404581f30ad2008426290430826392c12e888b042e1f5ca7385f507aa4ed4380800902a71f3c52f412b8db6026c01085b700ba044c095836d24ae58443db85bf210600bc9d980d31f2e0754a39905b02a6048c0ba8397007a465437984f50c3e135a095c021023e034c9d9908304b9036e06d812b004205fc284913f0b4205c492b87b7210607fca73823082ff07fc20f84b7038905c6045802101a20cfc0a7c4e301a504ae0ff82a281b7008406d85730a122dc4940836d071a0b9c05a80590aaa44fc46281c3034e16842da85f3214a222c7ac8be50721036e01080d101b60db417381c1064e034c19f91f10441036e06d80f10901036e0d684b704d610f203dc615091101d616c87cd06c5008606d8be901b601d403d80210ae60e1c08e83250a1e07cc0e3918d1a4e2a1c3f0888b042e08542fa83d50e021f3a03dc07501b601ec06888da80f701ec010838706660df435e85730a1e2dc4a13863f234e0f8c011801708ba0c7c69d906f217e4c4420685d30cbe1c4c0a8407b8042145401084810ae62dc4199837d277501d6940802080cb115c1f740218d660082012c185031a492c89991648043019406d80bb01a203e406d80bb004201d403d81e101a201941c3818b009e149c302807927523fbc1b28029004a052c83588a9240901ee03280db0176034407c838701b6008403280750ade02ec068818b0c0a233c03c93a90a6e16c42dc85cb080605bca4a8bcf0f0d01d6032802101b602ec1c380d100ea0ee437885cb00f3181407c818b222d01d603280210a4e036c05d838701a201d43028fef01f24e3c027818b0b420d94012906b24460a8203ac0bb01a203e4293856f009e062c30288cf26aa4ea47f7853706ca16842d880250b9641ac0b7954b285a4cc43d4807926fa3b72032c02101b602ec1c3833300ea03dc095856500f6019403c87a9190e506203dc17f08010196010856f070e0344032802b02e10196010807501a2116406d838701ee04ac05d807b231a1684032412b97d2381203dc565258e1edc87a92ff07fe37aa032c527054e50fc03240758042036c1c380f700f604ac03a8113029d04ae199837d033a08d427c8245025508d615593650f5208d403cc8530f6a15bc4678539269a18142b280711eba0c0c34f86a10c5e) (q (ReplayFast.packedGroup 6 0x2740958122830f05a47b380fc8257183c1c140f1838e070c15140b181c21a92053c03509261c8c078804d159e442c026803501d6148c8cd82fb206a124c0788077176e3ea40c78fb50406006c3b4877128a610440694035809a01dc029852309a614cc071903501e22b3c05b80a7016243bc01a8029030e192c27740b18e4e0ebc1dd827d0256343401440a7809a01dc02980eb0a46134c29980e3233640d40788acf01620f0c1d783bb04e204ac7d4801b1f6a01340758b2305f6177c3bd8775014e0f6c23580d2814f07940ee81a1014d02c6026807700a603ac058852309a614cc071919b05f640d40858329295a0eb40c386250cb253f42ef83a10eea001423181e4830f0134075801a8163148c026807700a602c47a7832317fa03c456786b3287e0eca058c04d00ee3d3c191857717fa03c456780530162134c26b853905660f1c32c934c81e301340758077206a061c14c8bb6814f0becad0404d8002029c0788033042a01340e6916b0a0a0c1c04a8481159202220e6c001014e01bc0e680010a5a03c401981c1014e00c40f0c2df0c1d013606980010ea6029c018849d05c608540788033009a14b40f1818b053607842d08151070220e20f0c001014e078401841e38002029c07880330062078c0f0c1e10399078e2d0919b03c5085600082150112029c24042158002085418380a700620ab4037852d01e200cc0e082df06a63d9a10ac0010a5a03c401980a7053223120e6c481011103c67b480a78442000405387b1039a03c40608032814f0004053806f054a03c40198221042a088cad6830684471854af8819c8443000407882d900650856000903901e200cc33d8215012a073481e92450ea60c1c06980010d4e029c03782a52ada0c0c1778793057a08743148d24842b00043c99039014e01bc15280f100660b6410a80d305de4f7c6528615043a19dc15e86a7060655b210ac001207203c401982d90ea6268c33d80010d4e029c03782a52aed073600080f1038e00ca053c1cd0f26029a0e6c00101e200cc3d892fe814f00043f9903901e200cc0e683070c36010c1758215014e034a10ac00101e200cc0e683070c360bac9228095038e56740c5804301861ea47ac804f0b425384117829f000203c40198205838e49fa0e6c00101e200cc02182eb038e030c3d78f7d039a07be9d980d2839b0004078803305d6010c0e380c30f5e1f943d887930fe640e419983730092022c15881cd011212b4af3821f057a458c30a8311061e0fb4ad5867b047a1d2c1c083cd08ca0a5415787f711423eec0f78216839b0004940804701e2509401940a7843e029a0e0c0010c2a186c46283068373034c000875302f20c1c10288c4835354cc17b4003a24e000c02192670445050e03081ec8213000401b8109064a02340a1836d033a011416c84f50352071c9e780c3057e07020a1c001006e0424a048324821308541738143044207340e0810902fa0b341738221021204640dc8103072201647ac8509279904260008109006e039c1b680412691073625b85611b3d050e0008037039a0db42aa80e7057605f408c8b8301a62cdc0a18231038212dc2b0843709020962118c001006e07341b680e702fa3eb45f781ff04b10736000821505ce00dc05d81cd20821ea43d7886b1f4e3df40e080830aea10bc2df8103276617d40d480d30e960c8435d80e303ce1d743ad8600842b000410a823106da071c01b81a9073e034c12d8fad0381096e1c584b70ac247bc298800300861f6c933814306f60882118c00101ce00da10ac5b702fa046410a836d0aaa136472c861507ee070210ac17d0b6e017417281c7042a135c2848a9f038108560e3861502fa0b9408c903a83ff18bc10540d1807603420fccfa703f107d6000809521f208ba0f9c3250602428c12541e3800202542d4830683a700047d387cd096a3a7a0e5c2e5055504de3a58ab081b3149c06c41178c36045c946412d877a0f0413340a983224e641d7959280431afc3c24001804202a407a8000824b12d4ae140d98d7e199a068c17b02590006092856b0002008406881f30c0a072c06c87bd0f1e276c09b897283970c4c0924137891e4b041974125839604940008021015204dc0798dfa826f07fc0e581250002008476392c523763c82092d1ab000200840548553024a04dcac38e0c8397008407a80a8824b02a407980208153008405481250a3e1684068814f237603dc0fa81cb1c4e532472741cb80421afc05481250a3e16840688001029e46ec30281f503a6072a092c0210c0a02a407b8125000207d47308e4d0d7e074e35581f314de127a0e5ce65299238c2099c2ad07350496054802101ee00040fa81250612394a092c1f30ad212d401081f501a20494a7492e7111616fc55c80791c4d02a621280210d86074c09981f5258a138c05481cb1ca9074e0fa842500421b0c0998db3096a00046dc856b29d207cc411888b11324ecc3018db103971d6c25695fa83630ec41de8085088906ae0438643083505de7bc81e8826704cc00081f51b7207d40008021237607fc718414f8aa2181469086c504b904ce01081f304b61f844458133038617cc21c8214826700842a891bb03ea36a492b87b725b2561c7164021804204cc06880fa804300840f9856b029e1e3c3de9228829f07d409984b5013e) (ReplayFast.packedGroup 6 0x13c04480670212039499d838280cf02242d481c30be6225484591e92a2e0e0a027c007009e2e24084940b2089013e03684470901004e17b8b89011a0b9c91981c509f20674a8b82a2800f004c2d0800702da01a404f804f017e019c5b38b3703e503269499112815b2084166817e80cf019c18a84b700d2027c00985a1000e05b406a826f009e032429b82ff1a6a0bb40c185b90b620374125926f0159037602b80b7022649247cb80dd1315019e034809f00261684003816d01aa013c0a980c90a6e14cc02b82ed016e0bfc69a818300ce539c12581132492277c9a9406785da020c137888b10d6019c2df85cf24ee41fc125418382a60d04003816d00d2027c02780bf064a0bd4009830102f6070c1668aa50bb22c420a9c0690306027a034c2d900d1035617680d501ce120206ac0130b42027c058c2d90541013e17680d305ae013c07380b0809f004c04f80d305ae013a003c1bf01aa0d041168119000e1acc13780bf02a60c9206ac1bf06820b1c06a41bf8026060c04f82d1009d060e07382ec820f3dfc06140d5813e01a6009804f8b420a82009c0d50602004c034803506820c940bd830501a5004e00980690681004e01a832501aa0c040bd8013013e0bb419982cd020e092c0eb81c30306013c55285d30bba2c3c9bd8b0b062a13742408b1504de0c2c58192a904fa43b40c8404f86660bd40b6811902e6013a0c1c0d50602070c009809f020e092c0eb8035059a0c94199817b16222abc17a8f77174e05b2083c035218a0c9206ac013013e01a41a0810701a6060c16680d48307076401a832505060a240b682f5072a0e2206ac06901aa092c0f58341036e0464240826f0ace454497d830b0681041e1a080d50306013a06ac013013e2b0c0ba8035064a0d0408c830501a651cc0a9804e80d30bb40738013013d013e240826e8027004c137804f0901004e0278341006a004c192406789e613b4328801a809f02ec1768061006a0c9413782d920e2019c3d887a90f5e0c043c98f7d00d207bc176832128e605b410f82c107da1adcaec8549228e013a034c26f0d6e09bc01a832505b241c43d482ed064201a42a0863f009d01a6176826f006a0c9416c90710f5215dc1908069092634d41768fa704060c541d883c100fe1112034c2ed226e013a033c035064a05ec01a832520e2019c3d78f7d066601a410f816d01aa07ba034c26f006a0c9487b84f5007241c43d687a101261ebc3f287b10f260bb415e82c108ee01a43c684b7279e0c52034c269037e0c6418d810706460f4c10d406784de41c43d787e50f5a1f143d8879305da0c8419983190636002c031800900d2019c7a781e702f606fc10987dd07960ca415e40d581aa0d0405d82ed00c20ae413740d5806a02ec19981028003000406a432980024f6a193c00107b904e6000813884eb000413a41b5800206d2191c00110110c7e0008d04862f000470843138002372a188c00106b90c3e0008316861300046e04307800233b2176c001060d0b8e0008cea85c3000466c42cb800239a2164c0011cd50b0e0008ea6857f000474e42bb8002384a159c0011cfd0ac60008e74855f00046de422f800208ba155c0011c310a960008e1c853f0004737429b80023a0214cc0011b850a560008e84851f00047414287800236fa140c0011c4109b60008da684cf000470b425d800232ba12dc0011c3509660008e6c84930004739409580020252119c0011d29022600080888463000474c422380023a5a110c0011d4508760008dc4842b0004747421180023a42037c00100dd08160008e1483cb000474541e380023a1a0e6c0011a0d01b6000806c832b0004674404980020122023c001008d063e0008cde806f000401b4033800200ca0acc001195504ae0008d02806300040184035809a04ac01a404f9f4e0c5201ac0bf006a05640ca804f013e42f41c1404f82b200d405f804d032a0b1c10f80770086071c8f0828104de1ec43d487af0fe63d647be818f04521e8c17b804f031653f41418239070208140a8418f806a02fc0268159032a071c8f0821f04de0a043d78f7d00861ec43f982c700ee063c205818b29fa49f49c34195809a03ac1a0809d0662071c02282d1239d056602680eb017e00d40ac8341013a53ec1984159817e00d40ac80d3032a07340d080bf006a027c091947315920a8a0e6c195006a02fc0ac80d3039a048c1b3840500a202fc01a809f0ace2b248bb82a30fbe0e540c591eb24cd07360ca81a1859634f43d887a90f26095c7b54195806a02fc0ac80d3009a03ac13780fd070634f43d78f7d032a08a43d1824905ed065601a826f28e6063e55c82f682b3013404580770592063c1af837504de03f41c1849d039234f402287a90f5e3d643f28f7d2a7608a41508ab9043642ec2d382f702ea05640f3840b02263efc1138399042210c20c7c18f0ace08cc12594fb06cd063e18582c9009a01dc0c78051032a027c296826c832b159c185804d00ee12d4564953322f61ea410e8d3d08160a8a0c7c1950245061e026812b81d6120205fc0e5009902c608c8b82814f0b3404e4035a972014c01a80a7233640d429184d30a6614e402680eb16460bec30a80b1025602fc71a8186817f0134075808b008602fc3d890390f2652ec1988d7907b246b433d82690d0a0a3c60c412b9646)))) (q (q (ReplayFast.packedGroup 6 0x149c01980630c2a186c462821c80c701440f0801181ea018c0e18051002208542d492af0a5d004601980f50612018c0e1851d227e16842f9888b111e00443e280d080c703d416580f500a246ec10a80630cda0a32031c05101ea46ec10a861b096a159c02a8033061200f40ec89f7058a087ca9991770fd6211cad588050a6a023c3ca4057a766222c44780110f8a56ca028c05100ae018c019805100fa02142a980f5042a0ac425a803f010e2d9c165817b0b524eac064408781ea0144042821500c60ac40db94690519018e028806301ea021410a8553166e0a343a980f50aa62cdc14681c90249018e028805781ea0a6a028c6ab00c6021c02894eb051d014635583330aa619fc02b80cb06560b341858051035e070c4fb82c9119e14fc05c408780c609d435583330cfe0cac166830b00a3014435f80c717c1018e04382f5066619fc03140878d560ccc0428553006619fc2938295050e0cac18586bf184613e4ac381e2810b02143558527118a1854a5788b31f06095c16d408581ea3f6c14d407d81ea0c22031c32b0d7e05aa028c6bf165100ce079804c805701ac1d1400180020c5c01582a5015200cc7ed94cf04b50006028826d0056000405480330a521afc099405180a2096c01582a500020a0401f84f9021e158c25b803310463e9c42a884727d21afc126402b815200cc0158fdb04b500ae04280a9005609b403e906b25620c5a015c0010502018c2b385bf096a0214019856d0152022c07c92b129a61b0c18b82bb0056574415540638066511c136803f0a2215b42768063010a18142ef85e70b4205d40aa4085806615b427a811f09da13ac04280870066181431784f5000202a40ac825d0d7e177c09682a71f1600843c3846123aa1d8cab68f8c825b0004140820b04cd047e2e285c9023e00cc0d584f5000202a40ac825d006603e415386c30c0a559c7c591d50c4e18843ff411f89ea00cc2b68001050203dc9f281ff04cd00060198605000101460198fdb01510006019800104b6154480280330002146c12d4001800209b401984090a721ad429592810ade53640288cb10eca0082028c033015214ec29582ad00a2056412e945924ea097a000c11f000200ca08fc08b006613d427c82a5200a14e423d80f8821f149c01940018a4e0002078c6ed021d02a60ad80f902b600cc08f825b2376146c07886c3028a181409680a92752517488b415b8066056c07b826682b705141408033023e096c28d8551206e18540f08204828b00cc08f89b704b5047e08f8033028a03c415284b7040a13e42b08240828b03dc136411f8066081430d804b01e20a945f68317023e213c94681e90b4209b40c593a8823f52ec13340f180661afc102811f04b603c430d851104da00f42b6815904ba18140d581b101f23e2c3c3874b02b6538a08fc03301e203e436180330aa215b4283947481e3081407880330a2615b49f2863f05020c5c07b813d04ce096c2d4815681e300cc07b82672376096c25a85130ada4f94102863f023e0a02000c0330d724014629804125620c5c00080f704da0ccc33f815904ba4d2c1ac82a5119601ac4708c55263a08241d140018a6e00cc0208267000203c40e481b705560aec1f58293040903c62d085a9062e4e3c07c40018aa6099c29b80f1055600049d9949d1126079c0f588370576109c1f68a4c81e3154c2c3858904ce03e4020840701e22d74355828125020a9408395af0be9041e5af8b5d0e9619cc337905909062c445f68bbb16b62cca078c5530b0e162413380f9008203c43a581070227101c3c38c6908a6113c6078c3d05be3f12083c267096a19bc3558bed05020c5c94081d5054a0aec2b094d30b7e01e2078c4b50bea224c445903921621aac140928125c60a92072c041264216242c380f125be0392078c04126421ebc7be85f30aa603e42c385a1271d039699087af1efa1f9416582e5054201de2fa85a100a71d2c9d4817521b501062a8855304b6071c02085510aa6096c2c4858700a61d2c3a9822300ee03dc10a93a90b4200d203bd54701f1014e02085510aa6096c2c2858700a608748f487af1efa43cc2fc405381ee085417280c10f5e3df4ac285f8808315442a9825b038e014c8df8039008208740c5825880a715442a9825b0b0e16241cf8223038e05d43a58787092e12b410d82150fc60b948ed403585ca0a82001c109009a0394001816d021200d42d0804d01d62e2459180070b6e03c41e88106800705b40918109006a060400385b7022603c429180530db60134075809d01360e0c00185a100ee076c16f85f3279a224c81c88131ece185481b853304a22edc0a28fa70359060608983830ace05b40918109009a03ac96e809c8007000c1b3840502260e0c08480350b4217cc932888b002300449374003880a05b408480350b4217cc44588951eb2422c001416d82da042401a817f8b4202c20b6c109009a03ac04e8113070600d42d080771712029c00385b7054603c42f986ab061601444498189102605d414b834a82a747cc12a4113830e042206ed1c5030103568b5800680cf010ca0f4013800e004c56480f10cfe0a8c99081a90f51004e00380670026025205fd2330389019e0038067017e01340239299021102fe5c4808d02124a6405f80e7035902fe2d4806989d247a2033c0070b52) (q (ReplayFast.packedGroup 6 0x16c1ca815502ae1ea4a0f91bb0249055e0a28107009601140848035023e3d647d392951bee0414999847d021e05d4ae441559a7a1ea43d78f590fca32ea022c045021e04242b88132825b40e47b394831be10116022804b05b23ff427a92450c2a042401a93a911aa18149cc81670bbd011602284b5025a012a022c04b008a12d40e38dd90ace47ba096c0750ac248cc6ea404b823e012c6d481090ae218140aa812d1b722b24868810e825b042430280350d7226dc0968c5882ab047c0258da9028a36bc08486ab1b7226dc919810f299e36d2025c11f028a36bc1668c7b18fe04242b880352376043c25a804b010602046da85610c0a233c35f93a90a72492c469848308a236e2025c11f021246ec08784b5028a36bc293804b1b721aac2b3820b25a218bc35f93a08097047c08491bb021e012c6d6852718f631fc01a86b5053a54349d4853911a6492a025c11f096a05146d78109009642f4a638db91042509c2b08db4827f154428e805d09a504ce6f981088163146c08440ad898a047c701813f1b7100d608f8109006a043c0bf80ad237636a2056c11f02fe02c46dc85a1026604240008035021e070c2f988931116231c435851b015a576c6da40ad8ace1b8c236862f06063ffa01ac0b10266168408f80ad006a36e2056c0ad0b424a9a056c0ad023e071c0e18da8815b159c2d0813302ae12d408f81c7039236b46d8805b072a02b2099c0b10b42051408f8daf1bf604cc08781c702a904ce0a2811f1b5e04cc99d8dce8267051409941558ace12d4022917724de4cbc8458847018619d426740b18b4202c40aa41598d72234c2b7934d0c0a01cc05280790f0a3e5c8834155823e0db40aa89b7021d05562d081550d4e047c25a836d000215c40a28daf18f631fc3029233119e36d429c85610526533c8be8dad1b521d2c335829d014a1df20aac11f02aa186c6d6811f00020a7433592331b6a15841b685270d6a12d42b881451b5e31ec63f86052a1a14e416687cd19e6533c406874b1b5202943c14155823e00049198db50ac212d40a292d11b5d05160a280ef021105160a28037023e13d428e8326828b05540a280370d8612b40ac811f000204940e380370b0e53b48df415982aa043c25a811f000200dc99887a92a1a49bc1894155823e00040e38145006e1b0c7ed828705d6010c06187af1efa17d43a5814b895a090a0a2c11f00020a640a28361050d051608f8001053200dc7ed813f824a074209dd24b029504de0e38f80826746ec0be411f826600dc2a9935f023d04ce0748108825b16a40874037809a00da092c0450072043a07fc291078d029e16c80a681f74c7430d88e510c20d3a028c0ff00a203ea08fc0110625041e00181071b5603a4157410780060abc08380ef1bb5044e2b0928a820f047c08781c726421ec440980450006149c30286bf05ca049408386150cd20a0c1a88497026e1e1a083c0030a4e181409282e50d7e071c99087b120720ccc7b387910cfa37946ee874b0226041a092c1c726421ea415786ab1bca4f3c7d38de0823f000c157811b8aa2585a087c325043a03a46d982d9023e046c0878e09064a32540e394191f021ea43a58fa71c0a181428784570f0d047e192821d1bfa03a41cf8db2821f0c9410e80e91b66043c0d08df482371afc192410f864a03bc10e40d18106509a052c6b511a61d8403cd24b22064ea2039c0730ade043c03c9209000101e6087811b05c601cc05d80d10de20ee42e580a506664bc403c82e0823702ec08780a5066646ec17080f9022f106499d410f80e6149c05283330dbe1bc41dc92330b9603a407686052a1a26dc29b85df0bce16842de813f28f6043c08b81f70541045e039923301d203b44db85270c0a1bc41dc85cb0bbe1684a8685370dbe16f42f3813f28f6043c022837f05f1043e6658c7b198e0dfc01f84f9256d03362b091ee80e701cc052c34905520df407782e280e718141da86eb0ece0294039857101d2149c2c88551019a02941bc86ab021e331c2b380cb187a4b747e28c68821f02940e38d75039503361da86eb0ece029466a8d911aea1232039c333076a0edc197812b0c0a1bac3b380a507560084066807302d50346302811b05c60df419983a4818f410416540b98c52017c8e540a99f4e078a047c273024e05cc17b4087954e3ddc57a407d816a02dc000405181d60132015c4f900550016008805100de00140698753039245ac09282ec803b034c1788d470a6e077c06994d1179e425c1e2822e800b0044028806f010e0bc403e806d06220e540ec82a727be55346528627031a06141128227003a0f1c2d884a30de6001439e846a810f0044019810080fb0044028806f22d6004404a8ac905d9018e94c804680a3004403e809500c60bb430d8051006200cc01b803d02f214bc069884f05e640e43f9879307b256ac9e186a70506093a03ec01100c60bb40288031006600dc036805500fa034c17981d9019e14cc29b8f7b09ea13e4023826b002201f4069805100620bcc0ec82d3045e06dc042c22f040207ac570407d8022018c1768033006e1d4c0e788b702760ba408b85a11166186c01e821f0be208f48cf822e80c71554008914b012a14840dc80110a4244fc2d08555229601440188b4f03e901463558033002205cc01b401180a20044355817300a2) (ReplayFast.packedGroup 6 0x449c785a1003a0a840004005803a000400c8527002246ec00281250d6a181400681c726421ebc3f28f7d00ee0c3200ec0190aa6149ca8680f30009003600c856f0d720032008c01d003201049af8010803b006400e80270062000407b8011038e14a4072950c803b00c400e808b000203e42ea92f1053d00c6008842b0031007600e80190a1e00442b78b7100624d2a00ec011083a004421a8018802300cc00e8019006a0964124856700224a240004035800a022c00c8529006a0c1c0ca8221042a070c008800105ca3e048b3860505421d3c3a687a90b4a49bc7d384bb14761a4c1aa4035800a006497880f3000100ce00c80f7000900760198019003a001409e82c3006a00440004035853e006408b8004806700644db8035006e00040198004806f00642d08fdb096e2b540f2926f0a8500d600c851f003a0012018c073003100764db801980a20134080801d0062011404a80490a6e4924299805503b200d417680b505e60074972806d062200dc1f582071e5601bc0b780191ef6446c27c8bb5008d00c600e8045012a076401a82ed080e01340028037045e06dc10081eb15d200c419986bb095a0bcc5758ae7010a19c433985f515de223c3b5884b15da2bc49798128809301540ec804d0156033a022c03505da01340028037009e018a01ac01d009a00dc19f8171045e431404a401d808a00d4176801d009a0014069806d29ba067c0238149045d0076022803505da017c06982d7003a06bc3a98037000200e4a0f87b10f521ebc81c8f7d0cf618547d385f70932011a022c0d305ae00740d7875300de01147c08000808b00dc01e80d3006a0bb49d98893111e1fcc3e28521038244fc16a85a1025e025201ac04d000a034c01884b500da0c449dd804702264eca00ec04d000a120401a82ed006e0134002806d0622034c9dd804709f2011400081c90ea62e84a9f806f012a0a9c00e4045809a558a01ac04d000a034c018806d014253740234031809a0402006c0410b21001601a80050002009c01c85670062450c17286ab20ba1ec43d4908b0e9e1d3481c88c71f4e49bc8bb86770d1612ec00684b90c2a011480f8049032a08d40c74045a2861ec43f982e52092012c8fb4031804e00d4002800123d200041c98031008a0142025c8d100cd01163d78f7d0f523e9c0258045029e4ecc118404b8f52159c0e986050d8a010469040458f523e9c8dd8045029e0a7a022c51b00021ea43d89039008a168459f90fb0c2a017c02582eb0cf619dc3a586a70295019e42e834e8097053c0544045a6760002018c031042a01143d48fa7042215b46f94045806246ec0634005800a00d601a8001004e01140258249027207640cf82be8097012c11081af011216a40bd83f90566075c15f80f5021a08ca025c0890a4e44fc2d092d31fb6091c0f2824902f61f5415981d702820afa022c0350002009c02280890a4e012c2a9817b049246ec35f86050442348416184f91695012e02581c9057d012e03382330112154c9fe81e5007a0a240254045806a000403382330112154c013807d057e4ff40f2803d05120114025c04b03860922025c0892376088430d82930bde306a022c0350002019c11980270096011203ec0350002019c119849d03920112033c0f50111012e025849d057d012e19980890aa64ff40f2803d0512012c124832b194e088480c80870c2a08fa025c0892376088430d8c4e808b00d400080890aa6009c022824901ea46ec1198221043200fc15f8b6703ca531c3f3821a808b00d400080890aa601f4013811d04320afc9fe81e501ea08cc14482df008a03140258605155d012e7bb8af907ce06441e0816502c2098c46a8bf5045501165528f7715e500d601a8027046600e404481cd0256011411085d505861b0c2b681ab0362071c8df874b1f16090a022c089063e035c8dd8249008a0b0c0358fdb03ca05ec82087b10f5a1e4c3d0815f2c020a1414581b4808b022405d814e806b0ccc46d4027804e047c0a280f8804f042401a8145023e012c16c8045004e071c03380c328e6075417d86051621019e0338107009605140848045004e071c05880ad05b203043d890390ae20a7433580d10ea619ec30a88d5119e14e40ac40d1806a042402281070096071c09f810f096a02c405680d100e9019e083804b021201140e382d901821ebc7be87b1006a4ecc6f48043298e019a083c04b028a04240228027038e0b6406087a90f6200d408f947303aa0bec4968f811622163c58b866f020e49bc6f880430259041e02581450212011401381c705b203043d4803528e63e0408f82fb03aa2c442c78b171f4e19bc2c587b1020e010ca5d4107a79e37b2061c145021201140258035051a53740e88df726660492013c045021246ec013804b038e02c405682d9021e049425a80c323de1ec43d487931eb20344850810681a304242b080d11bfd02c602582d9021215c4099810f024a473a056c045021200d40568067821e154402e80b109a5009e083804b038e011416c80b70212051408f81eb02aa0bec0338d3d026e1ec43d487af20021d2c3c98f590fca0414007819b042e0fb424b846308ce0e3c0a38237057a125c181833d0672009c2c78baa80cf05140f5804b0212379c03387a922a23e9c2b38df701a237ea0aac1070096071c0228109006a))) (q (q (ReplayFast.packedGroup 6 0x6341f2940d093a2b6a066c28905ba47a40219069002e131c03440c7819a033c06880cd019e000c02380c7035a54dcaeb861506e206f2068c08706290336066814d25a601c2067c0cf01a2031c01640d1819a4b4c06695d70006033c09180b509620e0a067d5d5000503360438006818f021c9698006814b0074467400d801a2c32000c0a50001023e006808e818b03fc00040c38dc60002060c42f0001029e00680a6817f003409840bd801a0462057c00d015d02ee0068114816f003408540b5801a120200dc00d0035007e00f8000816300340fb40ad801a0daa055c00d202502a600684028147003486440a1801a2c8a04fcbb300010276006828c81370034afc40959a1a0002048c29d000102369bd80008113475c0004087800200340464085a38a0002041d2330001020689b800080ff4f3c000407d8c8a0002002c00504c101de469800080eb00141294071801a040a037cf4f000101b606f800080cf0204000406380fe0002030c5770001017e006834080bb00341984055801a3932028c00d0659013e0028134809b0034139404b801a07c2024c00d05f9011e00681a2808b003415a404181da000201cc00d02d100de0fd8000806b03840004033801a394a018c00d1c9d00b6006809c804b03a400040238aea000200ec571000100660069084802f1ec47f887ac8027046c000401185f600360008011001a004c019822901d6009c0168039224e1ea491981f8801b0004006802d036603ac0138011007202f43d48f59002e07ac0cc8019003a48cc06681bc803b000401681b301d6009c01c80bd0f523d64a3e9349001e04140f591cd0f621fcc00882eb0062001c000805d0b6e15dc0758027005a0044199802f00721adc8a59537003a14e430a823d0702054401b80248033000401681b301d6009c01c80bd0f523d6400681eb033247340089233019a071200bc001001a03ac013802d036600e405e87a91eb21ec43c9832100220ccc01780bb002607ac8e6947d07da005c0038019032e3e9c06981c505de10bc28491370b920774498827908cd00660008011001a005c003805f01d6009c016803903d606cc05e87af0fca1ea47ac87b10f2616dc0cb80d3072a32ea00bc00101d6009c0168039269204140d980bd0f523d648e681eb0022005c00c80bf00010066000805b005a005c06e80eb004e00e405e87a91eb21ec43c98321066600bc35b82a7053a065c069839527be213430a84a302750036000802d036600cc0758027002200e405d8013017a1ec43d487931eb2008c003819d003207ac9a491cd28fa13d4007800d26f6172401880fd054e0b640cb82bd01a60c0c17793df226e22b4498836e80630004016819d01d6009c01c80bd0f5e1f943d887f306660bac30d959d047a1fbc3848091159a084a011c011005a02ec0188023096e00040758027005a06cc01c888123dd00c6002800101d6009c01681b3007200cc00880bd0f5e3df43d4886b1eb20d7c199802f017610bc28485bf0b9234340f59349239a041400685b700ba135c05188ad1f1600c2019c00100221d12017c073079d00b600080ef0d8200040738001006606b42b0801306ce03ac01384b7005a027c01f84f904823e9c5bc8d9f0246211c06982a3072a13341778850805b00cc0d6856100260d9c25b802d1b3e0a8a016c001006a004c019802f064215dc04d8333079e01740c68185005a00de00093cb11a500b60168000806b004c1b381eb006606b42b084b729860004075802700260d9c29085e50b4216dc85182a28067000491981ba805f069c00040238286000200cc00100c207b400bc00101d61754013401380020ccc00883cf0d8200740198577064200dc00c93bb006a06b400981e703fa3cf40008561096e0c84360833300220f3ca6e92e7178e034c2df875b095a55942a0877f0c761124831845f085200ba009c00100320044360801d06660f3c9dd81ad0ac212dc2bb8321006e22fc07180811f1601049d980d310e2201c00982a71e7a048c46985491c51004e00080e3002e008c008801d06660f3c1b7884d058a004c09140418022007419983cf277656bc0d64013843e38a4160853707da491c0d281d5002500de00083b1077a00da01ac00101d6009c8f487af1efa071c0198577064222fc00886c1003a006419983cf276617d4069874b095a1d743ad8765006a0ec401bc1fb176500d6000801101d6009c8f487af1efa4ecc06981c70bea1d3c01c830d0b421ea443587b10f26007419983cf27760c8433f81931e7a213416c80350ac206f49e1821f058211dca1b882d105e238440588cd0e520c3c1ac826917a500d600083210aee0ccc00883cf0bfa180c2df81e7005e038c03880170102004c92594e08067000401a81fb03ce004400c81bb0d82007419983cf01d6009c01b91e900661ea43d78bef0a2a190c4358f7d26f63e2c2df8030806f018400040358002004400c81bb0002004400c806100020044075802700721b0400e8333079e47a40e387b1237e263c3c9874b01a612b43c380330aea020c5f785150c8606c489b95ed26f60c0c18e85d327860f1c85c80fc8067004444081ed096e01d2018c1c70bea18043a594de803b000406e812104f60d7a00cc0e7000100460778000801b000403082f6800b02dc000c005003a000416c80190c0a) (ReplayFast.packedGroup 6 0xa000c0010005011e023800280c3036400140218042000a007c00f2b6d017e009924a80bb003c1ad405b802624f202cd3a90005015e46a800280ab004c0444053800a0862028d1170005013e052800280931ae40014043800a2fe2020c00f1c5500fe002821a8077003c72140398d7e000a01ac527000500b60078e5c8053003c73040238a1e000a00fc60500050076002800300d2168412290ce8033000c00981ab0a1e006425284ab0045005e001803f10aa216c42487a7099a10cc04b401380e6000a007c013000500160028003805a000a002c6bf0c0a003c013811d003e002c24e8005003a0cf400b802907c2010a00bc027003e002c3028497000a530401a800f031a0eb424e811d002e2b7c1f08b5b15a100d61d6849d001e0474107801707c200d45cc8b5b171500760078005031a181400e8add041e00ea00ec605092e1e1c0078027003e002c08e80490051001624b800f0082001401c8027003e002c302811d0039012624e8c69184a2d6c19b8c3d1782303a00ec01d178201246128337181d01261a1833d17b9007624e801d067a010e60e8b5b184d00766348b5b1879001630294c1004e007413880210a4e0114036803500090106013801f0016125c30294c10f0a00a424880168053009c00f800b0c0a00a201cc605056d005e00b8039068a00ee01a8b96807300d45bd4017801e01cc24b820f041a005c925806704ee013c57e834516b900a60148345067a2eb2014cc2506722f2a00fc605001e01cc24b850f0186007c2e2801b8f0a1e1c23087370102124c97b803900864b843ac400f892e1afc30280210f0e1cdc00d800f25ee54e4040401b804e125c01086050d7e1e1c2938073002600a4078843f0b2a179c00d91d5077a0eb4025401b8c0a149c014801301e2125c01086bf0f0e01cc21f85950bce5304013801d0eca006c9cc8b6900a2058c04f401b802600a407884970042181435f878700e610fc2cc8027000e029439b85270092002c29b801a8053009c00384970042029430286bf0f0e1cdc2938049001614dc9d485df271a059c01486ed2732006e06c8f4b0082003400d8449007501263ac8f8d059d006604685c50c0a01cc35f80192bd1010619d845f001a00ee01d8265068a09fa01dcbab17460cf45d2402f80de0c0c0068346805b001c0294025800e012200dc1af1add006631e809480130024722401795b22b741a28abc800f009405a8025010e001c2aa8003002e00640bd802f0d5602e4020401980320094001800d010e001c02a802d007a155402c80170962006c3cf87ed2b5618548e5401b810e001c2aa80590006024c04c806b09ea07b426a80950c96006a016c003002e03f401686ab061600ec1a5880f102220043d0911105b501560018017051203f401680550aaa016400180170386148426a913f0c2a16847b380db116d0156001802d007603f42aa8059002e13d426a913f0c2a16840e18f67116622dc7c187c508820b6a00cc025010e0352006c00d059a005a006c02505b20b340538013016212d400680a1004e002c00f800f0b7e00cc2b394d3159202ec00c80ac800b016c0028491018a044402a4051892209c4036803507d202ac028805b000a03140b08055814601d434c865e80a30fa4025816102ba01d432f404d8d560c2c166834c8097022c0c8404581160112000c0730001011e0398078808701f40324041818e023a01cc0850875008e011845480431814010403780c21a7a018c061269900be06382f6805b031c09340278082009a00cd4730b9e41fa005c01923d21ebc3f28f7d0016005a00cc017004a00c4035801509f200fc00c8097050600b44238176805b3e9c0184019802e0094018879d0ac24bbc00a4017810e005600b8015002602d200ac0170026000c0458037002a010c0098521018e013400180b9007200642d0802d2146012a016c013000600bc034802c805f004c063804d000605ec46281d70c2a02ba00ac0170026148402e80c7009a070c001817b0076014401788fd00aa2ab402c855522d6231489f924700721854312861f0b4202fc3aa8ab3156a087c3a7872911ca21841a7806b0ac63b2c0258153020a005201bc0130a420174063804d000600ec028802f006e015402c855522d6231489f924700721854312861f0b42173c05f80c1008e12dc03585631d96012c0a98105231d0156009800300a7022c03840378026000c04580370087155403840378026148402e80c7009a000c0bd803b017200e400c85a10b9e030402384b70ac60324025805700d2034c0eb802c8033004c063804d038644fc268802d0c2a0bac05e903c802f017c01280550082009c8f487af1efa1f94005c6bf0015003e288807e8017071ca4585f50b42181402940098032031c0128027051200f400b80c70026397430d82df006e38e40db800f0f3e580400580090476497c3f5400f85be004c72e861b051200f43eb87ed0476003c9334037802e087c06380131cba0074144861b119e14e429b86bf05be332c01e8d73047639943f887f31efa213c9d9928d1cae1684aa593a9006a00dc0c680b2802f005c01380198082031a00bc2890116010c16e822d018e047403991e9038e1ec43d687af002e41a43f987a11efa185427a9601001608e406680fb069e235435f885f0136006449e88190792)) (q (ReplayFast.packedGroup 4 0x140038009001a00b42b084b700020174020817b10461f8c01f4009801a00740028007005a12dc014856326a20074002800700520034013800a800b007c006800b002600d400491430f62204c017801500c6058c0b380050bbe0a0c2d0807b26c100560098049003e013c29c8077001a002c00491430f62204c017801505ca012c1f390590e9604da00ac031030a063402f80550c8200da004c01300920054003800d001238b40bd81c300362ae2004c013000e003400580011c8a00240ba837700b10006024804f0a7201dc018801f012219ac02f80470002014437480212186172c3aa80a8802712d400f800d001600e4003801d002608b40158e650d56032c634926f1cae3f144458c3d15720e5471640158ac2005a009c01d0072001c006800b002a35dc0098016802b00340058e65217a3912009c5631c91003600e800d000e005425a80850032020c04e95d1006500360068013010a00e400c801f004a303a009c6ab0d4e02140118083000e02540468643003a007c00c85c51cb6014ca4e817b03ce38c404080b7002500be00f805100b216842ca84890b961854031816f00ae0a0c002402b8ac200e400bc4f900d600d400b86630c5e018432f82830c2a00aa00dc8950fd200fa009c01300350016002802e804f00140264003804e) (ReplayFast.packedGroup 1 0xc0008005003a00e401a8007007600f4006800b0512003c004802d0ac2013c29c8077096e007c00891e71752010c30a83e5008a0f0402d4001803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45235 : (runProg 6 (evenMask 217) (s45235,get4 s45235 0) p45235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h47 h52 h54 h72 h80 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u46 (R u16 Z2439 16) 46) 47)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s45235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4464,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1496,Z5469,Z1496,Z1496⟩,⟨(R (R u47 (R Z2405 u45 45) 47) u48 48),Z6831,(R (R u47 (R Z2405 u45 45) 47) u48 48),(R (R u47 (R Z2405 u45 45) 47) u48 48)⟩⟩,⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,(R Z4684 u124 124),Z985,Z985⟩,⟨(R u91 Z1580 91),Z5958,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2811,Z7083,Z2811,Z2811⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4056,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R Z1147 u118 118),Z5086,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1840 u44 44),Z6161,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2952 57),Z7510,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4248,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),Z6534,(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4520,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1513,(R Z5535 u48 48),Z1513,Z1513⟩,⟨(R u116 Z2571 116),Z6899,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨(R u116 Z1025 116),Z4732,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1628 u64 64),Z5998,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2856,Z7129,Z2856,Z2856⟩⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,⟨Z1184,Z5104,Z1184,Z1184⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6203,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7650,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z650,Z4300,Z650,Z650⟩,⟨Z1357,Z5312,Z1357,Z1357⟩,⟨Z2117,Z6622,Z2117,Z2117⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,Z4572,Z910,Z910⟩,⟨Z1531,Z5661,Z1531,Z1531⟩,⟨(R u116 Z2627 116),Z6948,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3820,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4952,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6058,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7228,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z499,Z4154,Z499,Z499⟩,⟨Z1214,(R Z5135 u124 124),Z1214,Z1214⟩,⟨(R u101 Z1896 101),Z6361,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 Z683 16),Z4348,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1390 91),(R Z5370 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2188 47),Z6736,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3412⟩⟩,⟨⟨⟨Z87,Z3656,Z87,Z87⟩,⟨Z933,Z4628,Z933,Z933⟩,⟨Z1547,(R Z5814 u124 124),Z1547,Z1547⟩,⟨(R (R u116 Z2695 116) u124 124),Z6999,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u72 Z334 72),Z3860,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1109,Z5058,Z1109,Z1109⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨(R u121 Z2935 121),Z7332,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4192,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1239 72),(R Z5176 u48 48),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6461,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u128 Z3239 128)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4400,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1422 91),Z5427,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z6770,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z776 u111 111),Z4480,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1501,(R Z5478 u124 124),Z1501,Z1501⟩,⟨(R u57 Z2497 57),Z6846,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z139,Z3724,Z139,Z139⟩,⟨Z1001,Z4692,Z1001,Z1001⟩,⟨(R u91 Z1590 91),Z5976,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2826,Z7087,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z411 1),Z4068,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1151 21),Z5091,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1846 108),Z6170,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2956 57),Z7522,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z605,Z4264,Z605,Z605⟩,⟨Z1330,Z5237,Z1330,Z1330⟩,⟨(R u72 Z2053 72),Z6538,(R u72 Z2053 72),(R u72 Z2053 72)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z872 65),Z4532,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1517,Z5579,Z1517,Z1517⟩,⟨(R u116 Z2583 116),Z6906,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u72 Z180 72),Z3780,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1029,Z4908,Z1029,Z1029⟩,⟨Z1643,Z6029,Z1643,Z1643⟩,⟨(R u54 Z2862 54),Z7150,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z478,Z4128,Z478,Z478⟩,⟨(R Z1196 u85 85),Z5111,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z1862 108),Z6228,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7688,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z668,Z4312,Z668,Z668⟩,⟨(R u27 Z1377 27),(R Z5320 u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2135 46),Z6714,(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z918,Z4588,Z918,Z918⟩,⟨Z1535,(R Z5689 u48 48),Z1535,Z1535⟩,⟨Z2646,Z6957,Z2646,Z2646⟩⟩,⟨⟨(R u72 Z288 72),Z3825,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u21 Z1097 21),Z4962,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1727,Z6064,Z1727,Z1727⟩,⟨(R u57 Z2916 57),Z7239,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z504,(R Z4164 u48 48),Z504,Z504⟩,⟨Z1223,Z5146,Z1223,Z1223⟩,⟨(R u101 Z1901 101),Z6368,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3155⟩,⟨⟨(R u46 (R u16 Z687 16) 46),(R Z4360 u124 124),(R u46 (R u16 Z687 16) 46),(R u46 (R u16 Z687 16) 46)⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨(R u108 Z2205 108),Z6740,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z941 27),(R Z4650 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1551,(R (R Z5847 u48 48) u124 124),Z1551,Z1551⟩,⟨(R (R u116 Z2699 116) u124 124),Z7041,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u72 Z383 72),Z3864,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u54 Z1113 54),(R Z5066 u48 48),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1811,Z6129,Z1811,Z1811⟩,⟨(R u121 Z2940 121),Z7341,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4208,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1244 72),Z5181,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6485,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u16 Z726 16),Z4416,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1428 91),Z5437,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6795,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z789 16),Z4492,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1505,(R Z5492 u48 48),Z1505,Z1505⟩,⟨(R u121 Z2529 121),Z6884,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z161,Z3746,Z161,Z161⟩,⟨(R Z1011 u52 52),Z4708,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1597 91),Z5988,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2831,Z7109,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1163 21),(R Z5095 u48 48),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u116 Z1850 116),Z6190,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2980 121),Z7537,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4272,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1347,Z5279,Z1347,Z1347⟩,⟨Z2058,Z6562,Z2058,Z2058⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4548,Z894,Z894⟩,⟨Z1521,(R Z5591 u48 48),Z1521,Z1521⟩,⟨Z2606,Z6915,Z2606,Z2606⟩⟩,⟨⟨(R u72 Z186 72),Z3789,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u116 Z1034 116),Z4917,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1653 u80 80),Z6034,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7179,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z484,Z4134,Z484,Z484⟩,⟨(R Z1200 u85 85),Z5116,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),Z6254,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53)⟩,⟨(R u57 Z3106 57),Z7710,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4327,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1381 91),Z5340,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2147 108),Z6720,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z4604,Z924,Z924⟩,⟨Z1539,Z5707,Z1539,Z1539⟩,⟨(R u116 Z2679 116),Z6974,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z300,Z3833,Z300,Z300⟩,⟨(R u21 Z1101 21),(R Z4984 u48 48),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1759,Z6072,Z1759,Z1759⟩,⟨(R u57 Z2925 57),Z7249,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z509,Z4174,Z509,Z509⟩,⟨(R Z1227 u8 8),Z5159,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1932 101),Z6372,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u46 Z691 46),Z4376,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1398 27),Z5410,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2254 108),Z6753,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),(R Z4660 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1558 27),(R Z5869 u124 124),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u54 Z2766 54),Z7045,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R u72 Z391 72),Z3880,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1133,Z5072,Z1133,Z1133⟩,⟨Z1815,Z6133,Z1815,Z1815⟩,⟨(R u121 Z2944 121),Z7354,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4224,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5188,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1988 101),Z6500,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u16 Z732 16),Z4432,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u21 Z1455 21),Z5445,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48),Z6804,(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2350 u38 38) u45 45) 46) u48 48)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4506,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1509,(R Z5507 u124 124),Z1509,Z1509⟩,⟨(R u54 Z2558 54),Z6890,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R Z166 u8 8),Z3752,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1016,Z4720,Z1016,Z1016⟩,⟨(R u16 Z1614 16),Z5993,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2850,Z7119,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,(R Z5099 u124 124),Z1180,Z1180⟩,⟨(R u116 Z1854 116),Z6198,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2999,Z7635,Z2999,Z2999⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4288 u48 48),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1353,(R (R Z5295 u48 48) u124 124),Z1353,Z1353⟩,⟨(R u121 Z2100 121),Z6572,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3604,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,Z4560,Z904,Z904⟩,⟨Z1527,Z5606,Z1527,Z1527⟩,⟨(R Z2619 u52 52),Z6923,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3814,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1053 21),Z4928,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6046,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u128 Z2893 128),Z7205,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z489,Z4144,Z489,Z489⟩,⟨Z1206,Z5129,Z1206,Z1206⟩,⟨(R u101 Z1892 101),Z6264,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z3136 121),Z7774,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u46 Z678 46),Z4336,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1385 91),Z5352,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2159 108),Z6729,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z929,Z4616,Z929,Z929⟩,⟨Z1543,(R Z5798 u48 48),Z1543,Z1543⟩,⟨(R u116 Z2686 116),Z6984,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3841,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u54 (R u21 Z1105 21) 54),(R Z5005 u48 48),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1763,Z6102,Z1763,Z1763⟩,⟨(R u121 Z2931 121),Z7270,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4180 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1235 72),(R Z5172 u48 48),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z1959 37),Z6454,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z714,Z4392,Z714,Z714⟩,⟨(R u27 Z1402 27),Z5420,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2262 108),Z6762,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3692,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z4676,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1565 27),Z5953,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7058,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3884,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5077,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1822,Z6137,Z1822,Z1822⟩,⟨(R u57 Z2948 57),Z7501,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4232,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5193,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2011,Z6504,Z2011,Z2011⟩,(R u128 Z3306 128)⟩,⟨⟨(R u47 Z739 47),Z4448,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1476,(R Z5457 u48 48),Z1476,Z1476⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),Z6821,(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4468,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1498 u85 85),(R Z5474 u48 48),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u47 (R Z2406 u45 45) 47) u48 48),Z6837,(R (R u47 (R Z2406 u45 45) 47) u48 48),(R (R u47 (R Z2406 u45 45) 47) u48 48)⟩⟩,⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,Z4686,Z989,Z989⟩,⟨(R u91 Z1584 91),Z5962,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2813,Z7084,Z2813,Z2813⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4060,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1148,Z5088,Z1148,Z1148⟩,⟨(R (R Z1842 u44 44) u52 52),Z6162,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2953 57),Z7512,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z593,Z4256,Z593,Z593⟩,⟨Z1321,Z5218,Z1321,Z1321⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),Z6535,(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4524,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1514,Z5547,Z1514,Z1514⟩,⟨Z2577,Z6901,Z2577,Z2577⟩⟩,⟨⟨Z176,Z3773,Z176,Z176⟩,⟨Z1026,Z4905,Z1026,Z1026⟩,⟨Z1634,Z6000,Z1634,Z1634⟩,⟨Z2857,Z7135,Z2857,Z2857⟩⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,⟨Z1193,Z5107,Z1193,Z1193⟩,⟨(R u108 Z1859 108),Z6204,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7652,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z656,(R Z4303 u124 124),Z656,Z656⟩,⟨Z1358,Z5313,Z1358,Z1358⟩,⟨(R u46 Z2122 46),Z6623,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z911,Z4576,Z911,Z911⟩,⟨Z1532,Z5670,Z1532,Z1532⟩,⟨(R u116 Z2630 116),Z6949,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3822,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4957,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6060,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2904 116),Z7229,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,⟨Z1216,Z5136,Z1216,Z1216⟩,⟨(R u101 Z1897 101),Z6362,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u46 (R u16 Z684 16) 46),Z4352,(R u46 (R u16 Z684 16) 46),(R u46 (R u16 Z684 16) 46)⟩,⟨(R u91 Z1391 91),Z5371,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2194 u44 44),Z6737,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3658,Z88,Z88⟩,⟨Z934,Z4636,Z934,Z934⟩,⟨Z1548,Z5816,Z1548,Z1548⟩,⟨(R u116 Z2696 116),Z7001,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,⟨(R u54 Z1110 54),Z5059,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1788,Z6122,Z1788,Z1788⟩,⟨(R u121 Z2936 121),Z7333,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4196,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,(R Z5177 u48 48),Z1240,Z1240⟩,⟨(R u37 Z1970 37),Z6462,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z722 u110 110),Z4404,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6771,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u16 Z778 16),Z4484,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1502,Z5480,Z1502,Z1502⟩,⟨(R Z2511 u53 53),Z6848,(R Z2511 u53 53),(R Z2511 u53 53)⟩⟩,⟨⟨Z141,Z3742,Z141,Z141⟩,⟨Z1003,Z4696,Z1003,Z1003⟩,⟨(R u91 Z1591 91),Z5982,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2827 u53 53),Z7093,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨(R u1 Z417 1),Z4072,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1152 21),Z5092,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 Z1847 116),Z6172,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2977 121),Z7523,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4267,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1331,(R Z5240 u48 48),Z1331,Z1331⟩,⟨(R u72 Z2055 72),Z6539,(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z878 u85 85),Z4536,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1518,(R Z5584 u124 124),Z1518,Z1518⟩,⟨Z2587,Z6907,Z2587,Z2587⟩⟩,⟨⟨Z182,Z3784,Z182,Z182⟩,⟨(R u116 Z1030 116),Z4909,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1645 128),Z6030,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u54 Z2863 54),Z7176,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z480,Z4130,Z480,Z480⟩,⟨(R Z1197 u85 85),Z5113,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u116 Z1863 116),Z6238,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7689,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z669,Z4316,Z669,Z669⟩,⟨(R u91 Z1378 91),Z5323,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2136 46),Z6715,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,(R Z4596 u48 48),Z920,Z920⟩,⟨Z1536,Z5700,Z1536,Z1536⟩,⟨(R u116 Z2674 116),Z6971,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u72 Z289 72),Z3828,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u21 Z1098 21),Z4964,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1734 u38 38),Z6066,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2917 57),Z7240,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,⟨(R Z1224 u8 8),(R Z5150 u48 48),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1902 101),Z6369,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3158⟩,⟨⟨Z688,Z4364,Z688,Z688⟩,⟨(R u27 Z1395 27),(R Z5399 u48 48),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2222 u111 111),Z6746,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),(R Z4652 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1552,(R Z5849 u48 48),Z1552,Z1552⟩,⟨(R u101 Z2738 101),Z7042,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z385 72),Z3866,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u54 Z1114 54),Z5069,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1812,Z6130,Z1812,Z1812⟩,⟨(R u121 Z2941 121),Z7343,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4212,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1246 72),Z5182,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z1974 37),Z6486,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u47 (R u16 Z728 16) 47),Z4420,(R u47 (R u16 Z728 16) 47),(R u47 (R u16 Z728 16) 47)⟩,⟨(R Z1446 u124 124),Z5439,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u101 Z2320 101),Z6796,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4496,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1506,Z5495,Z1506,Z1506⟩,⟨Z2537,Z6885,Z2537,Z2537⟩⟩,⟨⟨(R Z162 u8 8),Z3747,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4710 u124 124),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u91 Z1598 91),Z5989,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2832 u53 53),Z7110,(R Z2832 u53 53),(R Z2832 u53 53)⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1164 21),Z5096,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1851,Z6192,Z1851,Z1851⟩,⟨(R u121 Z2981 121),Z7544,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4276,Z618,Z618⟩,⟨Z1349,Z5281,Z1349,Z1349⟩,⟨(R u57 Z2067 57),Z6564,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3598,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z4552,Z896,Z896⟩,⟨Z1524,Z5596,Z1524,Z1524⟩,⟨Z2613,Z6920,Z2613,Z2613⟩⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,⟨(R u116 Z1035 116),(R Z4918 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1659,Z6036,Z1659,Z1659⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7180,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z485,Z4135,Z485,Z485⟩,⟨Z1201,(R Z5120 u48 48),Z1201,Z1201⟩,⟨(R u101 Z1889 101),Z6257,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z3112 57),Z7733,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4328,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1382 91),Z5341,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2152,Z6721,Z2152,Z2152⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,Z4608,Z925,Z925⟩,⟨Z1540,(R Z5770 u48 48),Z1540,Z1540⟩,⟨(R u116 Z2680 116),Z6980,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3835,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u54 (R u21 Z1102 21) 54),(R Z4988 u124 124),(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1760,Z6093,Z1760,Z1760⟩,⟨(R u57 Z2926 57),Z7255,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z510,Z4175,Z510,Z510⟩,⟨(R u72 Z1230 72),(R Z5162 u124 124),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1935 101),Z6393,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨Z702,Z4380,Z702,Z702⟩,⟨(R u27 Z1399 27),(R Z5412 u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2256 108),Z6754,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z970 91),(R (R Z4664 u48 48) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1559 27),Z5871,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u54 Z2768 54),Z7051,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u72 Z392 72),Z3881,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1135,Z5073,Z1135,Z1135⟩,⟨Z1817,Z6134,Z1817,Z1817⟩,⟨(R u121 Z2945 121),Z7360,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z560,(R Z4227 u48 48),Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5189,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1996 101),Z6501,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u47 (R u16 Z733 16) 47),Z4436,(R u47 (R u16 Z733 16) 47),(R u47 (R u16 Z733 16) 47)⟩,⟨(R u21 Z1461 21),(R Z5447 u48 48),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R u46 (R (R Z2351 u38 38) u45 45) 46) u48 48),Z6818,(R (R u46 (R (R Z2351 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2351 u38 38) u45 45) 46) u48 48)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4508,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,⟨(R u54 Z2560 54),Z6891,(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨(R Z167 u8 8),Z3754,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1018,(R Z4724 u124 124),Z1018,Z1018⟩,⟨Z1617,Z5994,Z1617,Z1617⟩,⟨Z2853,Z7120,Z2853,Z2853⟩⟩,⟨⟨Z455,Z4104,Z455,Z455⟩,⟨Z1181,Z5100,Z1181,Z1181⟩,⟨(R u108 Z1855 108),Z6200,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7641,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4290,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1354,Z5301,Z1354,Z1354⟩,⟨(R u121 Z2102 121),Z6593,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,(R Z4563 u48 48),Z906,Z906⟩,⟨Z1528,(R Z5618 u48 48),Z1528,Z1528⟩,⟨(R u116 Z2621 116),Z6924,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4937,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6048,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u128 Z2894 128),Z7207,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z496,Z4148,Z496,Z496⟩,⟨Z1208,(R Z5131 u48 48),Z1208,Z1208⟩,⟨(R u101 Z1893 101),Z6285,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u46 Z680 46),Z4340,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1387 91),(R Z5360 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2163,Z6731,Z2163,Z2163⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,Z4620,Z930,Z930⟩,⟨Z1544,(R Z5811 u124 124),Z1544,Z1544⟩,⟨(R u116 Z2689 116),Z6990,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3854,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1106,(R Z5009 u124 124),Z1106,Z1106⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u121 Z2932 121),Z7310,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4182,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1236,(R Z5173 u48 48),Z1236,Z1236⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6456,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,Z3211⟩,⟨⟨(R Z718 u80 80),(R Z4395 u48 48),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1403 27),Z5422,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),Z6767,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z4678,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1566 27),Z5954,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7059,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3886,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5079,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1825,Z6138,Z1825,Z1825⟩,⟨(R u57 Z2949 57),Z7502,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4236,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5201 u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2032 u38 38) u48 48),Z6525,(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,(R u128 Z3310 128)⟩,⟨⟨Z761,Z4452,Z761,Z761⟩,⟨Z1483,Z5460,Z1483,Z1483⟩,⟨(R u47 Z2401 47),Z6827,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4472,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1499 u85 85),Z5476,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6839,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z992,Z4688,Z992,Z992⟩,⟨(R u91 Z1585 91),Z5966,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2815,Z7085,Z2815,Z2815⟩⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,⟨(R u21 Z1149 21),Z5089,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6163,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2954 57),Z7513,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4259,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1324,Z5225,Z1324,Z1324⟩,⟨(R u72 Z2050 72),Z6536,(R u72 Z2050 72),(R u72 Z2050 72)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z859 65),(R Z4528 u48 48),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1515,(R Z5568 u48 48),Z1515,Z1515⟩,⟨(R u116 Z2581 116),Z6903,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u72 Z178 72),Z3775,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1027,Z4906,Z1027,Z1027⟩,⟨(R u128 Z1636 128),Z6021,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2858,Z7137,Z2858,Z2858⟩⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,⟨Z1194,(R Z5108 u48 48),Z1194,Z1194⟩,⟨(R u116 Z1860 116),Z6225,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7658,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z665,(R Z4304 u124 124),Z665,Z665⟩,⟨(R u27 Z1371 27),Z5316,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 Z2124 46),Z6624,(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z913,(R Z4580 u124 124),Z913,Z913⟩,⟨Z1533,Z5676,Z1533,Z1533⟩,⟨Z2632,Z6950,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z285 72),Z3823,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1095,(R Z4959 u48 48),Z1095,Z1095⟩,⟨Z1712,Z6061,Z1712,Z1712⟩,⟨(R u128 Z2905 128),Z7230,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z501,Z4160,Z501,Z501⟩,⟨Z1219,(R Z5141 u48 48),Z1219,Z1219⟩,⟨(R u101 Z1898 101),Z6364,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u16 Z685 16),Z4355,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1392 91),Z5372,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2198 108),Z6738,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z935,(R Z4640 u124 124),Z935,Z935⟩,⟨Z1549,(R Z5839 u48 48),Z1549,Z1549⟩,⟨(R (R u116 Z2697 116) u124 124),Z7007,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z3862,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u54 Z1111 54),Z5060,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1789,Z6124,Z1789,Z1789⟩,⟨(R u121 Z2937 121),Z7334,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4200,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1241 72),Z5179,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z1971 37),Z6463,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3246 128)⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4408,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1425 91),Z5432,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6777,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z780 16),(R Z4488 u48 48),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1503,(R Z5488 u48 48),Z1503,Z1503⟩,⟨(R u121 Z2516 121),Z6854,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z149,Z3743,Z149,Z149⟩,⟨Z1006,(R Z4700 u124 124),Z1006,Z1006⟩,⟨(R u91 Z1592 91),Z5984,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2829 u53 53),Z7107,(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R u1 Z424 1),Z4076,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨Z1848,Z6178,Z1848,Z1848⟩,⟨(R u121 Z2978 121),Z7529,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4268,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1344,Z5241,Z1344,Z1344⟩,⟨(R u72 Z2056 72),Z6540,(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z4540,Z883,Z883⟩,⟨Z1519,Z5586,Z1519,Z1519⟩,⟨(R Z2592 u118 118),Z6908,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R u72 Z184 72),Z3786,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u116 Z1031 116),Z4911,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u128 Z1647 128),Z6031,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2869,Z7177,Z2869,Z2869⟩⟩,⟨⟨Z481,Z4131,Z481,Z481⟩,⟨(R Z1198 u85 85),Z5114,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6246,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7695,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z670,Z4320,Z670,Z670⟩,⟨(R u91 Z1379 91),(R Z5333 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2141 u44 44),Z6717,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z4598,Z921,Z921⟩,⟨Z1537,Z5703,Z1537,Z1537⟩,⟨(R u116 Z2676 116),Z6972,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,⟨(R u54 (R u21 Z1099 21) 54),(R Z4972 u48 48),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1735 u38 38),Z6068,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2923 57),Z7246,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z507,Z4168,Z507,Z507⟩,⟨(R Z1225 u8 8),Z5153,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1903 101),Z6370,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨(R u46 Z689 46),Z4368,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1396 27),(R (R Z5400 u48 48) u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2250 108),Z6750,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z954 27),(R Z4656 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1553,(R Z5866 u124 124),Z1553,Z1553⟩,⟨(R u101 Z2740 101),Z7043,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z386 72),Z3868,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u54 Z1115 54),(R Z5070 u124 124),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1813,Z6131,Z1813,Z1813⟩,⟨(R u121 Z2942 121),Z7345,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4216,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1247 72),Z5185,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z1985 101),Z6494,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u16 Z729 16),Z4424,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1447,Z5441,Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z6797,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3551,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4500,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1507,(R Z5503 u124 124),Z1507,Z1507⟩,⟨Z2541,Z6887,Z2541,Z2541⟩⟩,⟨⟨(R Z163 u8 8),Z3749,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1014 u52 52),(R Z4712 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1603,Z5990,Z1603,Z1603⟩,⟨Z2839,Z7116,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z441 65),Z4092,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6194,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2982 121),Z7633,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4280,Z621,Z621⟩,⟨Z1350,Z5283,Z1350,Z1350⟩,⟨(R u121 Z2093 121),Z6570,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z898,Z4554,Z898,Z898⟩,⟨Z1525,(R Z5601 u48 48),Z1525,Z1525⟩,⟨(R Z2616 u52 52),Z6921,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3811,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1036,Z4919,Z1036,Z1036⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6038,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2891 116),Z7186,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,⟨Z1202,Z5125,Z1202,Z1202⟩,⟨(R u101 Z1890 101),Z6258,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z3118 57),Z7739,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4332,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1383 91),(R Z5345 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2157 108),Z6722,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z4612 u124 124),Z927,Z927⟩,⟨Z1541,(R (R Z5771 u48 48) u124 124),Z1541,Z1541⟩,⟨(R u116 Z2683 116),Z6982,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3837,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1103 21),(R Z4995 u48 48),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1761,Z6094,Z1761,Z1761⟩,⟨(R u57 Z2929 57),Z7257,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z511,Z4176,Z511,Z511⟩,⟨Z1232,Z5163,Z1232,Z1232⟩,⟨(R u101 Z1938 101),Z6450,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z703,Z4384,Z703,Z703⟩,⟨(R u27 Z1400 27),Z5417,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2258 108),Z6755,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z971 91),(R Z4668 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1560 27),(R Z5872 u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u54 Z2771 54),Z7056,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u72 Z395 72),Z3882,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1138,Z5074,Z1138,Z1138⟩,⟨Z1818,Z6135,Z1818,Z1818⟩,⟨Z2946,Z7362,Z2946,Z2946⟩⟩,⟨⟨Z565,(R Z4228 u48 48),Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5190 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1997 101),Z6502,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u47 (R u16 Z734 16) 47),(R Z4444 u48 48),(R u47 (R u16 Z734 16) 47),(R u47 (R u16 Z734 16) 47)⟩,⟨(R u21 Z1467 21),Z5452,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48),Z6819,(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z4512,Z830,Z830⟩,⟨Z1511,(R Z5514 u48 48),Z1511,Z1511⟩,⟨(R Z2565 u52 52),Z6892,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u72 Z172 72),Z3756,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u116 Z1019 116),(R Z4728 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u16 Z1620 16),Z5995,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2854,Z7126,Z2854,Z2854⟩⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,⟨Z1182,Z5101,Z1182,Z1182⟩,⟨(R u116 Z1856 116),Z6201,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7643,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4292,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨(R u121 Z2106 121),Z6595,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R Z4564 u48 48),Z908,Z908⟩,⟨Z1529,(R Z5634 u48 48),Z1529,Z1529⟩,⟨(R u116 Z2623 116),Z6930,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3817,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R Z4945 u48 48),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6054,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2895,Z7213,Z2895,Z2895⟩⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,⟨Z1210,Z5132,Z1210,Z1210⟩,⟨(R u101 Z1894 101),Z6286,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u46 Z681 46),(R Z4344 u48 48),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1388 91),Z5361,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2168 u110 110),Z6732,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,(R Z4624 u48 48),Z931,Z931⟩,⟨Z1545,Z5812,Z1545,Z1545⟩,⟨(R u116 Z2692 116),Z6992,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 Z331 72),Z3858,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1107,(R Z5038 u48 48),Z1107,Z1107⟩,⟨Z1773,Z6108,Z1773,Z1773⟩,⟨(R u121 Z2933 121),Z7311,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4184,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1237 72),(R Z5174 u48 48),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u37 Z1961 37),Z6458,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u47 Z3225 47)⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4396 u48 48),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1404 27),(R Z5424 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2267 108),Z6768,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),Z4680,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1571 27),Z5955,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7060,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u72 Z402 72),Z4051,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5081 u48 48),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1831,Z6139,Z1831,Z1831⟩,⟨(R u57 Z2950 57),Z7503,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z577 16),Z4240,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5208,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z6528,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z764,Z4456,Z764,Z764⟩,⟨(R Z1494 u85 85),Z5462,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u47 (R Z2403 u45 45) 47) u48 48),Z6829,(R (R u47 (R Z2403 u45 45) 47) u48 48),(R (R u47 (R Z2403 u45 45) 47) u48 48)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z4476,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1500,Z5477,Z1500,Z1500⟩,⟨(R u57 Z2490 57),Z6840,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z4690,Z995,Z995⟩,⟨(R u91 Z1586 91),Z5974,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2824,Z7086,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1150 21),Z5090,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1845,Z6164,Z1845,Z1845⟩,⟨(R u57 Z2955 57),Z7514,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4260,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1329,Z5233,Z1329,Z1329⟩,⟨(R u72 Z2052 72),Z6537,(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z866 65),Z4530,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1516,(R (R Z5569 u48 48) u124 124),Z1516,Z1516⟩,⟨(R u116 Z2582 116),Z6905,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u72 Z179 72),Z3776,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u116 Z1028 116),Z4907,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1641 128),Z6022,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2859,Z7143,Z2859,Z2859⟩⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,⟨(R Z1195 u85 85),Z5109,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6227,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7665,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z666,Z4308,Z666,Z666⟩,⟨(R u27 Z1372 27),Z5318,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 Z2134 46),Z6713,(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z914,Z4584,Z914,Z914⟩,⟨Z1534,Z5678,Z1534,Z1534⟩,⟨Z2639,Z6951,Z2639,Z2639⟩⟩,⟨⟨(R u72 Z287 72),Z3824,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u21 Z1096 21),Z4960,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1726,Z6062,Z1726,Z1726⟩,⟨(R u57 Z2915 57),Z7236,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z502,(R Z4162 u48 48),Z502,Z502⟩,⟨(R Z1222 u8 8),Z5144,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1899 101),Z6366,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u46 (R u16 Z686 16) 46),Z4356,(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨(R u91 Z1393 91),(R Z5383 u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2200 108),Z6739,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z4648,Z936,Z936⟩,⟨Z1550,(R Z5841 u48 48),Z1550,Z1550⟩,⟨(R (R u116 Z2698 116) u124 124),Z7014,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u72 Z382 72),Z3863,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1112,Z5062,Z1112,Z1112⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,⟨(R u121 Z2939 121),Z7335,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4204,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u72 Z1243 72),(R Z5180 u124 124),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6464,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R Z3263 u111 111)⟩,⟨⟨Z724,(R Z4412 u124 124),Z724,Z724⟩,⟨(R u91 Z1426 91),(R Z5436 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6794,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z783 16),Z4490,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1504,(R Z5490 u48 48),Z1504,Z1504⟩,⟨(R u121 Z2523 121),Z6861,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z151,Z3745,Z151,Z151⟩,⟨Z1010,Z4704,Z1010,Z1010⟩,⟨(R u91 Z1596 91),Z5986,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2830 u53 53),Z7108,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨Z429,Z4080,Z429,Z429⟩,⟨(R u21 Z1161 21),Z5094,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u108 Z1849 108),Z6186,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2979 121),Z7531,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4271,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1345,Z5252,Z1345,Z1345⟩,⟨(R u72 Z2057 72),Z6561,(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,(R Z4544 u124 124),Z885,Z885⟩,⟨Z1520,Z5587,Z1520,Z1520⟩,⟨Z2594,Z6909,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z185 72),Z3787,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u116 Z1033 116),(R Z4914 u48 48),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u128 Z1650 128),Z6032,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u54 Z2875 54),Z7178,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z482,Z4132,Z482,Z482⟩,⟨Z1199,Z5115,Z1199,Z1199⟩,⟨(R u37 Z1878 37),Z6250,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z3105,Z7697,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4324,Z671,Z671⟩,⟨(R u91 Z1380 91),Z5338,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z6719,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z4600,Z922,Z922⟩,⟨Z1538,(R Z5705 u124 124),Z1538,Z1538⟩,⟨(R u116 Z2677 116),Z6973,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨(R u21 Z1100 21),Z4981,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1737 u38 38),Z6070,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2924 57),Z7248,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z508,Z4172,Z508,Z508⟩,⟨(R Z1226 u8 8),(R Z5158 u48 48),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1904 101),Z6371,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨(R u46 Z690 46),Z4372,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1397 27),(R Z5401 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2253 108),Z6752,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z964 91),(R Z4659 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1554 27),Z5868,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u54 Z2764 54),Z7044,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u72 Z389 72),Z3875,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1132,Z5071,Z1132,Z1132⟩,⟨Z1814,Z6132,Z1814,Z1814⟩,⟨(R u121 Z2943 121),Z7353,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4220,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,(R Z5187 u124 124),Z1249,Z1249⟩,⟨(R u101 Z1987 101),Z6498,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u47 (R u16 Z731 16) 47),Z4428,(R u47 (R u16 Z731 16) 47),(R u47 (R u16 Z731 16) 47)⟩,⟨(R u21 Z1449 21),Z5443,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u46 Z2348 46),Z6798,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z4504 u124 124),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1508,Z5504,Z1508,Z1508⟩,⟨(R u54 Z2547 54),Z6889,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R Z164 u8 8),Z3750,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1015 u52 52),Z4716,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨Z2841,Z7118,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z443 65),(R Z4096 u48 48),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1173,Z5098,Z1173,Z1173⟩,⟨(R u108 Z1853 108),Z6196,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2998 u124 124),Z7634,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z639 u5 5),Z4284,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1352,(R Z5294 u48 48),Z1352,Z1352⟩,⟨(R u121 Z2096 121),Z6571,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3603,Z35,Z35⟩,⟨Z901,Z4556,Z901,Z901⟩,⟨Z1526,Z5602,Z1526,Z1526⟩,⟨(R Z2618 u52 52),Z6922,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3813,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1044 21),Z4922,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6040,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2892 116),Z7204,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z488,Z4140,Z488,Z488⟩,⟨Z1203,Z5127,Z1203,Z1203⟩,⟨(R u101 Z1891 101),Z6262,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z3132 121),Z7746,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 (R u16 Z675 16) 46),Z4334,(R u46 (R u16 Z675 16) 46),(R u46 (R u16 Z675 16) 46)⟩,⟨(R u91 Z1384 91),(R Z5349 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2158 108),Z6723,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,Z4614,Z928,Z928⟩,⟨Z1542,(R Z5796 u48 48),Z1542,Z1542⟩,⟨(R u116 Z2685 116),Z6983,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3839,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5003,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1762,Z6095,Z1762,Z1762⟩,⟨(R u121 Z2930 121),Z7263,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,(R Z4178 u124 124),Z512,Z512⟩,⟨(R u72 Z1233 72),(R Z5165 u48 48),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1958,Z6452,Z1958,Z1958⟩,(R u128 Z3197 128)⟩,⟨⟨Z705,Z4388,Z705,Z705⟩,⟨(R u27 Z1401 27),Z5418,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2260 108),Z6756,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z973 91),(R Z4672 u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1564 27),Z5923,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z7057,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u72 Z398 72),Z3883,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1142 u85 85),Z5076,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1819,Z6136,Z1819,Z1819⟩,⟨(R u57 Z2947 57),Z7375,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4230,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5192,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2000 101),Z6503,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u47 Z737 47),Z4446,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1470,Z5455,Z1470,Z1470⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6820,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4516,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1512,Z5530,Z1512,Z1512⟩,⟨(R u116 Z2570 116),Z6893,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u72 Z174 72),Z3757,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u116 Z1022 116),Z4730,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u16 Z1623 16),Z5996,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2855,Z7128,Z2855,Z2855⟩⟩,⟨⟨Z462,(R Z4112 u124 124),Z462,Z462⟩,⟨Z1183,Z5103,Z1183,Z1183⟩,⟨Z1857,Z6202,Z1857,Z1857⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7644,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨Z1356,Z5308,Z1356,Z1356⟩,⟨Z2112,Z6621,Z2112,Z2112⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z4568,Z909,Z909⟩,⟨Z1530,(R Z5656 u48 48),Z1530,Z1530⟩,⟨(R u116 Z2626 116),Z6947,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3818,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4946,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6056,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7227,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z498,Z4152,Z498,Z498⟩,⟨Z1212,Z5134,Z1212,Z1212⟩,⟨(R u101 Z1895 101),Z6354,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z682 16),Z4346,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1389 91),(R Z5366 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,Z6734,Z2170,Z2170⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4626,Z932,Z932⟩,⟨Z1546,Z5813,Z1546,Z1546⟩,⟨(R (R u116 Z2694 116) u124 124),Z6993,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u72 Z332 72),Z3859,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u54 Z1108 54),(R (R Z5039 u48 48) u124 124),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1774,Z6113,Z1774,Z1774⟩,⟨(R u121 Z2934 121),Z7312,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z534,Z4188,Z534,Z534⟩,⟨Z1238,(R (R Z5175 u48 48) u124 124),Z1238,Z1238⟩,⟨(R u37 Z1962 37),Z6460,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4398,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1421 91),Z5425,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6769,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),(R Z4682 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1572 27),Z5956,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2806,Z7066,Z2806,Z2806⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4052,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5084,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6140,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2951 57),Z7504,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4244 u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5215 u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6533,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z771 u80 80),(R Z4460 u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1495 u85 85),Z5467,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R u47 (R Z2404 u45 45) 47) u48 48),Z6830,(R (R u47 (R Z2404 u45 45) 47) u48 48),(R (R u47 (R Z2404 u45 45) 47) u48 48)⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45235 ok45235)
