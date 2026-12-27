import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s33485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 6936714450018637217824) (lf 57349)) (node (lf 11745419427) (lf 963857191004717086) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 131955623329876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808365639) (lf 1112519964743286878) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 110512261111941) (lf 3408193) (lf 140748495257636) (lf 110512261111941)) (node (lf 4362477615) (lf 1135006071473012788) (lf 4362477615) (lf 4362477615)) (node (lf 13893165199) (lf 9298113862040845713436) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 103363220307976) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768329) (lf 3359091) (lf 140752387571806) (lf 18143619768329)) (node (lf 1368215) (lf 1080980471888609364) (lf 1368215) (lf 1368215)) (node (lf 16711950549) (lf 9372026963314640552008) (lf 16711950549) (lf 16711950549)) (node (lf 7852564533) (lf 936845488912203824) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581619609750) (lf 878287699444989976) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1135012671898681500) (lf 86871887822876) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9371954918371161194654) (lf 666610813599121422) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980549869) (lf 96766553096206) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1335435) (lf 3383707) (lf 103364830920736) (lf 1335435)) (node (lf 101716705222821) (lf 864783496760524840) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 5829873772398985314328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 909419) (lf 9396355080) (lf 909419) (lf 909419))) (node (node (lf 1216014783430770703) (lf 3260747) (lf 114361021104176) (lf 1216014783430770703)) (node (lf 131953275027624) (lf 1144016569262653498) (lf 131953275027624) (lf 131953275027624)) (node (lf 131956429430984) (lf 9298275991627431346204) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419363565) (lf 130851011411976) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715094446217) (lf 3416479) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 1135024766928781398) (lf 12416622761) (lf 12416622761)) (node (lf 6376087635) (lf 806225706286743560) (lf 6376087635) (lf 6376087635)) (node (lf 2040055) (lf 936857583540109382) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516225564) (lf 963853892469833752) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 109961766567966) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 806234503990509600) (lf 17248821471) (lf 17248821471)) (node (lf 140203773386943) (lf 9445732842930482954254) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 8781650066171335786528) (lf 13221568645)) (node (lf 892977) (lf 878300895061114926) (lf 892977) (lf 892977)) (node (lf 14027399305) (lf 8264898035527627112476) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399416036) (lf 7305577260705321746440) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46731190542357) (lf 3473751) (lf 114361826410556) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 1116999922857476160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 9372026940224896368670) (lf 14295916741) (lf 14295916741)) (node (lf 1007733) (lf 792714907673296916) (lf 1007733) (lf 1007733))) (node (node (lf 1286173) (lf 13087522846) (lf 1286173) (lf 1286173)) (node (lf 137451571470514) (lf 1080989264223535204) (lf 137451571470514) (lf 137451571470514)) (node (lf 16980386005) (lf 78074721787918) (lf 16980386005) (lf 16980386005)) (node (lf 8389615675) (lf 15973056622) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008911880453079196) (lf 711654512359882780) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 123156980039726) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821409) (lf 882803945067020336) (lf 17248821409) (lf 17248821409)) (node (lf 70927023611969) (lf 8707601874500905631764) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3506473) (lf 8191237164420267802660) (lf 10134560903)) (node (lf 61027123585039) (lf 1144021519413788718) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465223) (lf 7822257242551085383708) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 6936714436824497684488) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957885309060) (lf 3506533) (lf 8191291226307494019142) (lf 7822230220957885309060)) (node (lf 516135) (lf 1080973874818842696) (lf 516135) (lf 516135)) (node (lf 14967038151) (lf 8855301948771138011194) (lf 14967038151) (lf 14967038151)) (node (lf 2023603) (lf 1062937482385784864) (lf 2023603) (lf 2023603))) (node (node (lf 2214846479) (lf 14362894422) (lf 2214846479) (lf 2214846479)) (node (lf 4094074909) (lf 1135039060579942512) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701855) (lf 114361222922320) (lf 69825498701855) (lf 69825498701855)) (node (lf 14020102025499227619436) (lf 7231844330904412749838) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 125906229436579) (lf 1035913685531148316) (lf 125906229436579) (lf 125906229436579)) (node (lf 7121298999747529801888) (lf 139650460008506) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 64328208785445) (lf 13154803780) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304359002305) (lf 7674737328758622568468) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548883) (lf 9482770506746634698944) (lf 90170691190816) (lf 548883)) (node (lf 15503515783) (lf 1026907585788018718) (lf 15503515783) (lf 15503515783)) (node (lf 954873085387358340) (lf 131956428636256) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143526599) (lf 16577839214) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900812293645844612) (lf 3195205) (lf 8191201142220318539824) (lf 900812293645844612)) (node (lf 62126769446959) (lf 864793392365174842) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 9298122869240100470812) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385))) (node (node (lf 10330428900450345598996) (lf 3252619) (lf 140753327095916) (lf 10330428900450345598996)) (node (lf 1515577) (lf 1144030862913814612) (lf 1515577) (lf 1515577)) (node (lf 16711852185) (lf 9298240000213807661152) (lf 16711852185) (lf 16711852185)) (node (lf 16712114389) (lf 1071953477733564464) (lf 16712114389) (lf 16712114389))) (node (node (lf 1318945) (lf 783709907374686232) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 102265050841116) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 846775145766289422) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 103363622961166) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597603) (lf 3326217) (lf 8191237162221244547104) (lf 1597603)) (node (lf 6789194545579406164104) (lf 963862688562855976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489704943750) (lf 9372026936926361485336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 5460875831733246869512) (lf 16040943843) (lf 16040943843))) (node (node (lf 927828394254614662) (lf 3211601) (lf 8707863098672456384560) (lf 927828394254614662)) (node (lf 434227) (lf 954868683447631936) (lf 434227) (lf 434227)) (node (lf 6107619411) (lf 9371783745845017919518) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363505) (lf 720654015100354574) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805780617) (lf 3359103) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 1026943873429831776) (lf 12953526425) (lf 12953526425)) (node (lf 1007707) (lf 846751504722788360) (lf 1007707) (lf 1007707)) (node (lf 2039929) (lf 1071965572361470022) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910173) (lf 1026904287253135384) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 131951999451166) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 12013797408) (lf 15101321377) (lf 15101321377)) (node (lf 9445881518900173848766) (lf 6051252713483388846100) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3195163) (lf 7305703376888051138596) (lf 11074183301)) (node (lf 4094042149) (lf 954858787842981934) (lf 4094042149) (lf 4094042149)) (node (lf 1486246157188972610) (lf 6862972507520915324956) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 138554573168868) (lf 8707529810309797806088) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 83418980732527781374738436) (lf 3211615) (lf 140750105870396) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 1144021520621748288) (lf 103916265447573) (lf 103916265447573)) (node (lf 1745045) (lf 9371810772940340330536) (lf 1745045) (lf 1745045)) (node (lf 1007715) (lf 999880490532716564) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477269) (lf 13087653934) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575931) (lf 1135032463510175844) (lf 4362575931) (lf 4362575931)) (node (lf 138553499271380) (lf 135800424595488) (lf 138553499271380) (lf 138553499271380)) (node (lf 17114833147) (lf 5903624714399380570126) (lf 17114833147) (lf 17114833147))) (node (node (lf 319523) (lf 783712106397941788) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 139649654702126) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 1112497971423395888) (lf 7181475939) (lf 7181475939)) (node (lf 70926889525345) (lf 7674638249566820237332) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 108862657576996) (lf 11208351879)) (node (lf 131404458762415) (lf 900827139937992756) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989319) (lf 9297996768450533867548) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 90169080578056) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838675991) (lf 3424615) (lf 8781650087062056714310) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 1135017070347386952) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 8855401031261475225664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 846766899294863396) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165839) (lf 15302418532) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187741) (lf 1144050657881211000) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 1146931) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14020088513050675347516) (lf 8781370833098833657870) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 810740302977712260) (lf 1116999920441557020) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 9445602264933327044768) (lf 131954281152576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 125909316706469) (lf 1112503470458011718) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358904033) (lf 8781541973183208931348) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 7305703374689027883040) (lf 1204357)) (node (lf 26940786647049) (lf 1116979578335592478) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 131956697071716) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 666609719791747080) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 3342661) (lf 107763951239216) (lf 1155211)) (node (lf 62126769446953) (lf 954870335869190202) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271052884099144) (lf 9150611967044938924060) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084202577) (lf 8781541966586139164680) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639541) (lf 1026938372113596502) (lf 8120639541) (lf 8120639541)) (node (lf 16711753881) (lf 9150666049822886068324) (lf 16711753881) (lf 16711753881)) (node (lf 16980549813) (lf 1071960074803331132) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749209) (lf 837753102903230488) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 123155772080156) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 806234503185203220) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 8781532962685419290638) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483101701) (lf 3260687) (lf 9445615759235775758368) (lf 2483101701)) (node (lf 828759099802173576) (lf 1026927928699289640) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 44535120453641) (lf 8264852999531353325596) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194661) (lf 7674485120582419595272) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 3342673) (lf 140749300564016) (lf 1204243)) (node (lf 1482931) (lf 1008911878976176192) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 8412580075608140677150) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 882783601685987342) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3959676957) (lf 3506559) (lf 3959676957) (lf 3959676957)) (node (lf 16711622809) (lf 1080987068958376032) (lf 16711622809) (lf 16711622809)) (node (lf 14967070931) (lf 1112503466297262088) (lf 14967070931) (lf 14967070931)) (node (lf 1693419988264583224) (lf 1062963870664851536) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123708011454623) (lf 1080947482781679640) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 95668786282536) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843409) (lf 846775147242684452) (lf 1843409) (lf 1843409)) (node (lf 70927023841393) (lf 87970862596116) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1105927) (lf 3178785) (lf 9445525689442251440164) (lf 1105927)) (node (lf 1433647) (lf 1008901983371526190) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 8486285986010308657180) (lf 1695883) (lf 1695883)) (node (lf 62129856897071) (lf 6493974564656153624584) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339658901) (lf 3375457) (lf 114362363281476) (lf 99516339658901)) (node (lf 134702322458773) (lf 963880284506996808) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 9372026945722454507560) (lf 16443416725) (lf 16443416725)) (node (lf 111830139851395718072385586) (lf 738678309214519328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805813389) (lf 13087752250) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860085) (lf 1080990367493259366) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553096568988) (lf 135800693030948) (lf 138553096568988) (lf 138553096568988)) (node (lf 17114816747) (lf 7674512145478718750734) (lf 17114816747) (lf 17114816747))) (node (node (lf 1017911383462019235) (lf 864776899690758172) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197728441) (lf 123157382692916) (lf 141300197728441) (lf 141300197728441)) (node (lf 15772475619) (lf 16577331248) (lf 15772475619) (lf 15772475619)) (node (lf 70926621089857) (lf 9445525680646158417940) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 114360215797796) (lf 7305658333200028598407)) (node (lf 855780697969049742) (lf 1008905281906409524) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989263) (lf 9371810766343270563868) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735727) (lf 7231916385199915925512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893319) (lf 3195245) (lf 140750776959046) (lf 10268893319)) (node (lf 1515671) (lf 963886881576763476) (lf 1515671) (lf 1515671)) (node (lf 14430150809) (lf 9371954901322555981888) (lf 14430150809) (lf 14430150809)) (node (lf 8389599349) (lf 999889286625738788) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 16107724912) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 86871619387416) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862875) (lf 129751768203315) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599021) (lf 8191093037137563779086) (lf 16980599021) (lf 16980599021))) (node (node (lf 1026919682161262724) (lf 783713205909569566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 116561655005256) (lf 1614019) (lf 1614019)) (node (lf 134705543946405) (lf 16577511494) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224751841) (lf 8781587009179482718228) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 8781442900588476366880) (lf 1204359)) (node (lf 10920724719606218145800) (lf 783718703467708456) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98530627489893313900199942) (lf 139654083887216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 882782501905924104) (lf 7449976939) (lf 7449976939))) (node (node (lf 10470137994) (lf 3342663) (lf 8707755012281399296048) (lf 10470137994)) (node (lf 132504104607919) (lf 1035930178205564986) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670280) (lf 9298194926834138529820) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084186161) (lf 122054918258696) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893321) (lf 3187075) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 1080981567642140758) (lf 3825541145) (lf 3825541145)) (node (lf 1117010369560772760) (lf 9372081032898448162936) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 991351) (lf 13154484292) (lf 991351) (lf 991351))) (node (node (lf 53328528777241) (lf 900803497686532120) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575611) (lf 138548935098396) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450596896) (lf 1112511163684077588) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304358985951) (lf 114358739402766) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 8191291205416773091360) (lf 4630814725)) (node (lf 876603) (lf 1134999474403246120) (lf 876603) (lf 876603)) (node (lf 114912455614601) (lf 9371657643955939688476) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873125) (lf 8781289765007005958152) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 945853788350218387) (lf 3490133) (lf 8781532987974186729532) (lf 945853788350218387)) (node (lf 1482805) (lf 1035933476740448320) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304852) (lf 9150485867354883948574) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1085498367919390896) (lf 1071934786035892238) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1270064574955225106) (lf 13087473688) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 1007675) (lf 1135030264486920288) (lf 1007675) (lf 1007675)) (node (lf 15101288605) (lf 1152996279987888136) (lf 15101288605) (lf 15101288605)) (node (lf 17249018041) (lf 1062971567246245982) (lf 17249018041) (lf 17249018041))) (node (node (lf 123708011454617) (lf 1134990678310223896) (lf 123708011454617) (lf 123708011454617)) (node (lf 96716463925156082222497824) (lf 109962437656616) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15101206689) (lf 12013830180) (lf 15101206689) (lf 15101206689)) (node (lf 70927023808609) (lf 7231862348601457147924) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617368583) (lf 3375401) (lf 8707709969688055742500) (lf 2617368583)) (node (lf 3154436111) (lf 1035935128356700206) (lf 3154436111) (lf 3154436111)) (node (lf 1794187) (lf 6862999529118679597084) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 8191075019440519381000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 129755526299716) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 1026930679290298440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 7084387492795500675124) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007251) (lf 891800696545394720) (lf 2007251) (lf 2007251))) (node (node (lf 12684861589) (lf 13423370312) (lf 12684861589) (lf 12684861589)) (node (lf 35738221977629) (lf 1144040758518464614) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701915) (lf 135802303643708) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 8781316789903305113614) (lf 16846119099) (lf 16846119099))) (node (node (lf 6778331173) (lf 963856091493089308) (lf 6778331173) (lf 6778331173)) (node (lf 106115288670369) (lf 123157785346106) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520133) (lf 12617932860) (lf 59930162520133) (lf 59930162520133)) (node (lf 116061638510494949099438144) (lf 8707709960891962720276) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 9740205152082650513412) (lf 3506487) (lf 122056797306916) (lf 9740205152082650513412)) (node (lf 8781505959783715618958) (lf 1035926879670681652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 9371846795140289593372) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 96766150443016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 3285391) (lf 130855843250256) (lf 10671546503)) (node (lf 1466519) (lf 1026937276360065108) (lf 1466519) (lf 1466519)) (node (lf 16711868617) (lf 9298276011418640646208) (lf 16711868617) (lf 16711868617)) (node (lf 8389566565) (lf 1153011673956614180) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 16913031292) (lf 122606218043535) (lf 122606218043535)) (node (lf 864795044787683484) (lf 105563317338136) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 140202833862815) (lf 130853897338990) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249050869) (lf 7231916388498450808846) (lf 17249050869) (lf 17249050869))) (node (node (lf 6912548903) (lf 900806796221415454) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 131954818023496) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1062963873282097232) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304224555201) (lf 129752305074196) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171700960) (lf 7231862355198526914592) (lf 155655)) (node (lf 15503515811) (lf 963877533244899358) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 123159664394326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 1153057309192093790) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 110512261243017) (lf 3440961) (lf 8781713118765142343716) (lf 110512261243017)) (node (lf 7583703087) (lf 1135014320561684532) (lf 7583703087) (lf 7583703087)) (node (lf 16040845519) (lf 8265105201110486532124) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 8707709954294892953608) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143619751945) (lf 3391859) (lf 8781713150650979549278) (lf 18143619751945)) (node (lf 2023591) (lf 1117009265149542484) (lf 2023591) (lf 2023591)) (node (lf 15101239449) (lf 9372026969911710318676) (lf 15101239449) (lf 15101239449)) (node (lf 7852433461) (lf 999895883695505456) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581619609742) (lf 711652313336627224) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564735) (lf 92369446043676) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 806225706689396750) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527037) (lf 8707655914397899292686) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3178761) (lf 8707709967489032486944) (lf 1597579)) (node (lf 97318121808009) (lf 900827139132686376) (lf 97318121808009) (lf 97318121808009)) (node (lf 7896134315035445444742) (lf 8855139800492854706200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 1062926487001071624) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598982) (lf 3293515) (lf 8707800048277673082928) (lf 9961593105864873598982)) (node (lf 131954281685166) (lf 1144021520219095098) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839167571) (lf 9372062967922403770396) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 140746616209416) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268876937) (lf 3441021) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 1144031962425442390) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 806234502379896840) (lf 8255168603) (lf 8255168603)) (node (lf 2089207) (lf 999907978323411014) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225560) (lf 963877532842246168) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325087) (lf 117658348077086) (lf 12819325087) (lf 12819325087)) (node (lf 15101321377) (lf 792721503333777440) (lf 15101321377) (lf 15101321377)) (node (lf 9445881521099734106334) (lf 129751902421006) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 129753110380576) (lf 10000375941)) (node (lf 499749) (lf 837765197531136046) (lf 499749) (lf 499749)) (node (lf 936859236700815496) (lf 8855193845887406506012) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131957302051044) (lf 7674512142180183867400) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 46732801155093) (lf 3490135) (lf 122058407919676) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 1135012668542779456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 9372080983420424912926) (lf 14295916693) (lf 14295916693)) (node (lf 958563) (lf 846758103201841172) (lf 958563) (lf 958563))) (node (node (lf 2214830101) (lf 11275427880) (lf 2214830101) (lf 2214830101)) (node (lf 137451705688242) (lf 1080989267981631588) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101239453) (lf 98416223944724) (lf 15101239453) (lf 15101239453)) (node (lf 8523833451) (lf 17181016192) (lf 8523833451) (lf 8523833451))) (node (node (lf 1008911880453079192) (lf 711654507528044572) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 131953073193006) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345375905) (lf 1112496871911751728) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889590897) (lf 8781388850795878055956) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11208302727) (lf 3195179) (lf 107763145932836) (lf 11208302727)) (node (lf 97318524477583) (lf 837768496066019380) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 8412553052910864777244) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 7231862342004387381256) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237015) (lf 3539301) (lf 114362497499206) (lf 1237015)) (node (lf 516119) (lf 1117002668079775816) (lf 516119) (lf 516119)) (node (lf 14967038103) (lf 8855337977568157040698) (lf 14967038103) (lf 14967038103)) (node (lf 2056419) (lf 1071944681640542240) (lf 2056419) (lf 2056419))) (node (node (lf 6375612447) (lf 15033524320) (lf 6375612447) (lf 6375612447)) (node (lf 8389107765) (lf 1144046256076603504) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451415) (lf 122055186694195) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658419772) (lf 7674566188674247294990) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125906229469349) (lf 1035935127148740636) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545776) (lf 109964048269376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604257418382426148) (lf 16577495108) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304358969585) (lf 8191246162823429537812) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 9518817198302440767492) (lf 9482770504547611443392) (lf 8707601881097975398432) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 1026927928028200990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 136354475212896) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 17181335680) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 103365904662576) (lf 7379454317793297612932)) (node (lf 4362477609) (lf 900822189384204346) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192777) (lf 9371909845535072895004) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202605) (lf 8781532959386884407304) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10330428896601853558792) (lf 3375481) (lf 140753461313646) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 1144030866671910996) (lf 4362543157) (lf 4362543157)) (node (lf 16711950537) (lf 9372026976508780085344) (lf 16711950537) (lf 16711950537)) (node (lf 16712114357) (lf 882808890453426236) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022470681) (lf 878297595049787416) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 105563585773596) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329681) (lf 882803942785318926) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 8781496933888400261134) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 107762877497376) (lf 7158066364012550996100)) (node (lf 828759099802173604) (lf 1008898684836642856) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 6420178592157042720796) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 5903597689503081414664) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190347636870) (lf 3244369) (lf 8781650074967428808752) (lf 927837190347636870)) (node (lf 483379) (lf 954870336271843392) (lf 483379) (lf 483379)) (node (lf 14430150867) (lf 7379562407478526738462) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 738668413609869326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 3383707) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 1035951068926492768) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 882803942382665736) (lf 1827035) (lf 1827035)) (node (lf 1693423836756623476) (lf 1153030365654286406) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 123705863954589) (lf 1026927927625547800) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 136350046027806) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 16577200160) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 6936696429023057936404) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3244315) (lf 7674638258362913259556) (lf 13221666949)) (node (lf 7315267621) (lf 954870335063883822) (lf 7315267621) (lf 7315267621)) (node (lf 1695939) (lf 7379481341585722294300) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 8781316786604770230280) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 3277151) (lf 9445795918614033694780) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 954873081494143048) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295802005) (lf 9298167911833444024360) (lf 14295802005) (lf 14295802005)) (node (lf 1007699) (lf 9933258772) (lf 1007699) (lf 1007699))) (node (node (lf 88521223348365) (lf 12080734260) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 1144039659006836836) (lf 68723839311931) (lf 68723839311931)) (node (lf 123159933780124) (lf 90169349136420) (lf 123159933780124) (lf 123159933780124)) (node (lf 16980599019) (lf 6051198666989325418510) (lf 16980599019) (lf 16980599019))) (node (node (lf 811043) (lf 878297595318222876) (lf 811043) (lf 811043)) (node (lf 141300197744801) (lf 102266661453876) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 999895882286219312) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525313) (lf 8191147083631627206676) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 8707755005684329529380) (lf 13355835527)) (node (lf 131403519221903) (lf 954862086377865268) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731143) (lf 9371783744745506291740) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 8707601867903835865096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5838725143) (lf 3457383) (lf 9445732873716808532038) (lf 5838725143)) (node (lf 1515699) (lf 1144024265844047944) (lf 1515699) (lf 1515699)) (node (lf 15101255893) (lf 8855446067257749012544) (lf 15101255893) (lf 15101255893)) (node (lf 1859763) (lf 882795696313892900) (lf 1859763) (lf 1859763))) (node (node (lf 6375596047) (lf 15436177510) (lf 6375596047) (lf 6375596047)) (node (lf 139101174472891) (lf 1144052853146370172) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 1466508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020102025498824900668) (lf 9445453619753585475598) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1026919682362613922) (lf 1134992877333479452) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9445602263833815416992) (lf 136352327729216) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 134706081079493) (lf 999907980940656710) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304358904001) (lf 9445624759837960749076) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 7674638256163890004000) (lf 1335429)) (node (lf 31338833158153) (lf 1134993976845107230) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 131956831289446) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720617126) (lf 720652915320291336) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171595) (lf 3162439) (lf 8707746005082144538672) (lf 1171595)) (node (lf 11216124835161333678120) (lf 963872584167505978) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1513271053890756686) (lf 9298185919634883772444) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202545) (lf 8191291192222633558024) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893333) (lf 3473785) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 1026938375871692886) (lf 4362543145) (lf 4362543145)) (node (lf 1117015867253227720) (lf 9298276037806919712880) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547861) (lf 1153024868096147516) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793625) (lf 878304192119652376) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 125354795368476) (lf 4228243487) (lf 4228243487)) (node (lf 1585337444088922192) (lf 846775146168942612) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 115457138711704186634616894) (lf 108861181181966) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 7674737335355692335136) (lf 4630585349)) (node (lf 828759099802157192) (lf 1035920282600914984) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535120437257) (lf 8855148809891132719132) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389533805) (lf 8190993954647226564616) (lf 8389533805) (lf 8389533805))) (node (node (lf 172051) (lf 3375445) (lf 8781713125362212110384) (lf 172051)) (node (lf 1532083) (lf 1008913531800387648) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 8855301933377975222302) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 999877191997833230) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6107389981) (lf 3309953) (lf 6107389981) (lf 6107389981)) (node (lf 9150449853405299277976) (lf 1117015862219309152) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846151899) (lf 12013600776) (lf 16846151899) (lf 16846151899)) (node (lf 1693423836756623416) (lf 1071971069919608912) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 106113677893785) (lf 1080971123154092056) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567457) (lf 98967321215016) (lf 70922862567457) (lf 70922862567457)) (node (lf 2105569) (lf 882803944261713956) (lf 2105569) (lf 2105569)) (node (lf 70927023841377) (lf 8781370836397368541204) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3211553) (lf 7305757420083579682852) (lf 1006706695)) (node (lf 3288719375) (lf 1008913530592428078) (lf 3288719375) (lf 3288719375)) (node (lf 1794243) (lf 9150368772665060474908) (lf 1794243) (lf 1794243)) (node (lf 69826572574767) (lf 6936696422425988169736) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190661) (lf 3408225) (lf 8707800059272789360708) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 1008916277022687304) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 9298275998224501112872) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 792721504743063584) (lf 2023669) (lf 2023669))) (node (node (lf 12684894365) (lf 12886040640) (lf 12684894365) (lf 12684894365)) (node (lf 4094124061) (lf 1117019160754192486) (lf 4094124061) (lf 4094124061)) (node (lf 138553499222172) (lf 103363488743475) (lf 138553499222172) (lf 138553499222172)) (node (lf 17114816731) (lf 8191020979543525720078) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351717) (lf 900805696709787676) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 131953475846196) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 882808893070671932) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 7231970434992514236436) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1122313) (lf 3408183) (lf 8707800041680603316260) (lf 1122313)) (node (lf 1071961176731410598) (lf 1008913530995081268) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731087) (lf 8855337961075482624028) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485287) (lf 7305703361494888349704) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429659287) (lf 3309933) (lf 122059750096976) (lf 14429659287)) (node (lf 2023609) (lf 1008922874092453972) (lf 2023609) (lf 2023609)) (node (lf 15101255881) (lf 9150666030031676768320) (lf 15101255881) (lf 15101255881)) (node (lf 8121131109) (lf 11007000612) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 16644137080) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472885) (lf 95667712540696) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862871) (lf 129754385711212) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 90169483231246) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1026919682362613892) (lf 810734803673841694) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260036) (lf 1112511167710609488) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304224751809) (lf 122055723565076) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 9445525687243228184608) (lf 1335431)) (node (lf 97318121824421) (lf 810740301231980584) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 138555109113976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893035) (lf 891789701160681480) (lf 893035) (lf 893035))) (node (node (lf 1171471) (lf 3162443) (lf 8781541988576371720240) (lf 1171471)) (node (lf 132504104607913) (lf 1080966174479351866) (lf 132504104607913) (lf 132504104607913)) (node (lf 123159329751240) (lf 9150666010240467468316) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722499121) (lf 8781650052977196253192) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639529) (lf 1080981571400237142) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253129368) (lf 98415687041032) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1040503) (lf 1062957273595084868) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293657) (lf 900827138058944536) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 139648446742556) (lf 12953575599) (lf 12953575599)) (node (lf 1585337444088807456) (lf 12013699092) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 141304358887647) (lf 122055320911886) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 114359947362336) (lf 9463472261)) (node (lf 1342130966965370914) (lf 1135014319756378152) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 6420223628153316507676) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 9445372551661757775880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3539285) (lf 108864268189756) (lf 1220629)) (node (lf 33538930286613) (lf 1035935129564659776) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 9298059819944828796958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445818464107209818288) (lf 1152999579328708622) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064576834289692) (lf 10470121500) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 138001528627387) (lf 1144037459983581280) (lf 138001528627387) (lf 138001528627387)) (node (lf 16980336853) (lf 1152996279988445192) (lf 16980336853) (lf 16980336853)) (node (lf 1153058410315284664) (lf 1071978766501003358) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 864779649745649816) (lf 1135014318682636312) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268288241712) (lf 123156577386536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821409) (lf 11006828580) (lf 17248821409) (lf 17248821409)) (node (lf 70927023808577) (lf 7674584206371291693076) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764852231) (lf 3408169) (lf 9445579732637779984420) (lf 4764852231)) (node (lf 4228243471) (lf 1080959577409585198) (lf 4228243471) (lf 4228243471)) (node (lf 1925259) (lf 7084360458003596869660) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567834702) (lf 87970057289736) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230220957885309074) (lf 3375461) (lf 130855037943876) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 1035937874786959432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248573974) (lf 9297996781644673400884) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007219) (lf 936836692819181600) (lf 2007219) (lf 2007219))) (node (node (lf 12684861581) (lf 14228217940) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311925) (lf 1144040762276560998) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034719) (lf 107764153155652) (lf 53332690034719) (lf 53332690034719)) (node (lf 9372081034554964132026) (lf 6051252710184853962766) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894308389) (lf 963877533110681628) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695665) (lf 131953878499386) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 1062952878165819452) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304359002361) (lf 107762072190996) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9740205152083657170950) (lf 3522871) (lf 8707863092075386617892) (lf 9740205152083657170950)) (node (lf 1071961176664227982) (lf 1080962875944468532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448463) (lf 8265096193911231774748) (lf 14027448463) (lf 14027448463)) (node (lf 140203773255855) (lf 8781442887394336833544) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429708439) (lf 3309935) (lf 140751448047696) (lf 14429708439)) (node (lf 1564839) (lf 1035944471856726100) (lf 1564839) (lf 1564839)) (node (lf 14430052505) (lf 9372062987713613070400) (lf 14430052505) (lf 14430052505)) (node (lf 8389566549) (lf 846773496364630064) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 17046790270) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135012671898730676) (lf 123155503644696) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140202699579551) (lf 135805659086958) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050861) (lf 7305703364793423233038) (lf 17249050861) (lf 17249050861))) (node (node (lf 6912598055) (lf 900827138461597726) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 136352864600136) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 14899634270) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141303956250849) (lf 130851816718356) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 286727) (lf 9482770506747171700928) (lf 7674584212968361459744) (lf 286727)) (node (lf 11745419399) (lf 1008893187278503966) (lf 11745419399) (lf 11745419399)) (node (lf 125908377215173) (lf 131955757547606) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 15839158380) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 756688309476966532) (lf 3547567) (lf 9445795905419894161444) (lf 756688309476966532)) (node (lf 35737416622121) (lf 1144013270727770164) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 8855401011470265925660) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762097385646) (lf 8781496930589865377800) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 31338296188949) (lf 3473779) (lf 9445804944504986124382) (lf 31338296188949)) (node (lf 2023575) (lf 1135023663659057236) (lf 2023575) (lf 2023575)) (node (lf 16711852233) (lf 9372026971011221946454) (lf 16711852233) (lf 16711852233)) (node (lf 16980582645) (lf 11812306992) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843072142) (lf 878288798956634136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 95667980976156) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 806234502782550030) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980549821) (lf 8781442890692871716878) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335443) (lf 3211529) (lf 8781496943784004911136) (lf 1335443)) (node (lf 101716168319113) (lf 954855489308098600) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 6420178589958019465240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 1071933686255829000) (lf 15906726115) (lf 15906726115))) (node (node (lf 96217938911367) (lf 3342667) (lf 8781587024572645507120) (lf 96217938911367)) (node (lf 1080969475564880040) (lf 900825487919087680) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107603027) (lf 9372080982320913285148) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 8781713103371979554824) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416393365) (lf 3473789) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 1144031966183538774) (lf 16711622837) (lf 16711622837)) (node (lf 778331) (lf 846751500763291656) (lf 778331) (lf 778331)) (node (lf 2023655) (lf 13288702022) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516209176) (lf 1008889888743620632) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325179) (lf 123155906297886) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 1112496870838009888) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099734106302) (lf 130851414065166) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 130852622024736) (lf 11074117765)) (node (lf 892965) (lf 900815592314437678) (lf 892965) (lf 892965)) (node (lf 745551) (lf 9150341751067296202780) (lf 745551) (lf 745551)) (node (lf 138554573168874) (lf 8191020976244990836744) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 46732801187861) (lf 3539287) (lf 129754989428796) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 1135014321366990912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1745093) (lf 8265006128515753967656) (lf 1745093) (lf 1745093)) (node (lf 958547) (lf 891794099475628052) (lf 958547) (lf 958547))) (node (node (lf 4093911069) (lf 13087604776) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 1117018061242564708) (lf 1548349) (lf 1548349)) (node (lf 16980385949) (lf 135799619289108) (lf 16980385949) (lf 16980385949)) (node (lf 8523833435) (lf 1071986463082397804) (lf 8523833435) (lf 8523833435))) (node (node (lf 1008911880453062808) (lf 756690508633669660) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744829) (lf 136351119769646) (lf 141300197744829) (lf 141300197744829)) (node (lf 1859683) (lf 891809487940640816) (lf 1859683) (lf 1859683)) (node (lf 70926889590881) (lf 7231916391796985692180) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 8781532974780047196196) (lf 13355786375)) (node (lf 131403519221927) (lf 864790093830291508) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747535) (lf 8855274910680699322396) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 7305649318299359805448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910035) (lf 3359079) (lf 8781587036667273412678) (lf 1677910035)) (node (lf 319511) (lf 1117002671837872200) (lf 319511) (lf 319511)) (node (lf 14430036119) (lf 8855337980866691924032) (lf 14430036119) (lf 14430036119)) (node (lf 2056403) (lf 1153009474933358624) (lf 2056403) (lf 2056403))) (node (node (lf 18144022421519) (lf 15033983072) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107741) (lf 1135043458626453624) (lf 8389107741) (lf 8389107741)) (node (lf 52232909938719) (lf 122057804316766) (lf 52232909938719) (lf 52232909938719)) (node (lf 14020102025499227619388) (lf 8191075022739054264334) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 125905424130181) (lf 1080949681804935196) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545760) (lf 116561118134336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307497681093) (lf 1062957276212330564) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358969569) (lf 108861583835156) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1106053) (lf 9482761497348356702400) (lf 8781388857392947822624) (lf 1106053)) (node (lf 1384489) (lf 1035914785042776094) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 138553498501216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846534) (lf 17181892736) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 900812294652502150) (lf 3260741) (lf 7305793455477668479024) (lf 900812294652502150)) (node (lf 7583703081) (lf 900827140340645946) (lf 7583703081) (lf 7583703081)) (node (lf 12396716473473078771784) (lf 9150593952646429409308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946257) (lf 8191246156226359771144) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330428900450345598984) (lf 3408249) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 1008923973604081750) (lf 3825639465) (lf 3825639465)) (node (lf 15101141145) (lf 9298276029010826690656) (lf 15101141145) (lf 15101141145)) (node (lf 16980549861) (lf 891816089708183612) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749213) (lf 810731505138958360) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341807) (lf 109961632350236) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 12013649934) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023726687) (lf 8191237152325639897102) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1089541) (lf 3211535) (lf 8707745996286051516448) (lf 1089541)) (node (lf 792726454291169416) (lf 1008913530189774888) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120453701) (lf 6862900449926877265948) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764565946594) (lf 6936615357632695353352) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 927837191354310794) (lf 3260753) (lf 129754184122416) (lf 927837191354310794)) (node (lf 417827) (lf 963875882702389312) (lf 417827) (lf 417827)) (node (lf 14698586323) (lf 7822284265248361283614) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347153) (lf 792711609138413582) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12416393353) (lf 3408255) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 1035951072684589152) (lf 12416524441) (lf 12416524441)) (node (lf 1794259) (lf 891811141637423112) (lf 1794259) (lf 1794259)) (node (lf 13872528070710259515448) (lf 999913475881549904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 106113677910169) (lf 1035911486507892760) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 138549069316126) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 1062947929088426016) (lf 123710025113761) (lf 123710025113761)) (node (lf 2105473) (lf 7674566191972782178324) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3277083) (lf 96768029491236) (lf 13221798021)) (node (lf 7315365937) (lf 963865987097739310) (lf 7315365937) (lf 7315365937)) (node (lf 1794255) (lf 7822203199355556839452) (lf 1794255) (lf 1794255)) (node (lf 62129856929895) (lf 9445399573259522048008) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190675) (lf 3318163) (lf 108864805060676) (lf 99516071190675)) (node (lf 103915996881045) (lf 954873085252239432) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 9371954888128416448552) (lf 16443416773) (lf 16443416773)) (node (lf 811091) (lf 1062930885316018196) (lf 811091) (lf 811091))) (node (node (lf 10805813397) (lf 13087703092) (lf 10805813397) (lf 10805813397)) (node (lf 4094124085) (lf 1144039662764933220) (lf 4094124085) (lf 4094124085)) (node (lf 1135030266031145116) (lf 98417297686564) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 16980599003) (lf 6493920524759159963662) (lf 16980599003) (lf 16980599003))) (node (node (lf 11208532131) (lf 810733704162213916) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 105565196386356) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772459235) (lf 1112511165563125808) (lf 15772459235) (lf 15772459235)) (node (lf 70926889394241) (lf 96766955749396) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355901063) (lf 3506485) (lf 8781541981979301953572) (lf 13355901063)) (node (lf 131403384938639) (lf 954870335466537012) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 8265006121918684200988) (lf 5302181903) (lf 5302181903)) (node (lf 132507192058031) (lf 8781388844198808289288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893331) (lf 3506535) (lf 129755660517446) (lf 10268893331)) (node (lf 1564857) (lf 1144024269602144328) (lf 1564857) (lf 1564857)) (node (lf 14430150857) (lf 9150593972437638709312) (lf 14430150857) (lf 14430150857)) (node (lf 9224480056518695862450) (lf 891802895568650276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882882575) (lf 15436636262) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 1144052856904466556) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 1146999) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 6493992582353198022670) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1026913085091496068) (lf 1144000076588236828) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 1112511167039520838) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358772929) (lf 8191291198819703324692) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 96767761055776) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 1144001176099864606) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 56630687948871) (lf 136355548954736) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 738667313829806088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 85771370446980) (lf 3211591) (lf 8781532981377116962864) (lf 85771370446980)) (node (lf 106114751783081) (lf 1008908580441292858) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513271053890756680) (lf 8855473069064303984668) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856716849) (lf 114358336749576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929289) (lf 3506553) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543129) (lf 1035945571368353878) (lf 4362543129) (lf 4362543129)) (node (lf 1008923978503880856) (lf 9372063014101892137072) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547829) (lf 891820487754694724) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293663) (lf 864774700667502616) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 131951865233436) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457250336) (lf 882803943187972116) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 115457138711701987074490430) (lf 8781541969884674048014) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2483200005) (lf 3326223) (lf 108862389141536) (lf 2483200005)) (node (lf 483375) (lf 1080956278874701864) (lf 483375) (lf 483375)) (node (lf 13490512069) (lf 9150296715071022415900) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 78074452492296) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 3391829) (lf 7305793462074738245692) (lf 10134659219)) (node (lf 1466531) (lf 1026926277485690944) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 9298023791147809767454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837136) (lf 9530605582) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6107389983) (lf 10201686040) (lf 6107389983) (lf 6107389983)) (node (lf 1531963) (lf 1117015865977405536) (lf 1531963) (lf 1531963)) (node (lf 15101288661) (lf 16577003528) (lf 15101288661) (lf 15101288661)) (node (lf 17249018101) (lf 1153035863212425296) (lf 17249018101) (lf 17249018101))) (node (node (lf 123705863938201) (lf 1116976279800709144) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862534689) (lf 102265856147496) (lf 70922862534689) (lf 70922862534689)) (node (lf 1843361) (lf 936847139790258212) (lf 1843361) (lf 1843361)) (node (lf 70927023841345) (lf 6493992585651732906004) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3277089) (lf 7674692301558441803812) (lf 4764803079)) (node (lf 7449485359) (lf 1026927929101942830) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 9297942725255005323292) (lf 1925315) (lf 1925315)) (node (lf 61030076833839) (lf 7231844327605877866504) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117110136316053) (lf 3440993) (lf 122058944790596) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 1008916280780783688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 9372080988917983051816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056437) (lf 846764700271607840) (lf 2056437) (lf 2056437))) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107771) (lf 1135033559263707238) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 103366106644540) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 81373390077966) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528088969251) (lf 954848892238331932) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197728433) (lf 105565599039546) (lf 141300197728433) (lf 141300197728433)) (node (lf 8634112179769926238370) (lf 891816092325429308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926084087873) (lf 7305757411287486660628) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 8781587017975575740452) (lf 40134926082057)) (node (lf 1071953480082833550) (lf 1026919680415924276) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448519) (lf 9150485866255372320796) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994799) (lf 7674638242969750470664) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546515) (lf 3211631) (lf 8781650092559614853200) (lf 10671546515)) (node (lf 1564851) (lf 1008922877850550356) (lf 1564851) (lf 1564851)) (node (lf 16711950551) (lf 9298239982621621616704) (lf 16711950551) (lf 16711950551)) (node (lf 8121131093) (lf 1062939681409040420) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326799) (lf 16644595832) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472861) (lf 98966247473176) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025162911) (lf 129751768293484) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598973) (lf 9445471634152094990350) (lf 16980598973) (lf 16980598973))) (node (node (lf 1368103) (lf 837756401438113822) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 1099008066820260004) (lf 13960110160) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224686305) (lf 8781650059574266019860) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 7231970441589584003104) (lf 1597575)) (node (lf 92919941079177) (lf 878300894658461736) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 139654620758136) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960547) (lf 936825697434468360) (lf 7449960547) (lf 7449960547))) (node (node (lf 1216014782356905990) (lf 3195211) (lf 9445624775231123537968) (lf 1216014782356905990)) (node (lf 105564995961000) (lf 1116994971498381370) (lf 105564995961000) (lf 105564995961000)) (node (lf 131955422773448) (lf 9298239962830412316700) (lf 131955422773448) (lf 131955422773448)) (node (lf 70926083956785) (lf 9445732839631948070920) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715631349909) (lf 3375485) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 1117010364661170262) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867118911640) (lf 135799082385416) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 974951) (lf 1071964472849842244) (lf 974951) (lf 974951))) (node (node (lf 10625612834976808796184) (lf 954846693215076376) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 95668115193886) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 9933086740) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 8707863079980758712334) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 9445669802431304302624) (lf 10000343173)) (node (lf 401445) (lf 1144006673658003496) (lf 401445) (lf 401445)) (node (lf 14027399365) (lf 6862945485923151052828) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639781) (lf 6051198663690790535176) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46730922074131) (lf 3359063) (lf 8707755018878469062716) (lf 46730922074131)) (node (lf 33538661720085) (lf 1080969473014235200) (lf 33538661720085) (lf 33538661720085)) (node (lf 1745107) (lf 8855446048566051340318) (lf 1745107) (lf 1745107)) (node (lf 1153054011731607728) (lf 720657313635237908) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1270064576834273298) (lf 13087506460) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 104466222637234) (lf 1144037463741677664) (lf 104466222637234) (lf 104466222637234)) (node (lf 14698586269) (lf 78074721230862) (lf 14698586269) (lf 14698586269)) (node (lf 2056315) (lf 1153043559793819742) (lf 2056315) (lf 2056315))) (node (node (lf 1008894837821505688) (lf 1143997877564981272) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 96718788228421268288241696) (lf 125355600674856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 17248821457) (lf 16577232932) (lf 17248821457) (lf 17248821457)) (node (lf 70927023743073) (lf 8191093040436098662420) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764917767) (lf 3424553) (lf 7305793448880598712356) (lf 4764917767)) (node (lf 7449468943) (lf 1135002772938129454) (lf 7449468943) (lf 7449468943)) (node (lf 1053962173398139018) (lf 7084387479601361141788) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 110620845065368920025317422) (lf 8781370829800298774536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 140750642741316) (lf 7822230218758660702340)) (node (lf 466983) (lf 1035937878545055816) (lf 466983) (lf 466983)) (node (lf 14967038163) (lf 8855464075059188760628) (lf 14967038163) (lf 14967038163)) (node (lf 2056439) (lf 999887087602483232) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413179532) (lf 14228676692) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362575901) (lf 1117024658312331376) (lf 4362575901) (lf 4362575901)) (node (lf 69825498701911) (lf 108863664783430) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 6493974567954688507918) (lf 2072701) (lf 2072701))) (node (node (lf 6778429477) (lf 1008892087766876188) (lf 6778429477) (lf 6778429477)) (node (lf 141300197695649) (lf 136351925076026) (lf 141300197695649) (lf 141300197695649)) (node (lf 64328745918533) (lf 1071960077420576828) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304359002353) (lf 8781532965983954173972) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9740205152083657170948) (lf 3350935) (lf 129753378816036) (lf 9740205152083657170948)) (node (lf 1450033) (lf 1080971125033140276) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 8855392004271011168284) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 7231970428395444469768) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 129757271130206) (lf 7895918115861830975622)) (node (lf 1564823) (lf 1035944475614822484) (lf 1564823) (lf 1564823)) (node (lf 16711868569) (lf 9372081002112122585152) (lf 16711868569) (lf 16711868569)) (node (lf 8389566517) (lf 882802293383659568) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771900802154638) (lf 17047249022) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1135012671898730652) (lf 125354526933016) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9371954918371161194702) (lf 140749501988992) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653501) (lf 7674638246268285353998) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745435815) (lf 954849991749959710) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910847266882) (lf 138551887888456) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1099008066820014244) (lf 16577708126) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141303956250817) (lf 8781713109969049321492) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 286739) (lf 9482770506747171569856) (lf 8191093047033168429088) (lf 286739)) (node (lf 15503581351) (lf 1008913529518686238) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276696404162) (lf 139652339056726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400242012120989734) (lf 15973376110) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 900803497552822404) (lf 3178821) (lf 7231970450385677025328) (lf 900803497552822404)) (node (lf 62125695688745) (lf 1144021519816441908) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714383) (lf 9150548916650155622428) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 7305793433487435923464) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 31338296188937) (lf 3506547) (lf 130857722298476) (lf 31338296188937)) (node (lf 9076653869361316282518) (lf 1135023667417153620) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14295834777) (lf 9150666047623862812768) (lf 14295834777) (lf 14295834777)) (node (lf 16712114405) (lf 1062946278478807088) (lf 16712114405) (lf 16712114405))) (node (node (lf 999903581552427150) (lf 756688309610414104) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592303) (lf 98966515908636) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 1112485874513608718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980484285) (lf 7231970431693979353102) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597587) (lf 3227913) (lf 7305793446681575456800) (lf 1597587)) (node (lf 101716705222793) (lf 954870334661230632) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 8855301930079440338968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 1152998479548645384) (lf 16846266603) (lf 16846266603))) (node (node (lf 783713206178758790) (lf 3178833) (lf 122057602613296) (lf 783713206178758790)) (node (lf 131954281685160) (lf 900827140743299136) (lf 131954281685160) (lf 131954281685160)) (node (lf 5704933395) (lf 6862999530218191224862) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363537) (lf 9445804897225986129928) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715631349897) (lf 3539325) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 1026943869671735392) (lf 12953526441) (lf 12953526441)) (node (lf 745555) (lf 846775145363636232) (lf 745555) (lf 745555)) (node (lf 2023639) (lf 1062958373106712646) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631641) (lf 1008913529116033048) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 125354929586206) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 1112511164489383968) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 140747018862606) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3162395) (lf 140748226822176) (lf 13221601413)) (node (lf 892989) (lf 900827139535339566) (lf 892989) (lf 892989)) (node (lf 876635) (lf 9297915703657241051164) (lf 876635) (lf 876635)) (node (lf 138554371817700) (lf 81372987424776) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 130854501072956) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 1144019867797536832) (lf 103916265447589) (lf 103916265447589)) (node (lf 2007253) (lf 9150449844055423057960) (lf 2007253) (lf 2007253)) (node (lf 974931) (lf 936830095749414932) (lf 974931) (lf 974931))) (node (node (lf 4093878293) (lf 11678081070) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 1117018065000661092) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980287645) (lf 98417029251104) (lf 16980287645) (lf 16980287645)) (node (lf 8523833403) (lf 1153051256375214188) (lf 8523833403) (lf 8523833403))) (node (node (lf 303139) (lf 878294296783290396) (lf 303139) (lf 303139)) (node (lf 106115691323553) (lf 138550143057966) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 891809491229130800) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590849) (lf 7305703368091958116372) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 9445615761434799013924) (lf 10134610055)) (node (lf 105015240155279) (lf 900818890849321012) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465167) (lf 9150422815860589019164) (lf 5436465167) (lf 5436465167)) (node (lf 132507192090799) (lf 7674584199774221926408) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080579607) (lf 3408231) (lf 122059079008326) (lf 2080579607)) (node (lf 974871) (lf 1135017066589290568) (lf 974871) (lf 974871)) (node (lf 122609976631495) (lf 8855392024062220468288) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 792723703766319140) (lf 2056371) (lf 2056371))) (node (node (lf 34636831121423) (lf 15301959780) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 1144050654123114616) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 135804585345118) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020102025499227553852) (lf 87970459942926) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 125906229436549) (lf 1116978478823964700) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595480224) (lf 123158187999296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497681061) (lf 936857586157355078) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 8707754996888236507156) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 7231916398394055458848) (lf 1138821)) (node (lf 26940786663433) (lf 1080950781316562974) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276495052932) (lf 139653010145376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846502) (lf 639588122027474952) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 900812294652502148) (lf 3293509) (lf 8191237171017337569328) (lf 900812294652502148)) (node (lf 7583834161) (lf 954865384912748602) (lf 7583834161) (lf 7583834161)) (node (lf 1513262256791076936) (lf 9371954881531346681884) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 62129856946225) (lf 108860778528776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929301) (lf 3424633) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639449) (lf 1008923977362178134) (lf 3825639449) (lf 3825639449)) (node (lf 16711950489) (lf 9372063005305799114848) (lf 16711950489) (lf 16711950489)) (node (lf 16980549845) (lf 12617613372) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793629) (lf 878300893584719896) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341791) (lf 116558702215196) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329633) (lf 806232304161914900) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747998) (lf 107761669537806) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 8781532972581023940640) (lf 1409359877)) (node (lf 828755251310133384) (lf 1026913083346157608) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 7895918118056491204636) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7305550239107557474312) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3293521) (lf 130853695766576) (lf 7600842271574514024582)) (node (lf 417811) (lf 963877535526600768) (lf 417811) (lf 417811)) (node (lf 14295916691) (lf 8265006123018195828766) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 846754804666957838) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6789122479188201341064) (lf 3441023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 1080987065200279648) (lf 16711622825) (lf 16711622825)) (node (lf 2056411) (lf 1112497968739041288) (lf 2056411) (lf 2056411)) (node (lf 13872528070710259515448) (lf 13959790672) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123705863954585) (lf 1035935126880305176) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221944865) (lf 139648580960286) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490593) (lf 1112518861070893088) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841401) (lf 8191075026037589147668) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7231862348606289805445) (lf 3326235) (lf 8707655926492527198244) (lf 7231862348606289805445)) (node (lf 7315365925) (lf 963877534318641198) (lf 7315365925) (lf 7315365925)) (node (lf 1925327) (lf 7895990175650529263644) (lf 1925327) (lf 1925327)) (node (lf 69826572574823) (lf 6051252706886319079432) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670547) (lf 3342687) (lf 8781541999571487998020) (lf 117108525670547)) (node (lf 134702859460773) (lf 963880280748900424) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295802005) (lf 8855464068462118993960) (lf 14295802005) (lf 14295802005)) (node (lf 811059) (lf 1071938084570775572) (lf 811059) (lf 811059))) (node (node (lf 103914654638221) (lf 12483387450) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 1080990363735162982) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499271324) (lf 90169349693476) (lf 138553499271324) (lf 138553499271324)) (node (lf 16980598971) (lf 6936642382528994508814) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235063971) (lf 837755301926486044) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171361) (lf 109963242962996) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 12013928496) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089889) (lf 8707655917696434176020) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13356032135) (lf 3522869) (lf 8191291207615796346916) (lf 13356032135)) (node (lf 131404458745999) (lf 963869285632622644) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449862223) (lf 8855301932278463594524) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 6936768480020026228744) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 3539303) (lf 130855172161606) (lf 10671562903)) (node (lf 1515687) (lf 963886877818667092) (lf 1515687) (lf 1515687)) (node (lf 16711868629) (lf 9298167925027583557696) (lf 16711868629) (lf 16711868629)) (node (lf 2007157) (lf 936838891842437156) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431759) (lf 16107266160) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021021) (lf 85772107743256) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424395685918) (lf 2023564) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249050875) (lf 7674584203072756809742) (lf 17249050875) (lf 17249050875))) (node (node (lf 8412526037914533249156) (lf 756691608145297438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 139650862661696) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 13289021510) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751857) (lf 114359142055956) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 8707655924293503942688) (lf 1138823)) (node (lf 10920724719606218145828) (lf 1144021518340046878) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821735768226848834) (lf 138554572243056) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 792710509358350344) (lf 1925227) (lf 1925227))) (node (node (lf 9463480452) (lf 3227975) (lf 108863462883376) (lf 9463480452)) (node (lf 132503030849705) (lf 1026927929907249210) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 9150620974244193681436) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186193) (lf 8707800026287440527368) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10805780631) (lf 3539321) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 1035945575126450262) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867253227672) (lf 9372081028500401651824) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443416757) (lf 999906878811783236) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342732825) (lf 878307490654584856) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341855) (lf 136349911810076) (lf 8523341855) (lf 8523341855)) (node (lf 1585337444088922144) (lf 891811142442729492) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457101795695841518534718) (lf 8191291195521168441358) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 8707755003485306273824) (lf 4630683653)) (node (lf 483363) (lf 1080971124227833896) (lf 483363) (lf 483363)) (node (lf 14027399367) (lf 9297870667660967264284) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314408036) (lf 8707502788712033533960) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161191059) (lf 3473749) (lf 107764756545596) (lf 14161191059)) (node (lf 1466515) (lf 1026927930309902400) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 8855337962174994251806) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837104) (lf 1062927586781134862) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1270046982769180690) (lf 10201096216) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 499771) (lf 1135030260728823904) (lf 499771) (lf 499771)) (node (lf 16980386011) (lf 1071955126732570632) (lf 16980386011) (lf 16980386011)) (node (lf 16712114361) (lf 14899314782) (lf 16712114361) (lf 16712114361))) (node (node (lf 123708011454621) (lf 1116999920173121560) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 105564391079976) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248821457) (lf 11006271524) (lf 17248821457) (lf 17248821457)) (node (lf 70927023808625) (lf 6936714443421567451156) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1543626759) (lf 3326241) (lf 103365099356196) (lf 1543626759)) (node (lf 61026184060943) (lf 1035923581135798318) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 9371729701549977747484) (lf 1925339) (lf 1925339)) (node (lf 69826438324271) (lf 7674566185375712411656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 8781650085962545086532) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 1026930675532202056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 8855301942174068244526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007267) (lf 882793497290637344) (lf 2007267) (lf 2007267))) (node (node (lf 10537312397) (lf 13422911560) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 1135033563021803622) (lf 4362575925) (lf 4362575925)) (node (lf 53332690034775) (lf 103363489226812) (lf 53332690034775) (lf 53332690034775)) (node (lf 16846250171) (lf 8707529813608332689422) (lf 16846250171) (lf 16846250171))) (node (node (lf 3557105701) (lf 954870333855924252) (lf 3557105701) (lf 3557105701)) (node (lf 141300197728417) (lf 109963645616186) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876069) (lf 999902483382517820) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148122693696) (lf 103364025614356) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 9740205143286557491204) (lf 3473719) (lf 9445669804630327558180) (lf 9740205143286557491204)) (node (lf 1071961176731410574) (lf 1026927929504596020) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14966989007) (lf 9298059818845317169180) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 8191147077034557440008) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642899) (lf 3260783) (lf 129756331606096) (lf 14429642899)) (node (lf 1466535) (lf 1026937272601968724) (lf 1466535) (lf 1466535)) (node (lf 15101255833) (lf 9372026958916594040896) (lf 15101255833) (lf 15101255833)) (node (lf 8121131061) (lf 1071946880663797796) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365609119) (lf 16912572540) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971869) (lf 102264782405656) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862863) (lf 135805524869228) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224719085) (lf 6936768483318561112078) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154452519) (lf 864777999202385950) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 125357748158536) (lf 1859779) (lf 1859779)) (node (lf 1062975421309026468) (lf 16577593424) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304224686273) (lf 9445732846229017837588) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 8191201133424225517600) (lf 1204363)) (node (lf 97318121824393) (lf 837761898996252712) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023109831) (lf 139654889193596) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255299691) (lf 999876092217769992) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014783430647814) (lf 3244363) (lf 8191291214212866113584) (lf 1216014783430647814)) (node (lf 1080969475564880040) (lf 1135009370007896122) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 131956429430990) (lf 9372026939125384740892) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577380161132323242032) (lf 129751499767816) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10805780629) (lf 3391869) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 1135024763170685014) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 806222407751811080) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 1153029266142658628) (lf 974935) (lf 974935))) (node (node (lf 10625756950164884652056) (lf 954870333587488792) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 102265185058846) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 1071955127537877012) (lf 15101321425) (lf 15101321425)) (node (lf 140204578824415) (lf 8781650056275731136526) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 122056528871456) (lf 11074084997)) (node (lf 499761) (lf 810743599766863918) (lf 499761) (lf 499761)) (node (lf 13490495625) (lf 7822176177757792567324) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 6936642379230459625480) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 3408215) (lf 8781541995173441486908) (lf 29139004497941)) (node (lf 64325524299797) (lf 1116998270033264704) (lf 64325524299797) (lf 64325524299797)) (node (lf 14295916693) (lf 9371954882630858309662) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011597390000) (lf 738671712144752660) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1270064576834289682) (lf 10604339230) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 1126004373065261234) (lf 1035953271707844708) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980336797) (lf 98415821291534) (lf 16980336797) (lf 16980336797)) (node (lf 8523849851) (lf 15838838892) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671624773784) (lf 1144021517937393688) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268019740704) (lf 105564793733166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101206689) (lf 1062947929356861476) (lf 15101206689) (lf 15101206689)) (node (lf 70927023743041) (lf 90169885884436) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 7674728330355460833316) (lf 9597689991)) (node (lf 61026049777679) (lf 1144009972192886830) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 7379535384781250838556) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 6493992579054663139336) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 8781713136357328388164) (lf 7822230220957683957892)) (node (lf 417815) (lf 1080973871060746312) (lf 417815) (lf 417815)) (node (lf 14430134471) (lf 9372026952319524274228) (lf 14430134471) (lf 14430134471)) (node (lf 2023651) (lf 10738565152) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 14362435670) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 1135039056821846128) (lf 8389140541) (lf 8389140541)) (node (lf 53332690001951) (lf 135802974732358) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 6936696425724523053070) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 99517145063587) (lf 1026906486276390940) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197630113) (lf 138550948364346) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930162274341) (lf 1112497972765573188) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002337) (lf 9445615752638705991700) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 92919001325703) (lf 3375425) (lf 130852890460196) (lf 92919001325703)) (node (lf 3288719401) (lf 1116991672963498036) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 9150539909450900865052) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 7305757404690416893960) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1253401) (lf 3482023) (lf 130856782774366) (lf 1253401)) (node (lf 2023615) (lf 1080980468130512980) (lf 2023615) (lf 2023615)) (node (lf 15101239497) (lf 9371954905720602493000) (lf 15101239497) (lf 15101239497)) (node (lf 7852564565) (lf 891809492638416944) (lf 7852564565) (lf 7852564565))) (node (node (lf 999887088878010510) (lf 702645114081869848) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1135011022429913244) (lf 131951596797976) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8265145767599913156766) (lf 140754065391744) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249050813) (lf 8191147080333092323342) (lf 17249050813) (lf 17249050813))) (node (node (lf 15503532199) (lf 954870333990141982) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 139651399532616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1071978769118249054) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 6493992592248802672672) (lf 141303956119745) (lf 141303956119745)))))))
set_option maxRecDepth 524288 in
private def p33485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9e390873b06621454192832b05e20bb404991b105ce29944c687c101ce2a148c889f285cf003c00f87210e760c9419880dd06560b9c5548995154a21fe06191b285cf003c00f87210e760c9419880dd05ce0b9417182f105da024c3e0887f01ce46d44fe9191161121fe3e087d506620c2417682eb0e4246fc4d889bd0e920d0c3d287a71322192c33884dd0af626243768983068e0a142e281950772181443f91b7925623928dac0e7018646d48d98aeaa36b1d243d3857b236627e28d8c4590a912c1658287cd15512c5654087cd14c92c4622c87050e121c2c5888b1514dd2c46384870508b22c4458ac4f50a9126764ce8af71596076c03a8e6896231c24382894308b215243838b1103b61c2457780210e16003c0f7801f002e143c28580dd1342022c56780c300ea38f213bc72112860bb4184832b06622c5413b850509de14045678aad13422a4c5868075070a0d1c3ea87cd0f82066c58c8b1f164604343a488410f4a206433888831b3b3674526427792862c54198832b06120bb4175872104ee26745778aa909f213d45658af300ea1f543e687c103362bfc5828b09021a1d2442083430f4a2064547867111060e141a38a491b3b0a141dc4b15864a0cc4195830905da0bac390898d14ca29bc27c84f514ce29c403a87d50f9a1f040cd8a7b15022a140868749107a0d0c3d2882114c619c4334887105560e1451f8a7903ee1c741744277803e003c192833101ba09dc38e91bf0186367213bc32b05de0bb44a18093162a09dc5568a93236207dc526827b0cda19e458c87bf164509de4a191b7237e030c00f800f064a0cc406e832b002e13e404591b5001e005c19884f9011613d44a18b15236e46fc0618703003e0c9406e830905e20bbc176872108a2024c01182770dc618443079163030e46f43ea87cd23761d243348b5ea37b2b4c8de8a04a3771f343e0886d0e9e2daa58ad1b7003e003c192833101ba0bc417680932376061c58a427785da0bac1a184f5128646dc8df80c30e060c24177809304ee21b459d8a950f7e46c459781f714a219b413d486d85521f040cd8aa102120d1c42182c3103a21b213bc2ed05d60d0c0078017066213e404584f5064a1cdc390894300421e943d386690cf2137437685cb03de09dc3ea8a9b14b607dc8d851bf86620cac1768721132a26b44d084f5237326948c387d50f8226c44de87490cd21e928dbc01f001e0c9419880dd06560bb417581f9236e46c48dc8a9385da0bac54983430eaa1d3c59187b5163d2c5600b800f135a2c5450680c309f2022c56d91bd80ea468a8ddc01f001e0c9419880dd002e46ec4d68b15018613e404591b315b546ee00f800f064a0cc406e832b05da0bac0fc91b7236246ec8dcc4f5237226448c3874f068546e606191b8a3770bc417682eb08b211440498a9306861d542be85870b5205f28dcc33105da0bac00b800f09f213d404591b315a62a2c3e083430eaa2baa8dbc3310656005c0078aad132a13e4061808b236b2a948d9c0751c8d46c638182a906120e141a382e910e2208443381d7058144ee89d911ea35f081c3368612a35b1c1439d51ab873e1d248d387a694bf297c11a8aa0a3531b9c18351a788b2114404980230042005c007857f01da06b40be51a58e2a0b628d1c0931c5205ac72251a18e460ea43d387a90dce09941834277801e008c20589a515e62c9c5388ad307f6076c13b519f817e3eda8cec17d0afd466e8cd87d50f922b0a8cdcab10f962cda8cccabf0faa2cca8cbc4130c0d46563e68b2ea327207442151918af6061a88cc2b32231463e15987230eaa1bb28c6c1d903ae29d28c5c1d91569462615882d485b30ac416c5187934a26e43e68994a30b01d449a518396220fec57751818246022a8bec09122fa45fe1228f06a2331d5488c517d81223b9a8bdc1d9042d45e6472892b10b145de49588bca2eb1d243d24e639c3a38642168e1a84ef01d4731427584ea0bec13b51738b6a047c0a681c4a2e30734105483b91f220ea169c2b105a545be159874f0681345637185f499930acc19e45fda26a21fa2fbc7250406174c30743eb8bee1b5c2fe43e787d60bb41f34cc7999233143dc8cc69a2733cc68987b51a2945b60a88047012945ae3f6839f0f4d45a619682308297052c8b3c091008602528b2c3db07920c1a8b1c4e10845025e0488045012d222e484888aa2c30c9c11882fb07c5136e38f84daa2bf010c0ab8094a2bb011c205442587e610928adc091008e025a8accb6716661f0455f5157864e0cb40e1515583fe184a116c22d05de08ca076c0ef01da15fc22c802aa2a7024c0555151840e172c307514f812602a40558089010e03ec1d3832d223545360488096a2970fb42ef803908014526311845ca28f1ac424f51458a621bb2431c91b10c5450e12b809ea28311ec24e513f88f21a0289ec05500f144ee36888bf2273248448148939232224a89bc2e910ce44d64958870a267088c044513180b6027a897c6a3225b11e424e511d87561d2488e512b923220aa894c115060d449e48c8846a24b212448d882ca24711ec0555121889e126a46bc8d911ad447e25184d6a23b1c8c2bc87df0f4d446e39281ff060d44661d28342a22f121c05751158e4619e4889c2070c2944462e385e2a21f01b4214510d8b8e1812395c7190e55) (ReplayFast.packedGroup 6 0x14444c680e910fe1cec17582ed0656299458a87d50f8229ec54287490dda1e9433485d490ff1c7c39086d50e0a2c5454087c90f6629ec542839f0f4a1e9c32586690aaa29e488f81f9221a21b6460886791fe23aa2fec72108b21454198873b0e0a1522186c2e514d6134c2288023002e003c287850b0116108c204898d14ce01d45228a7906720c3453a43398e421c1c56d82ef0e750c361fd8e8885cb1c8438583250e750b8e39089430046008400f8017001e0ae4171873b0e0e1c2420781ef0672143c28580dd0116267417289a910fe2b5a172c1db05ca0c344cc43398e420b8c39d87050e1246c2186c0c31f7d0b961fd906285c7250c18682b904ee1c7c269872108b21144049801f001e0bb4178832b0e6e0cc4171850b0a0a0374172833915522ac44ca80c301d217f456391b10e921e9c2aa857f223e05f445e8189104220f408445fd89a61164228878b0aba15f47f9433989a6008c00f8459096a003c15c80dd05e20bb4175871f0bfa03a44368af309461c0c06183390dc6219c54a874f231e2cdc3da8b3a90cf1c0c18682a90e3e024c1a382c31eaa219c41088bd223e15540b5818714090ce618682a906861bb454a85c5068e0b0c43383391203208448086d090db03a417882ef05da0bac186871f09a6066c3ea87c113622b3c1a1886d15fe2c243348ab890db066c074871f0e06030c084886d107a1e9c4108555117a447a567c0e90e3e1b8c56786110946030c208810909b22b2e8bb883c93631f04011801f08b212d418689b10dc62b3c38180c31596463c8dd4acf960a1d245844acb8f9a066c18682a90e06030c084886d107a1d244108b55153e21c40fc8ade93631144011801708521f0400f8459096a0c3422d802106861bb42ea89b10afe1e9c56749b18f9a01cc049817d12ee114417387890bca18fc24f844285cf116417345fd8046007c22c84b508b611440498021230e26948dc89b085cb09dc2698023003e11641718505096a142c198873706560bc417682eb12860c34390845b08a2024c01080170bfa10a456982e5230e26944d8c7d50f8226c44de87490dda1e9c2ea857f0c7e05f43c482e782a6152a172c2ef05da0bac18682a90e3e03a45658af305ca0b9c58287c1021a2c2441e874910420d0c4388a8f15bf0e141744ad395522654565c4a30e06030c074810b151720fc40b8a6f916a12e22fec2e30a0a142c198873706560bc417782ed05d6250c18682b9055209dc3908021001e29bc0f785fd08761844371834315162aa44ca8ab50e06030c07481db02160b14549c881107d2a2e00f800f0572037418684d308b2114404991b901d22a4c545857d030e2b2c3e08acf96121c0c061886c9597116426984510afa2bcc5938b3b140a030c0ed85671f792a4e5498af3164e030c0ed8fbe95270c34154819b0faa043457f8b41107e1c0c06181db102e21a41624a6f8042003c56d85cb086a07a42fc45fd89a6008c00f8459096a003c15c80dd05e20bb4175802103de17f453791b915262ae430486690dda1d248cd919516bd2ae617782ed0f4a1b8c3074a9388b21144049857d030e2ae43e08af31526281255ccb09142a2a4e06191a294df17fc17782ed05d61844371834314de26943ea87c113622a2c4de4a6f861a1c7c0748acb15ee2c9c38180c30faa21b45498b408bfb007c00782b901ba2aa44ca8ab50186076c71e42e386620cac17782ed05d60ae413b871f09a61c844a184510046008400b800f0116108c171850114de03a42fe8075148a2b3c55c8adb03de2b2c55a4acf80ea114400b802308460bc417782ed08b2024c5678a930afa061c5698adb16561f045ac4adb8b961842569c2b90042003c0f780931c6a3a64734816b03b62822567c4510046003c24c8acf0faa2cac7478e950c2210b42e5840b1d112b3e15c8021001e2d3c30885cb03de2d04565c1db1cd12a4e17782ed05d60c341548a8b1656066c3e6810d16aa20f43a4882106861e944388a990ce20e1452b81f705d12a2e3348612948b104c74745fd861a0aa45528ad30f9a1f543e0819b15ce2b7c575874906861e9454586690ce20e141a38adb148a07e414282e90bfa0ee2537c4d308a2005c0118423132a461c4d289990faa1f044d889bd0e921e9433489ad0826461474742e384ee134c00b800f0662022c195894305721c8400f80dd0a2a0b8c49a4881924221a2171c02309a6114400b842305de0bb418682a90e3e03a41718acb155201d417282e7021a20f4410887105d20e2c1c2838916122a3c4fe857906131d543d342e785e20bb40498189032205f44fe42e583f207dc57d8a490c2646bc33c8aff0f7e2c22171c0c32366255a16fc82110e20ba213bc7211286007c00b800f16221cec198832504ee140427a850b01ba2bbc53789a1159e022c43f42778e422c4439d827705c60b7c192833106560c24176894305ca141427c8aef14de2ab44d08b0d0e06030c54987cd0faa1f040cd8347163e2c6459182c30e9221a43d288170ce222046ce42e58e422c4439d827705ca0b8c192833106560c241768943002e003c04582e709de29bc55689a1161a2b3c54987cd0faa1f040cd8075068e2c7c58c8b230e921e943388a4d050a0ee410c89f39106244442e42e78e421cec1928331003e003c06e82e714e22bcc4d2887f15a5)) (q (ReplayFast.packedGroup 6 0x1b3c4c38983131226b44c8831b03ee0e3415587311216208443888e505d2181c07180eb082213a44d046cf8e321b3c4f789f1141a27d447581f7071a0aac410899d11ca038c5798607082213a2367c71901ce286450f8a43153223ac0fb83931042267447286cf0c092866073831d0e320aac1c7899d143228cc0fd8b0c933b0c7438c88eb104221c417481f903ee295a475c31d0e322bea2fec719147226e42fe8a5d153e284c5aa831b05560e3c174887110ee208440d890b11d62672577caef04ed297604981f503f207dc5aa8a5d0cd20ea413d4aff86361c6457f4b4f84ee2d064bb87c712a52cae47f885e963f024c2bc817e96330acc3aa8342962327ac3e189e4961b0ba4438882115f7242c3984af381d2039c5004aef92ee1f0c4b745fd81d2039c58f85fd14252b7e56387d316752a06441890f9222243a528c35715ad28fe07480e7161a17f45024a35946a2cec3d78b36946b1f143dc8b6a945f024c14c8b04945727743dc89ec933b1cc43618604931b2cbc3db8b3a86db08d452842e784ee1ca422c801f001e0db42a585490a2e0b9c0ac814d01ba1c444c6831f07ca0e7c4cac9630f7225ea4c6c021001e29ec4c687cf0fa62af45108995158e1d242fe878913ee18fc0c981ed23162bba4c6ca7b0042003c51589a515622cec3e887490bfa2cbc3c48a050c7e06440f68b2703b22bba173c2770e520db428b84590a92152c0488021001e0b9c0ae899d068a0dd40f48a7b15be1f4c5328aa91442265456381d7018617f47d4819313ed0b9e17387b912c50b9e22c854905ce26344b149bda32624524c6d16f0042003c3e787d3131a1b543a48a3d137a2b1c55083b903d22bec542834d15e526368b78021001e2a043c0898d157a18fc0f68a3f05b70ac416d498da2de008400783b903d2263458c8a1f143628d4512834d0c7e030c5888a2e96330ee48b78afb15e6252c1a6894e95e73edc4ad80c312952a068b787890e221c34579898d930e2634540899095e7008400781e915e6287c50d8a25145e0d340618b1183ba3eda579c94b129e2a061a68ad6947f008400781e9155228844ca8a8914ca462c061834d1f6d0db613b84bd09921314263836d1502054c57387750f0e28fc0e24a7b8f721eec5584a3f868a0084007837306d60f4c1e181e904ee45f453d8a3f0f722b7e5798a2a94f70a343e78a2a947f45f40498adf04fe2b5c53d8a85147e2c16338827495bf287c51a8a3d0e461e94338823514312a06010800f160a0ee40f4861316221f3c3e287b9150228e450d8a35147a2c643a48789162a18fc0ee8a2e9503008400781e901222a0457d8b191dd12a065408ade8c270acc3094b198a8e45bc57b8b1913992a065408b6b069a0e7c6648a9e96330d4c5314afb83ae463453d8afb15092c560488ee89623008400781e91456269454a8a7103ae0d347db8adf017e151c4ee4b059572151c8b781bf16222ac458287d10f762cbc59d87230e920eac3c486a50f492c468b78021001e1f3c3dc87d3158e288455e8a8913a21d241a987890c7e07b48c59056960b02445158ab1152a0a2c1a48efa95ff0864398881990be23fc48943b985620c7c16b436d86da1164048815d0a9e45bc0498021001e0ee415882db05ae07b417682f1063e05f440c87cf0f721f4c5638abd15f71d2442ec63f0f1120664ee8a95026228121dcc459012205742a7916f0042003c0f483b9145629c44d289dd03ae2bdc8cf43b98042003c0f4916f012205743e787b90fa60ee457d885d14ca26544e88199017e206257dc749150a2bdc56b485d87ce45bc048815d0f1221740eb8aef0b222bdc7db905502861ac44f24af786c20d344e74aef81223b4242eca7b150a1a94391839f0f4920660488ebc877302440ae8987138a286c0cc8361017e3eaa1b6c09115ce151c3ba878706da261c51589c50fa606645108373143602fc75e436d86360d1422d802300422bbc158837306da2bdc4d28a95156227743e887bb032e0e141458b2f16760ee439188830dda206442e8afb05b20bb43d2866907d6175257dc31b0042003c0e981ed0b962cac0fc821695ef02443e9899513a2066476f4aef868a2bcc3e98ad714ca0dac5774af395ae29c2577c7cf0f722b5c5318a7b150a1c8c1cf87a50ce208d451f4ae7868a11642a78ab915ce0dc456f4ae794561f1451c4adf95ae29c43e28a8095af0c6c38c82a90dee075c569c73105822b3e440890c95732ae459b87c715612ae63e287d3158529e60778a75875605f2533c4c901bd060e1ce817c82ff05fc17e8182948b1c8c8d549b18946207445c84b88bfb0eac2fe49a996661164228831f07ca0e7c1ce8b670b0628442b08193066e407a4cec459012205741bb85489333003c00b8088918316c42a5487f8b621522420c9111081184e1cc833c8bfb024c07d9190861b0c7c38b82b1061909de13b8972861b0dcc26482d685c702142214277928611440118017001e1c8413b84d305c60b9418685050a121c24280842314ce2634045873b14e201d4177832b148a299453c87d50f82184c53d866915090c3617282e304ee134c390894308b21144049830d14e217f4383873b05da0bc41958a65162a1f543e08a7b150a18fc3a487890f4e0b9c8ce45fd85ca29c453584d30046007c22c84b50e42116c0108a750bfa) (ReplayFast.packedGroup 6 0x3c40e832705360f9c1f182fb10e206cc28e91610456110435f863f03e121c622c854a903b20748ac41978a8e065a186c2fb045506d64c687cf0f722d8a0cbc70f22de038c0cb81b512e61c8c18641b581c606d48ac88218e420c36197873a836b038c19381b504ef1c8439d41b5864e2ccc54e89e716ce1ef45ae829b07c60e740988a10832f038c38781b5064e45bc0cb874904ee2a5459d87b7165e0a6c1f1839b06d909de19387cf0f722d8c14d887107c5065e38781b522de1e241868a2b032e29c43dc8a84832f45bc010800f04ee1f3c3dc8b63154218fc1a781f1032e2d2a13bd16f0042003c54a8b3b069e1edc13b430d81c60c9c391839f0f4a0f8c14a86a512fe0b0e3e78962836b06d453887d314c906d640e87490f1245bc010800f036a2a5455883470fa209de597863f03e2065c59341b5a2de008400787cf0fa62af457b863f156a07c40cbc1dd1629062e06a854a81c709dc071881f1041038e13b88210586065c071818b08b206d445a8843061a03442a548b58f7228f445a8a85068a2b5a472c7190dea447c39888bd8bfa22f20dac329073e06d41ba83e4836b11640da48b5a2de1ee419483e5073e21c61cd8a5e90df085c174913510b10b0e161882181c6258a161c2770586207e3e98952903b29ec56f481b950a031458441b5836a2912161c18b032e038c13b82c3148a2652161c18b0366038c22c81b589e2152a0cbc27701c62ae451a839f03160ca422c854f03662b9c1f240e3831609dc07181b50586151440d81971681206e4a5809102ba0d1456b8942858713dc28180bb01a20b0c37a86f714d50b0e16187191036289450c8a2890370b0c4a582a90e321cc4486881710d2075c16244d5903e21ba161c31b0622286a0d7c2a90585038e0c584f70a0609dc38c84d5138a27544ec831b0dea1cc44858821117a038c2aa85a9223e26f407589c081c7206c4c4818b0a0613544ea84f713b2128c13b86f5138a0c6c38c850d13a61cc44868817116a12ec4858821117a2394071811f13ca26744f58b11103a104c3d789e113da1c94334839f0f51038e27b89d90a06275407181ae903709dc26a89c50636062c28189d50dea1c6428689d30e62242c41088bd09ee2764095832913ca2072071c0e3022e03bc88f89c102c621c20d7c50d13a613dc22880170046108c40d81ae91cb062c2868998835f04bc8d181af1381206e039842f086604bc2df8fe089ab062c27b850d0a0609dc26a85a9035e06e45a0881b0e32250c49f895f12a6256c4ab831b01d6128c3dd86f512f61cc44d0890b0cd220844b588bd0826136240dc98312a513564c4818b09ee143428182771466206c26a85b111c9268639187490f4523960c6895f001e008c204895b12ae1b3e075871901261bd425184b91166208445e84d9135a26820c6c18d12a513560c582770a06143427b8a1f0246003c01184090d9e1694472893f0af227bc26a8aad0f762c8a4f7cb090f762aa2472c9ef144215e43dd8a3c89ab155422880170046108c49f857909aa2bac3dd8aa489ab0c6c25186f50e320244398890b121a208440b88bd116a135425d842f1cc51b3e38c809302fe27bc4fe89f9140227dc367831b0dea1eec3988a1512161c8c3a488210f4e1e8c47283a90c9619a44f88a0d03ee465a50fc7190126287a40dc989031613dc28182770e32024c40d8a1f8b3a05fc4a1831b10be27f437a8731121a248450084a314dd217e048887102c63b2240dc18b065228cc281800f003e037c1b9861307ca0e7440d8a1f026227ba40dc01f001e062c28180df05620ca4388837305aa074c1f2839b07ce09f44c484f704ee256c18d87190dea1cc44868913102e206c45a885f0972085c25181f7149928ce0c58503145f11642a84a1989461cc425c890d141f248445a49898316262449d49e589461c644ce841313c21c944de89c101d6447c2aa856713da1d243d1916b0cd227443e889e4937b024c0bf80ef0af205f44f6839d0f7627424d6c0eb02d6447a4d0cf63085a3d824cec09309b21354075855502fe27024c4c503001e008c286840909ee114400b8423012602442da85b10b3a05fc0a18ea91db23b5c76e8edb02d610b44fc481d93d61f1c4e84197812206dc1b8815c8317065c0c5897a85cf26f4085418b84ee062c3d78976831724d417389890a8a09dc38c831d133a210c0c581890362252c37b893b127e02fc073881d0211062e4c4899d10860b9c2a28093127616740bf894b017e062c49f499d85ce151400f800f01ae2624173801f001e151418680d88317062c438484385620dcc18f871105ad2076421881d122a1cc24c8c72515b526264a9819704ee0e363dd897a832f0b9c13b81970719261e060887093071f444b7497f953623ae11a8a5a8d9f27dc3e88a0e832f16d40cb86f50e921c8c2ce85410f4e0e941d48a8f046a29220cbc607163e1d24391801f001e16742a285410f4e03641c183a507521b3c0cb8983132204c44bf419791d627dc4fe89c1032e03047d848eb91d606440c589d091d721c447589cf01822a3a475c0e7055604c418d8719139207dc586487181263d240b58fae8d9f287c4f781311389181e3a487230b3a45aa2fec92b12150e3639182e704ee1c645a7839f163216d42ce8b1f22d61ea4372864b15de28bc33485fd0de2))) (q (q (ReplayFast.packedGroup 6 0x161c27b895693f306240c68a1293ef1b3c85880ed08b211442c189cd140a27dc3e08a148d9f03b422c84510d9e160c4e846cf8b422742119c6cf158503b64fc898301da25bc4bb87df046642c24fcc9830312024c4fc87dd0fd22b0c59b81950d9e29e450949f9a162260c0cb897693eb13f440349f19f0227be12e90ae93db024c1ce80fb02f927ae384854893cb146c28a87e313c31c2441040ed81da254a4eec45908a2024c2c1857d09c6060a4e0c39f0fd60fa24c1c9c10312024c4b1898313c2279449a8193127e27741ce83e102fa0da4180894f04e208d44a349e593a2260c4e0875d08b22794278854893cb116422891a7073e15f24e8c189012605fc4e849e193821d744efc4590a9d260e4e080930312258c3ae845908a2254c3e680ed1306066c858880702fe24d427e857c938327042ce89cc938324fc0c4809302fe169c0c489c1135a254a4eec09313b30bc4176817c935b024c4d649d3870a0e2c4fa9119142924ae4958928938316744e089d1927e2736049816302c23dfa4e0c18901262c7c0bf85a121621ed44bd49bd8a4a05ac09c481d85fa0fa239dc73b103926e60598138936b20b4444c91b111126b61ce83e905e205f24d2c4c90a9526761d38271060205f24c4c897121220ba4c3c093160903b60c480230042003c00b84510126260c0bf857b075605f40768963033624d24c1c93f032a258a4abc93f032224d2434c123010d1cce06181ae8d9f2cdc0cd89b885ab1c643994197832e16d40c6c6cf05aa065c0c6849712ad063607182d5032e2624434859d012605fc2a2818c90d3065c2ce886892b703ac4724869812605fc49f81970a8a1b3c434801f001e24ec4ad89570a1a03644c389348d9f21a416a819701c6024c011800f085610242da85b10b3a15140bf8989031a1b3c4c1893e8d9f065c2a285b5012616740bf80e305aa16c44c4818d11d621a44b9800f004610ac20486cf13aa27441fd87bb13be27b431f874922320fac42e81e306f106360c6893a93130a6c1f387870d7d06360c6893e8d9f024c0bf800f004610ac204801f0d9e27f41fd8a0913120ae406280df1f611b3e36783fb12b5217e04980911dba05ac75446cf92b623ac4b9800f004610ac204801f10be02ec06c80df0d9e13dc15c89892305217e42f80c512ce262631f83eb03c6252a4c1d029012605ac7b042818502251a438d0a1212e10b484848698a82065a1c6c953071a25ca40fc1ff0c210b5616a896e9037007c007811f01b10b560cb854105a9181e1cd881e85ab08cc0cb860701c608cc19381970a8a116c2288023003e005c00788eb10360ac43888373108621c48b782d501b2143427b81b90c86108c1f383e50f120a5410d82ff073a1b8c3088a5f0f6e21a240dc5451306024c00f800f01be16d42ce817f13121edc40d885f14292626049817f160629fc50880c510bd260e4f387b713d925fe17e812e90e31c3419382b106e6078c16a42338466065c07188eb157e1edc4388ac691a703ac25184d890e344744fb91191512151409889d08467065c07187d104661c8c43885b522322a7458f8a110a8a260a434c01708a210940498ae316a62c745088413206a05847c9483f8e4615cc3d382fd09d108ce3df87d101c623ac5b3419781c6065c11988eb12fd207e0fe829504e108ce0cb823301c5205e00b800f0b2b04a40434233864e25bc11982c38e4246b2119c2c312e5065e0cb80e30042003c40f832705360dcc2ca86b70d7a18fc0f889ad046516560cb8787032e207c1b9837506d6038c14d832713120d1422d845908a21afc244899d03120f0c4d6822d0462074c18181fd03fe1a1c3a487a70aaa152c4da8507102e273c53182a90b29205e15589bd1296165618886f7058221a440b883f11a616544d28a3f017e04224dec9dd139a165418886f70582220446949b588a2126a4afc2a90dee257a4d6c4511353110424d499d81c6207c14d86bf032e0dcc193845b08a2008c010800f07d20bec1cf839b045608c434381f108821c342e585f3098a10224ccc4e10afd207e40f8988932b1104118498d897a1bb24c4c0e311d625ca4afc71906222b4a1b6c1dd1b2106d61d4867103fa09ea0cbc19705ca06d4071895f036a065c07182b106421c4416b916f103a0a6c1f383e3073a0e6c0a68a5f131a26243dc836c931b2a743dc8a94931328444c1c13113cd06d6071819705620c8438882d503c60b5c8b7845b08b2190c3c484c90e92152c0da80d1029a0b944bf8a9d135226d20cbc0e3032e23ae3908871865e46b220ec3a90d01065e4b9898310e2065c010800f083a07c4475498390e2065c010800f11d6260c0f8497f92fe2cbc5ae87d3157925fe8cc897f0f9e2ac2475c871032e45bc07188eb130625cc20ec0e308b6116422881b512fe1f3c3918749083a2ac24c1c0e308b611642288b2f16ba1f4c0da8abd0e461d2420ec54b064e0e7c3d283e307ca0a540d986810a3a145c0ff841d15b523ae4c489830f9e1f4c4758abd064e0f8c1cf81b49307116c3218a9d14fe2d144c18b5c91d726244bf87cf15362af414a88ea9313116c3218a9514e22cbc593898383ba0d34318905892ff1f443e98b2e90bb1c3442e496b85f60bb4118487190e2038c4afc8b512e6207e40f8962916b0c9c1cf829b07c521c60cb80e30042) (ReplayFast.packedGroup 6 0x121c05549f78dc227da4d6c3f113592d8e23d8a0c96bf1fbc47549d38712274a071c7ad01c52d76048915e91f30fc48ae48f78cbe15b447b88cb91f2232a5acc43b010d2d56444882496a7013426685f1081d2d3e23f845c95d714bc5754b4b87e610d44d64b2388fa26620ddc11b15a6089c10f899d164606ea5a2c44d0a952cee1319170966f098c18348fb919a23ea599c3f1098a103a597c78d0cbd2c9e242852b139b168c4e64b23933a024c1e38295060e019c053440980820fc4262843f08112c7e1ec8b10963b20944168077013a03fc0af81bc962301845884b15878e09a41524b1180c60c1a500c09114012c3630c865e96130c644374b05890614ac2d1857e960745e410b4a2b81220544515482990fa20a257dc09122d92bde26980ff0a292bce2188490811f430c2c590c0811b0234006808e95df1c343c4487387e21314026840883e70ba4368913910e507ae0f9801303d502ae049806904da02aa575c52d0dd91cde39b86ec949b2934234846b21e92aee0a28eda90f70ba4442887a9093246c4244aad925e2a86487872a94270fc42044415882a08fc509846d1f11105611f8a1308d2430c20a8141047e2a84509846b08be02640a08f110a56167c2a58abb0a9e2ab424d4415847e284c20a846921852abe2d2849e882b2a8420a8093047e117c295859f015a457c24f849b155e2aec51c815f08822bbc8118e8321962bac7ec4aef8496025c82d8e611f6e4004575c3b714e12b9e1fa845c955f08fc5578a1295730fc4026840a956b0edc8644aaf88d6431a20ac23f14262b9c22f852b01262a842cf849f156a09f40568abb07ce126c11f8a131daa356478983b715721054891857d00d213b455785490f121c1455f4ae788d63c42556c70f09da2ab43c44ae38a56152a56fc07100552b6e3a987a694f7334c66587b919a91f761d48272815b024c0ba80ad0b5a14ac53d849f0b0627f455a83a90fb92b4e02f803d010928e60498a38958f024c55e80a88133024404c4ac3866e2f5255dc5ab10552abe371862b0c221a1a20ac57b0cde19a4557841515752afe5f78be70f722faa55ec00d22992ae633886670afa11745598ac90f7213e45604ab5815a19c42c14a39815202b400e8a38956313242a447dd8fba45d2556c79f0af92aa609481c291d324444744aa589561bb24d2c59d13492a865098461153f08fc860490392061b4254ec01b03d9296e0a28a5a94f716e42958a7b0a9120e600e845c80fb246c41c407b80fa000403d4a9987e22a642a44a9b899a130452f4a99899a13045314a9582ba153a547c84b151302cc09e48d5921e2352423c8471232221a542c1fd04e529fe276857e94f714ac2cf81750afe13b451f4a6b812229aa538c10313720674537c84712322142535c15101311b3e29586ce94cb22c442bc87d10ad298e22e8a5f8c5618a43764a5d812602b252dc3af0341295e05983370279293652490e508de4382524c46508c643a2522c103005e290e05980c6947f16e424d4a3d8f42160a51cc66708b90cfe3a7833e946b1174519c3f70dd928ae01d80949453277c0e149b9888a26e2512c11b010d28862db849e943f017c8a94a1b898a152a42ac8f910a928160498a04943314ac2c14a158f3614ac2d08582942708fc12090bc94231c3c3c44a0981222822506c09314112816054800d1409282602f80a8940b024c500c151012927f639387230b0d27e639387230af927de17b86eb0c1d27d60a981c48e6f131c39b8516909b23e4426454d899205642a649f1866e04ea4efc3cb07ba0c1a4eec2b7056a00aa4e8c7350dd921964668864939b05d42bf49ad8096133c204499d82e205cc183498783f24432479c8cd11e51616026840c8b03161422685809307113c22b857e8cdf19bc332845c86131c8c1d283088f4f1c8c3d34957808210fc2064935865e08c2494c73f0e361ec43298790914b0ac4068832305ad0636159818c90571a9c24f482780ee1e5e415891910451cbe17882ed030d1b3e2d1854e88b72294224433d911222a2119c5b50a9d06361d1833c81db03b42da8977046642c44b187b30f9225ec4b79119130e06321c1c909104d08ce07683d70c2625dc4a7823313be06a41aa893f07ae08cc22c845101263ddc1c1816b12e642243f3858287071bc438c83d70c26253c3a087ad026224ec0d98935063a1cbc4868921123e0cdc3b242338c26253c0db81b1127604c449f418d928e08d44a740ed81da024476940ed930625dc0c680ed03120dd41c183e6831b0634076818908b608cc1c1c38301da06243f089dd13a1116e4ef8383930625dc0c680ed03121fe4119c9ad127d06364e6818d1276063c2ce8962831b27340768983031a06244ee897706ea1f841f3418d930615144bb40ed9306062422c8451012603b40c6817f12ae15f41c18ac3166e08cc5b587c113ea42c21c1c18d0312024c22c817f01da11444ab857d01f605f41d1838305f61c9c367855508b6065c85884e112a6267432586830d0e1fbc56d896712f6253c4b986f30e361d1c3cb83170e5e17f62fe8928933b06240c686cf133a251a478c91b11e1267604989f0832f1eb40cb49578312024c0c6817f130625dc2d3819721611b3e049899c831b03b44c181890d9e42c44fb8957031a2b0a4abd0b11306116422889f9139a)) (q (ReplayFast.packedGroup 6 0x408e05a830690f3408c43c413da2fa04f292dc12315a5473623591cca2c7458c2005259966e05e60bc80a8a4af186c43b525580b611b404e525389ca108a4d2c52b02ae2692928c61b1135282650483a7143d493e12b80a0a49b10ec925c48100ca109448d8422a49301941f9843b1205450e2399142a48f0c44396524584ba3d22921c30104e5490629584e1247e11742e88428a47f13843078428a47b153c2a5870f0e961bb2339c52b09c2167421486730af948ee25b83fea47302cc9055237919a1d8a91ac5e50bd61bb2919c39303f618040f9523180a647e2917c02f00a647ac4128823109244ac8fc522d82c23eaa915c4c5086a284a89ac3ef00b60584005913483a3080c2e981d0a44f017c59b8933244d48a62ce8548a44f0484569412d825a046418352258a5616742a5854f098e12f451ac77123b628d2911c70d0be94886292846f10ed2cde0548b3722a5487e19182d6a43b130c8ed521b8246486602f9000a42f14ac2ce854aa42b05e40bd8306966f0e9c59b5213807e017c89952118a561522907c1e1005548361768180a417058c904c5250271481e2d98548a40b121c054520380ce01a418345298a4e14a4900c4b90da322e436848bf8946135c25c8a0f117d0866537819e824b0b7c42c8218822704940898306a3cf0fcc8f351ff90aa20c28c0c03d230147f601f8086a3f701bc18351f788e247da8fcc161137202728fbc169013947d626e84b4a3e71e042688550a37b46f437651f18bde460a8f7c5ef1fb147b60298076a3d7040c03b51e9807602528f3c623169d4796193822aa3c711c40b580a083bf077c0154a0d82ea121450651e1890e02ac4ce8a0ca3bf16ec2a74fb7890e3eda8eec1292001476e31391d98c4a1bb28ebc1e903da17b416b51d58d5e1dec32251d3883609442ff8680a3a32bac376862708b9473e3108876a39b188444d51cb8bae10028e4c89b1191471e4c88680a38b137c25a51c3841a01e28e0c509038946ae23891aaa37f137c8dec0b7096946ee01281ec957317bc55c40e1883626247a440db81c2004406d51b9825607128d6c5ed0bce46b28dac7710dd910162f285eb080a2bac2a8863d08b946c632091af8f022b9e3b88aeb15ce1bb28d6caeb0a9e152c3b8898ca35705ac04e51a7a256462a599c04d0bde2cca8d1c4871411467e21f8086a33b017c0d3817302e224cc042519b8eee1bb28ccc77b0c81465e29f852b0a5e14e43d58808a32b01342f7840ea323203440587490f550e961d287550f5546362e5860e913f178c46f889ea317094c7a45187889e190a43ac86710e946160548067060d460e31186a50c85432e23990caa2fb21342245179807e017c1119175825202128b8c52508b6213c09c4fa9807e1a9411182a1162a0a9c1328fa92253049c894516d9026212c09b516b88320ffc8b1c893110d457e0ec8400a2bb010c06f5159808a02528aac4af017145463cd857ca29f03d407c802aa27344ac04e5135905a0272898c0471665448e38985f4a23f0194015511989c2108288bc81508b5444e5aa8400a21f04a4046510d801a02a2872c0470129432e0299142a18f115c33e50bd87be070a844c8dd11cd416e1ef86a905494166025840ea0ab1e6c4044115822a24ca811c8fb0cb9400601f822301092c7e1e38b1e9fb3012c267840e9f6f09ac8a94fab80a602727d4cb1f01092bce23f842294ff09ac2438a5c94e3014c04f4a4d890201ac0574a4984ae3d2251ec16b137a28e6001809c942b186412b865e930f168c29584830b0524ce10f8227060d2486240806b0151247e2428a7e8e771eb439d491b80be453a48cc14314e124462308af29213121c51c4907890628f2469c71f11a5241638e8986920711f48b148ff8e3a4432302c71d0c090ffe1f683fe88070fb420143fd87da0ff2200c3ed0801135e38f84d691b31c7c88f472d8e321cb2398c7190e61136638f84d88f271c6c3c947958e361e523c7c71b0f1d1e4638d8790882f0fbc20b441b87de106a160c2a905810b1615482c488330fbc20c433f85660cfa442ca4d08c2292243ec48314292116442884490232444408481590fa2052427c87d109d20d643e88349137246c44d400b9236002a461c8d9118522e646c88b891bf23fc46f48dd9242240a466c921123d231e49088dc9147233449948139212204a44bc909112d21de48c8876901f246440748a19232231a368c9070da1227e48286d088932284224489d913e112244dc89d089121e6451844890ef226c22442e990f20ba243ac87705d1204643a82e8801720440054815902a002a409c8130015203e407800a9eef024c0bf4f4988da44c24abc3f112ad24a61ca8928903f1c9440f4f138e4645d22c2c3f10b0922d63f588b49d071c8c8b54e3d8e4a45426cec72522a910a61f9842888430fcc21040a78126029a66ac093222d02be04980ae99a70fcc88747a38e461e8a1a1c2b306850d0615983408f571c8c3d547a58e461e9225ac3f509691ea639187a881730adc05c42d785620b5a308c7250c212dae39291128c2b1c9430a460d8e4a1832307c7250c1d109e1f9842688470fcc21145d587ee1752203c3f1080d103e1f8840e881b0fc4206440b87e2102a0e8c2b503a102a604980a896cf024c891409581220252274c72709d12d4e1f88b528157) (q (ReplayFast.packedGroup 6 0x20d446749bd82d626f48929314a7e3056c2a742c7807e0b1c11281e8a7df1e1437653eb8a5611dc9f553ed80d600aa9f5c59f0b054fa6272860b060d4f960a38161075e040c9f2534f88e24d3a9f3c6ed14be0fdc95153e5923206748ff8faaa7c7115434353e1a4ea12529e2c05508624f129efc5ad09354f169e28910940b121450253dd8fee0712502c17514094f6e19182d2a76b01ac45793b511f6111c32d511988fa44629ecc4e126f14f5e13592b4a4f349e424653d580ae059404e53d38246023289cd13900ed2a760068a9ca7a320cc47d865ea79f006c2fb8424a79b019421253cb8b9618329e4c5bf03894e7623a939ca78f119c0298491278b49d403c53c380be2d9a9e0c05f044e087c4ce80a6a77f0f4c4fa53bd86420b4a9ddc0b5022203729dcc5ed0bce1bb247bc0a922a6057c12888f6a76f121405453b5890222bc45388fb114215b42b4815f09a602bc21482510bfe19829d9c4630925209e12e8826a7630f5c1e986bc871f0aac1c7887aa75f05a499f416782ce3eaa9d6c4650d1a124a97ac46d25e94eae2df8aa8a7531194248538f8c32187c44f51d380b644ac44991d3013d0b3e0f681eb039e0b3c376535b8b4a4d6a958c441007611d4958938ea74f00cc21983fea74b287c50492e6a5eb224c895805b25b2027426992f4a74716c424c53a188ae18ec2a8539f88ea16c49cec43709354e6e02a841aa733167c24d5397905201ea9cac88f11e618da9c9c5bd09414e4689b8732a71f10e424d538d82ea2482481c3f3086a240a9c5c06b27130fcc48153878efa19229c2c52b252d4aae18792aaa70703ac46c51fb80da47ea9c0c30104614dfe23a847709d14df648b8730a6f743dc21690eca6f314ac23e857ca6ef011c207537580a6119c940d28100ed4dce22081230a394dc602a842f00ed4dbe10b936d90321cc29b5c4a309714da61ce818105e20f929b3c69d09292d3e1f98b4ea6cb014c2338fab0f2e4cda0f9c5c703e54d8e035848108454d8619483e4a6bf231c486535d8866123a9adc47709354d662328695092125fe194897f07c94d5e56782c4a6ab0d245e64b8788da4b625b7cb6f170e030c5c7535388ce123a9a8c0b313794d3e0b58faaa69b1e043bc910897272e345c783fb17254d2e2a28bf4a6931e1c3c285f2a68f056406d53458dea1cb29a1c57926830eac3d44cd982b602521b0c1ff01110d76026840e86a70d741b0835319b14cfe029913900f1299e15882b714cd3bee1238efaa67b054c1be533b885a37c299cc03322264cda98fc0d5263d4cde219803300ed4cd6233809e904f119c0298827013d4cce69984331bc14cc63368424a65f36140298d22a2bb0ac415b915ca65b054c995c77f0aa54ca64538490a64f229c2494a3da24e44ac2388a3ca64b213445653238d424a9a70dc05300b6386a990c7250e461a1a98fc71705b14c7607a802aa6373bcc2ef8f3ea6331cfc9598765119a24b2468c92b11a14c5e23380a0a62b016c23680a2a627119c2485311867a1242987c491006e48c2986ce471fb610cc7f7530b8496093477453098dee491a493c4d5124d4c1e2308490a60b119c7bd530388ae1134980c7250e4619f2739c05b00a639ca97fc05300f1338e02480d6996f338c6398131196d478e8f192fda24a26f2811c04901b603641589022a5f711e43538498a5f318642328876a5ef057c269856ea5eb057c2bf4a39947204e2979c03b010d495e2929256a5e3019421152ef89de108a976c05b08354bae1d38272a45f050c91752e981f203bc04352e7810e02240fe812ca5cb00ec8a652e388f6126a970c78d0ad94b7e0ad8098a5bb449c09b52db865a08ba96cc05b08314b5e2378621165d32d61d88cb4a5ab229c24752d380aa1062918c33d07fd20de08181430166032441b912b224e48c2968c087011203bc49952cf8876022c27e8422a59b0b940f452cb8cda081c30752c980ea2bfa2b9c7490ae63a0a963c1fd045527ce01589dd04020c1a1dfc9f3077d1d2e3a5874d08b94b161ca8790a58709bc960c17314b94afe216848ea57b05442a552bb8b72127a95cc6f70e614ade0db837107c94ad6035848122a54ace39f87908e671bec18a835b0e654ac6032842309ee021a957c66f0f494ab61bb88a4a557030c08443bd8f8e0c5c3968a8107794aa6233849124f6027a953c6230c894a963a487a6a4bb05ac292925d01394a8e29592a18906117294fcaeb0ee2152294ec6a5090e1a0294dd26d12214a661d587aaa52f16cc93852958eba1522949c4b523b54a4622781cb930615f41d587a48393071c0e581c925154226844890490d72cac435528b842e4a2c2f1528f82ea070a935c52b24d54a3622b8642a517231c42d528988ae152a943c72d15020eea942c5a122a147ae01791eaa50712f426391daa50349d424741178256045c18351518906454289cd1391045476632486430e96476293fc48502ea02a293ed139114d49ee41a88b0a4f321dc45352778886456c7875135816644d293ac829116149ce295857ca4e31dec2a4526f838e02cc407526d912e22aa8e3c6230d4a09ac24380ab238e190a935c4850afd45c60599170a4d305d453f52678b42153a932c47102d20282931c0190115498644483fea4bf188c341525d906a116a4dac03308da10bc7d589b50801) (ReplayFast.packedGroup 6 0xeac4034df787520e6c4034d31a916229a438c8711bee4cec6978d31085e37a2697c433085a34ba99dc481293537de4388df70e4e1c94215805f084e4ceaa5cc0b3066e04daa5bc42d1e4921c64388df507f210b49998def00be024c1f989dd007635aa2c3c58709ee160aa5ac2550cbd3356137817b19a952c697c88a6a92b1674295815b0a954eb630c92eaa71705240d2456b82c614942b552eb8a4a45f4531523da47a11725dec92125d64ad248dc2550cb921c648d8481090a121c4388f2f25ca4e92438c6b908560fe41f68433085a52544388e8f1e4a43b487390ef0d36017c01d91e90b1a4eb40438c090282229c45880ff09ee4be442b819f0aca301248dc91b08564e2c7978bbd274b438c2178e94a71710ac219842d1d1e3c945dec05f00764e9248dc42b00d6108c212938b29623cbc48d81d3045a0fe41f590f721423a542ef8211177952c6215843329623a7ca59c2411cf152c603584250846246ca49c2451e7d4e2ea49842b00d64ad449083a7084603ec925938aa92710ac0359493249701ac21284232496246ca57c03f1de5524e21583ed08663a7c72d94931cf2186c231858d0d36124ca4688a6a7174e2c0c054ada956152c3c28aeaa957153c2a984c715d552a61d981a0a94f0e74151520f83ce483a8ddc0112375470e02891c3153905e60338178a94b0fcc2218958a947115c32254a180d22cdaa4fc26714b95276035892102e22cdaa4dc7250e4e01ac21453a18c924e843235499887604a4a34549784ce05cc053546981020232569c11b15a54c7623084631d1903e6135947d2586188c24386a50d0603e415186e707be1e9a913c5790af6145a090c081256a099c131892109020fcc02f8093007a51a456989dd0242489ca3885f78e4a10a2040d2b504ce248424093df00be089c2fb8081084a108c4fb80fb223517de11392b504ce098c490848107e64f7c02f809313ba492ca3884290e4a17dc98e5495885a40d2a49d3891d31524632084570a91523e23592d2a8bb5174a154e439c86298c749548d88c6522e2928876a71710ac74a842f2716438a063c10323d6000c063548982462b4c1139259890a017c92c413b8a4a058c09d4ce385620acc1bf4b55886601240f581f1041a009467180df01fe12dc03d8b55274d521e2168490a60f10b49835485844a021243fcaeb10fd4ece2c693b2867b0cf424a54838326124aa40c4570c8d51fe3c38648a8fb12140ba8a5ca8f7005401481e8a8f3113c32354778e2a4622a3ac34306f54a7636a86e30bf146164ce918481f309ac2438623253a3edc34182a10546297407c83ab064e446aa39c4bd0aa151c639380fb060d51be34893c4a8db1e1c0a986ce965f11bc597546ba6c20a9a98ec05f012624cc040931ca8d30444569546788f6507e2209446a4bb11c492e513588da44d28fcc14323f1246e01d891aa75f1be4a0f533988e24eba967c433267148fe03292ce942b11f491f467388fa19ca347c68f14294b6623692d8959f0c44567541b8df2506a41bc02f106d4ade18f92b6a53b09ac94e4685873a1a129ddc03d27754bb623692eca7fb0e449fe532d8b764cb295cc31125714b0e24392c2a3eb14c48fa541386e6504aa32c04714254c7e191931ea55b1c4495654638e0e2082a30c44f0c89307e2c4854e97df30745f787c7183d517e248945d867a1002a2dc4770b5a451aa2cc39b04f1107620e867ca81300fca04545788ea10e451f545582524efaa29c52b28a3168c2a551818876460240ac46707da0abc1568053086600cc24888151161513e02a9336a89b1184218939aa89716c497154498f0e0604894c52b245104568948087022a0222894c06300c244a4499808ca88f1ac424e4a25807a2892899c03f22655116096808a8b2b017c2ca5443828626e2a20c475084550fea15943da64a298aa1dc42d229550e622680a8a86f033401554358a6e1172a15c463285550ce02991f6a47316c424f4a3387ea28ca2e4c56d0b92480625187432401298e0a1923893070fcc240852b0b3a138422e89830afa1524339817b1e2514d61f884c10a6a298aa18c4650d1a1242a17c6ab225950b62bc87a6850f221c448888b225620a4455809f00f20a1c248542b8b1a123a96cc42f25b150a602384c51425509e21e89aca84b472c321541588ee127a9efc05f1f6d4b9e23b93de96c7017c5b192e72785407e05989bc8d0b06b49b0467f8d0a113c33f4acfa82a2b3c984413d866e188409e46778cee19ec22e470182d6407a0d7c701035d508e2af9382a43f1c5c06a921ea84307ec32888fea83f0d7c31a8762a83b0c6c396541b86c607741604aa1863a4d12491caa1124550668bb891c950303a408446f787761bdc540541783ee085aa0ac6f70581504e18f94118e224622a07c0d102b9503619b8f5ea817054c9ff5409844607b277ccf47048a3be2a03c3a90f51491e39f879295032a049235405867a124aa01c77127710ef637883bca803175c25b8402a7ff1dfc2a753fd8e8e1e4a9fdc6a5254d2046190871503c60b6202bc05700b220429fcc39d07c90efe18983bf042d4fde19282d6a3a70c943859188a22f11b48e943a18d564aea11cc3a1199108de11b8239222d4fd63c38644913b222c44e496392ca258c01553f3886e1282973c3a725cd21a601e8868a62b))))) (q (q (q (ReplayFast.packedGroup 6 0x4dbaa88c3ad05394a3e08b918507b24a3aa87c8fb115e50c2a86c58b0919542e12e8b2eaa131a2c87d40138036004c043550780ca109a8eec223153a4772a2ac5b528a934ce69a8d33060d54162dc854ea273014c89c43a188f20e82a58d4b128614e569ca8400aa0716d49355501889a1272438c11f029a13244389484a9ff14ac97a54fd885a41a2a7dc223221d53e6390872310154fa623f880d10121ce43ce91fb08464fa421245c38d66170c2505231a4621242a7bd299037d53d6225849ea9d3131c4c652fb8b6e4beaa6fc06b0845536638d871d0cb52d8e01e8b62956316c455852118b3e4842a66c5a31431478602f812723c14cae0ac85528573083415c48b782b24caa083c8b7020e2cac10b549b8992036a05ac0b5030152162da84c90aa5510e1b5833e95172a2c08453f1829a154a9f3c11f0b6a05342a981bf2826036a20ac11f0992105203bd4df00ed26c6234948a91c3171c37f85e3136223829c7c8fb1235068e2c783b70345234615880dc8c3f187c29188768f271e4c4688596a18f11948635311885a10cc747530b8246260a97cc12309921472935c1530aa5495e18f8306a497164424a51c380d612042128bbda56a081c5de4595807e1652483c5a30a56241a0b9c887247504060808a6b02e5452e2428175015d05ce0b98f2ea18f186432e5083914e186ca464a298b8228a26afc2cb01b505ce0808a6b02e530461f58c1089c71c9c391858082e705cc79f8f05086610b421584e31e4935762928679913623d2271c4811c4235ac125924a84db01ac136417382e63c1220ac14d01b109b627081750b5216042148679015d05ce0b981010b6a3cfc136806700d201ac271846508c2118c20a8f231e52357c6ae815302ea14ac4838307022e431a271c24b1de600cc34d849111560e0c45488890802175c8e1426da1061194230846304da3cec9c68f2884db118c230845f0b6a3cdc0ba8b270a5627f405784e109c6241c13684151aba045c1838153218f0f3c0df5083a1061a6c24888a707da495a45cd36b11722412841c69b0922229c4498f37164e134c27092d31e49187630e938ea0a31f84789417382e6388281ed21f05ae1c442a94127807e049ca424fb587360f8a0b9cf3f02e63ed4985501b8e42146a7dac1010b6a04a40a981c507ae05cc79f869b07f20fac35f931b182105ce79f8173049a3c3a0b9c05f020204a401f8085043a16d41fc8153037a05cc0b8803f1ade35ac97c4871a822036a080c1011f6a21c2521c14502060af45214fb59f6a42827ffc0b500553f461d8903c94df29bca614fb5a1ee092c04b90709cef186423588769cdf1864235889a9a6320041f34b03873e1ea225fc4bf24d5260e264949a90e33cbc080d4d910e244ec8418101130611948574983a10653a40808d31012e260c58182451ffd260e4c190191ffe1a3472fd3112295260e4c194bf0921260e69888a9115622241c1914b274e12dc5ae8fb50206513c4c190489a630fb47288e7b0d1a119430c8e5f1cee34c4a5d4e5f8d1a119430c852b1cde025c72f4e6fa296177c447888b11e622ac1278637091a39bc3ae858927e104068419015210653a4a7a8101012e2c0e01994cd28ba429a423c90503f2041c5814101a9ea53a4841809729ee040233fc2510cfd0406243810120223ffc230914b110e222c44988ab25a64e6c26985ff08c224449ae86890d2e162480d879b218d0406325855520a2024c4d28fd110fa057c080846120923f1c8a58847288504062aa864b27ce1a242488101212d4f9e2ce852b22a21374393879b29ce373c84ec76f0ef24f9a828c6970b22125445481011112452c8244fd1a0a242747e885df00aa040c96754f780d6024c33950c7a18e4542a5cc15f297153d68418e78a9e7137437654f18eae0d02a77c5250ad9260e4d28982a9d3420c85654e78a9213bc40154e38c1610a2a63c145066e04ea841c241210549ae05b91f4a107420c8214101806622a44448401274e22ac1c188a7112611849e2944f25a64e6c08088d910da24124c1c52b090201ac1f9809309c216744c1924126f249ac2a4830105de1f6c0979226a107090404b94e3298e539c035942b26b2024c11e90830ce641eaa73d4c729ce50aca7454e7a856040ca77882511124e9ca7384b7047a525483d54efa89e01ec108906aa98f531c4558383020601ec108907ca9db073c2ea54eb89ba4542a74d0fd134a3fe2a73c23f218919ce1f9867285730ae40f552678a56499aa72c06b09c210a2368c4a30da24daa914c52b0eba48a2a71c2411d3d53863cf875a8ce719cc95154df817a203a433c867122522e645c88eca9bb1bfc46dd11111fe46dc46d52f9844a4be2a6dc78b0d0d5366972913aa9af52c4246524385fa490aa6ac5df201104f6292813ca9a7206439654d185620ad40f754cf8a1a141c2a454cd8bbe4132881c24721153ff6881943f1ff9532e34a897082ab055404a54c98b1a43f2a63cb5d1ff14be6042812d05620ad436d86eb0be607ba89dc1111e7d0896112821d060d017620d84170cb6017497c87450ac644eaa62c0ef060d04461208f0481fb044405a80fca987058c52d54c182b2152a2a6c77f0a9952fe34690aea97b1a5488354bb88c61634246491b8c42246aa4dc2cd268d09be0bd826f149937de6fb8a4d073a) (ReplayFast.packedGroup 6 0x17ca96822782323bca040d2e50101087e1f692ea81033cbc040826704c6087c08c805f091a02146b5958681030204346861907da017c8a98485044e3af476495172975089e02f808122a61214232861907da3cdc9758ede843f0464a574081810204647988ef51ae63b346bb921904d211940408ee107da017c8a984852b023ce20bcc42d21dd05c6242817882334b94a498081a8ce4b949ef8f410232089c972808127be2834442805f292e087c85e81712b090a9636f85f8844f017c08c9497141a4b949ef94990252443c8cb8f41110a087ea358f2f2b123cdc1f68525239e229ca868f4282330464972848d044d04660e98119043e287c133826307f24eec113d25b0233087ca0f82a525ca2cdc08c8223044e35446a692588233087c59b82a525ca046439387231aa2484c90c850d24e5046610f8a1f04c6099c15292e51da22cdc049812d011a04649124b3780be087c05492e5143e099c1528b369da335346acc03f2a5d2cde1f693df030203bc90c8ebf1dee3bbc7688ef12b065602152c21f25ca4b5c0bc82a5044e2cda1e6c2431e190a9610f8a1f079a0a6402f821f01524b5c0bc81d3143e099c13192e50126167429589f9054a04643c39449011a4c7ca89812c879b4b9410f92d702f20a9c04982a5079a2cda152c2a51ab248960ae9224a5af087c96b92e5283e3cba96bd3df25ca087c50f825129de0204a5b92d7052e0a5413381d307f2529c9c3877d10224a74a3a54ef8912087c50f826704c6094497293df29de4b5c215946b011a4cec6b5812ca5af560c7a0958925ad53be972953127be529eac1957c9fff2124464856c9ab3090c6aa42a58486356210fd2e5054a496c10f848d84463bca10fc3f9054a11ec92d805f25ca5634242845f27be074c10f86890d5e0a5c0538f2f02be123445388a11dbe3d0479b8f430b1a1e34a77421fa4b6087c113805f0126112c01e89dd1ffe099ca5380a6854b0a94111958b25ca11ec79792e527be55fcac78f40aaff4b9423d848128d6121422f86890d5e123445488492afd563e01c92e508f61204a35848508be461ca3085d70802222c455877b2b121232152d58f054a562aac7d2e508f63cbc97293df1e82563c12892e508f61204a35848508be564434486af25af123445788fb1e6e4b5c7a15591890211ec01c92e528d6461c2eb8401110e449c242957eab1f4b9423d8481090a4f7c15086890d5e0a741d6958f054a3bcaac7d46b1e5e00e422f848d115222bc44488a308023b7c7a08f371e86175c2c6878d28f21d743eb4b3780be35ac59b558d824251aea5b8f2e966f35bc59b42a5a4264864283850d044611345a294cf252e1e1c95681eb0c7e0a94a35558ba5ca3bcaac4c6911e85561e6b7812cab0b35ac6b78932a8d310eca34558388ca118c79d55818c424baa246c48d2b0252ec2c88f3cab033b94a868edcaaff3cdc7658a631dbd55f61f68f371d963b7c7a08f0f0166050c09e557b9e1e051476f42a580be099c053839d054955e632286490c4a17e25b1c44116c555de220944aa32f1abc1ef9196a17b04a42e090bcaaeb1c9c28b55438b6a342a8cbc5c1038a46448cb850524e150e629f86469b5f0f7c2dd81c49b5b36b46d78306a7770a5c1138123007a017c04984c92a862344a1c8fff277602a40c08123007a14ac2ce84c913f22344499411980be121405481792a624f7c049852b02321674a24808509da00542be845d0c4e1e92aa1c1592a853ffe225918728c21c342fc86df0b9e3ffc1835439a8ee504432441198f0e017c08c8507299e5124a1c55738b661dec4045571915e23ec32d556f89924a5aab6c44d252d4836178920caa631abca98556b8d1212429f7c39d030146a68938a628eeb1dd49f746dd8dba46a2ab4c7892acf1b5c316556582ba154aab1c4c3016e03625aac2cd16a9558602991eaaabf14ac591555d8442086c183555b899222da460c4c9118151062d891468873019421c9440aab310041ff85d7096e4e8295fc461257d555e2df9146aa9b0bbcaa65555911203041ff5553888216c4250555180ca10ec045954f90421472a7fc4770b3e53faaa6c2ed04f546f68f985510ee246f2aa5c30304f55146295814d28a1552622b8550aa8f11947cf49998b4a11d44cc554588e244e2aa1c78728fe4fd4a51862523e617e29d1c5b1168a4e8a571c59f15c55506a9192ec867b0cf4200418f831e066489c553f8f0e191aa9ed12b14e14ea634893a8a5c311cc292816b25c154ee3c393a0aa7305a492a518180ca4602a9bd52f05420a9c1cd916526c119fe2ff867ea5db4bb45c392551e9207ec47f886d284554d61cf868284d3098c133812c84cb099413448d1856e2342a99d39f20d154c61ea82a6aa5f0ac415a81e8aa5b1104899552b8d664e4a9e9c44127a554a6220935aaa4f2fe43198bfc84d309a418355258d5648e2a91cf490ca24bb292bc47524ad5486122900caa3f1acc5105257886e4e8a59dc0e9117d0ae6158925680f7040c03d40c780d6086c3058b3a80f701ec15c80c6aa3b260c07f92ceaa3714342a9524b8d2e492aa8cc0ef025d302e3c58abf0f761f046055517a442229aa84c68d2a110efe1c583beaa2b10ac51f4d5d8d163572a89c2b306f535762378d5d165d4a3ea3e82670b5205d4271927f00d21214947536f8636)) (q (ReplayFast.packedGroup 6 0x2dc402e8abd1f6d017637582f705ea0be409a818100ba01ac50a405d8102122417582f905662d5411b805d16ba04bc6cb810316ee0cdc96f8dd4846f12245ae8b5501020bac17c82b3025e367c0818b77066e4b7c6ee4135826a37fc2428ac6826b2484244846500ba37ac24280a900a22d744908b5501020bac17c82b3025e299c6cb802f020602cc49b8b77026a08da5b8cdcf09120bd417c8555030235ac53f8b5d02c6299e4908b5501020bac17c812f16e2040c5334b55810234dc02e8d2c94cf367c02e8d96946b09ac24386230d4a1a0250fc2f705ea0bac17c8d32916f0ad415b83f3223d180e0ab915c8ba3056c083c78719c502d68ec87810c9101ee47892290c6d00262e880091e5e01ac240868d0c3211949c484e10b3a10ac2149379092217fc3c5957080133cbc03d864b016a020471084651e6e163430188a71142186426488b702c61494004856d028a287c0838f0a916f18641f69220837706ec77546038d1a4ecca1884331e2d02d6025806b09020fcc04980b4899721440cf4009a24e002205ac4cb086a103421293cf231a38f401582fb016a2932004d2210012482a03dc07b0ba309a4792407b80d601ec481807b00d6120421a842529be139432584c5080e463471e82fb030229322a6c04d2455089e2e8860e80f7089c78c8f2f0d1a119431784330066524c2488ecb1de622a444484010bae050c3468465092222ac1c188a900fa01ea202d165232109a61348b5d00ba3b7a06dd16325a501761348b5d044e09a45ae805d1e5e09a406d808108223f642f585e50862024c4d684cf1ad635bc575956f1e8616445b188a71162224c42b948f09a646f40a0854d080a3cdc93b8163295115360498a3481b70174134854d1e7e012c0ac8a67048a3bcc6b780da8a9b020420889ad24ee091c79f405d80ba3c62202c3f102b21e1c4d684cf1fb2101409dc44d0aa1036e1668159135a133c7ec80db0bd21434a56405d84d204ec02e81558086055202ec13b0c4210bc134846b07de3cbc02e803302b21e1caac8887111621dc455851f183e4d7202ecb5504fa1884217846b07de0174443888b10ee22ac28f93a926ba50c47a385890a990176019842f01764e9c20084b700ba3bd40ec946f1e8e041e2d988b680bb1bfc3108033085e11ac1f782450d1a50c42ec8d4f1a964f1445488af114e22ac44d88fb0706129402e944f0972180c0834b5580aa05645aa85d72a3904ee1348b5d04d23cbc7878d6b0126354c09d8a35890a14ac2ce89f9146904ee310846b07de051419b813b1e6d354e05d8f3f006610bc1f79431048e22a46a98d57111239bc9d38db9080128d629584c9097e44a43c08a34827714948be813a9b7317742ec852884d33b4496f91d504d224ce8048243204109a68ea89331da2496c6dc826901024b7c6dec2431d0136e66dc8dbd04864b7c7eb4dbd806210c402a91eb244a208a6dccdb922b6418a6dcc43100aa3efc83e8db91b7a040c8f592cf0706175c8ce88ab16c6420292dc93323aa0914134868d0862486c1228fbea4b3189c1a1522587de49ba90dc055122249d48f54933a3aa24cc8385219885650a2909c4b728c9475604b8ed19da23cba81ec3232079473e227859d09ba072a768c0811da23884216846b00aa3b7c6b78ecb1ad6040c8f592cf0706175c4558b63290e50c47a186891dde3cfa291c52309ad0176449868d0c3211ac1f7805c9bc71abc6f1519d8d5e3bba768ced101023b7c7108f191d9610c402a91eb070622aca188b631e7e3d0c3bd85ef0d5e19228cbcb53009a103c2eb85e90c6e2bac94a5179885621ca768cef312663b4476f9493010210b42358e211d9601548f588250706222445593a715a650ac25b910f9e864e1479b4fff8ef65242777c5b30ef6524494186409da33bcc78c82271e5e3b7c2188055048a3cfc76591eb070622ac5b18f43098a1abc3bd94a3252d378e3bd86489aef058c53185251ffd354689491f50ee92d8e2c8869109292b4e2c886910925289621890d0943f3c7c3c68f1692673cbc96f82432181233e60c9343175110fe12283cd9de64b7c123905684d30204734422781023882003c007047506ee1278f0a81fb0c6c10b408181fa484c21f80fd0102025c78c4121a3b654fa07ec40901fa02046f1411b94ca067a08ac8cf14c503f620480fd01024f7c86d40fd81fa024c02f811507e201044ee41158102378207ec11501fa0484040805f044e21a421f90cc81fb00f402f94970236289456981bb12664f048ce829501fa13cc0e14227822a017c113843f10d1089e08a8b63022a020402f8869291210ac23583ef2056434486a858d0c4226c496a4115a5ca017c113949701023c64020843f0229089e9728ef304d2020402f8a1f044e4ad40538f151e4e010421f808925a2102c1e683a3073a20446a842278102287c02f826304ce04b411394691e2935463c3837a943f11ac1f7805f1d963b7c50f9153090a560479b48cf8ad6213c4674a1f8102287c78c4b378b22124a50fc05f04c6099c113c041087e089a506c44f23a909a61228ef2844f04b404340818102486c0408b5d044d0466049826713e502065068097023209a404093df1e8128369ef811904d2020483f4269a5ca09a2246d4fd20e109a621592131de50206972808122f2089a040d2e50102) (ReplayFast.packedGroup 6 0x704454915b20c610cc019888907fe10041f680a120f2010c6db8dbb0b1a1bfc45388a111522124292856b14c6522c0b185c89b17028483c815102ae40245318fbe80ef00bc03b41c183823bca6c2c4c51b0a3bba0e0c1c10866486483141c1814241e4021942b091e124480485890b16420477981511b1641f4a18869b20fe41341ef8a011b5e0704006802d01fe057c7db91391ee5362e0a886890ef6528c2a74d858bd6179457592969b0709ac82d4b778b9610922fad42920c517362e685f4963b175c324448d887a4d6a050c0a11de50f3625b91288397167ca6040a1a5be2d747df9057028e0f3483f80430166360c0af81cb1ee6097419b80a1224a04da0e5d057028e2c748048091090a05ec8ad914d20c6003400a803b091a39a4081859d0a56117482b83cd066e33245eb8b770a0e533c27d82470e9636140e54d839f7e051c58e852b1b0645326c2d38520f91236215935b271212326c1d0091f7e0034023803b20c639a49db8f73245e10cc2179071133241a258ec52b0086168c0a88a0514562bec50092bd1ee639a4831802d096e014c0598d8302be06f407f80c9107601f44468b1d274e10ac97390709b07014c021809d105a22249d3907107fe11dca8a43cd9de602441e6907d229a00545b84a9b8b4214ac8a8879b09ba4274a7349039206003491545af8b5e415248cca9b1a9524263be9322808724240218f7308e241e4233907108be4e62484c0431ee611b48348467086e41c2021c04320f211bc83f846320e22424035845f256a10dc998912c808724240358043123241c4232907f1f6e040448190629233242421b892125c615d49b14909a0d211ac83f846120e2360c355904d0d4e42046c29009076e11a483c852b1212057cabb8e69123236267df8b5d1de53616834846b20fe360c234907902ea14ac4844d83a0d21184838846920f21694230907108be127a021c45f008641a4234846108d641e4838907f04db1a8c5574043808641e4231846f20e241fc21b912e80873bcc136900900860fcc049846516e241fa136cd8304da41c26c1c45f1b0641a49c6907908de41fc35192ba9b07117c234846b20f241fc2d68d598d46127a136c45f08c2118c232906920f209b483f4043808641c262ec69508ca124a021cc5d08f602640ad8d5910a621248a69057001a010c05494b91f7d356662e847b20ae4534972800d008639a40548fbf02be040c0cf819d0b120ebc8a3904c98bb050404c8ef28ba7080c2e9861098b7058492a438f81ce0e3c9be42c5861e030c1624c598e3a171c844435386a6317462c834918b531761ab834d18b903c607780f10151355e3d78bec9aa7302c6074d4f8c4a175207ac50525dd033e07a80cf22a9352e1f892a28aef454c1d380a88ae315dc2b8845c9a6f1dec99144b38902527207bc4b301ee02e2696c5b327fd34ae2d88d2788f6127a691d29b289934860a98a649a3f01ac240842499c7053408f949a8273212409c4be585ee0bac1188be4994f1f445674c219ad629ac02e4c1f8f0e49aa5f2c2b5056201140f44bcda4f649125d9c14f01312e7e219935924f6432a5bcc033006e348215bc093056a0adc1f993ec96e3188c9514b5584560212561c0810201299615982b114c9299e5eb8bcf068e2f8a532c3d306f1277621a84c5080d270e15982b10f0e054c1bf493782c234fa45bc7ab100508a653281a0826708fc6aa405d9ad64b9402e88b7026608f469141338452017445b8133047a36cc21985d1126e36fc6c2932f0d36094c95442299bb2017445b89c305d60bdc13e822905660ac44ee83af1b4208445d983471769277602e827d05ea0bac1f082b31585270e69182491a4d24de02e827d116e04cc24481011bca092c6d948b7808a017413e82f705d60ad4158823103d104ce099815b21c9180e218921a86a31a6c9e241339bb201746d4827d05ea0bac1f082f905620ebc20490e5179a0d442a3813317ca04bc5bc80c31b350d4615982b104f72f345ea835117d904ce267860280bb01746d4827b026636321b6c09107e2011c4ee413385ea0be40be8161056635ac0998b9f066e4b7c6ed4133a5be02440b082b3026600ec5ae8b9f012e22dc19b8db11baa364c01ac1c7006a44d2099c61b02c2119c1b683371a4e014c7d5882d105e0e0c099893702ae364c081922f266e10aca148dd2926f349c029816105d60be44e1925d1bae26946c9812f02063082099c337028604cc6c992510c060fb42678dd286db058449b427b9b5201746e7836d1a7e058417a82f905ee05f41598b9f066e355411a8b9d04f6285631186a527e924de1598b9e820f0564083436d80ba36a49728937142a299c17582f905660db405d8103025e48bc2e88d89066e2dda1b6cb5505ea0be40be8b5d00660ad415982b11b06119c0b0922d0ba24cfc4168d93041a222419b81e908020db46534b55808601146c885d10486364a533cd1f0ba2349c53382431a45299e5ae8d21006e17446938149056a0ac402281f10bae10040b080b3066e4b744434a15926e0fe45334937926e4b9404882f705f2299c1f880471429299e9729332926f4b9449b8d8b1a56119c02981611f5620bc1c18b5d23d6365250ac9dd245601c249bd2e505ee0be4023809107e227740388237808e48aa09ac2231ab101766d48d6b1b9e))) (q (q (ReplayFast.packedGroup 6 0x7dc07e831b0dea4db22c2c7fd05c910366168eb485a335bc15c41bb8e2a046414d832303764f6c65b903d153a06e4899812e83771c5490f84070e22184c06882d116ba4e842a981b92af631dc0dd8ee904120fec65d41bb8376436208cc613243e046438887150b0a4f6c06980d1081a2d7465c8b9317120d545cc4cbb98c20d546404b93972642da65cc553037255ea55dcabb218122ce9b588b3141e45dc48692d7197232ec3d7872aa5af159c9c1517ba6363c6263bcc771dd1161608c871505a2487c2c28613064632dc81e9159037204bc04081832af64b5a65bc1b3025e088c54e913282330c8c16b811f0231320e79f8f412a1232da601cc0f1806159c5d24119a43e22941918c8327460b5c4d68613019a034c8c492dd144a0fcc8ac917b26764ad40358118a2f755ec0c1917b25db38842198f2ea5bb4564abd8b8ca5af2e4c8bdd0b7205630b47c74c838646048c16b4c798e421c8c4014c7586aa319c6248c3d03ee2062639cc9d19421edc6524c5f98e6317c63a8c790f6e45ea512caaf190628948664c2d866e05846164c7798ee0d5462f52938c8a528c94952d58b0230bc86152d1896a1d6c37652c787e24a6e31f85f2a52b1c8c1cf82b8a5030c6ca698214a4fb0e6c39282070571324e0d980d1025d323e369811f05ad2b7e191812f019a143422194f5093e114423d8ade991705147704c63848e3c2a104cc9306aa318a101c2030412496a641caaf1d11206607e86f110321caa618c6450be530be6178c311906159c6474c318ac2157c6454c2f986230bc2ae8c38a4e701a413180a6a4df03ac472c31b11c949ae27d842509d149869079476a4b7034ca1b524f919a1bc43a0924d848a1d8a91bc74107224acc4968241246d484e2159212a48305ac73b522da5ea208a914c9e50af92d66032812916b14896094806508764bca265c161147a132a90dc67104e54866315845ca4171dec831405788ce0fb46bb878d00ad478e23d92baa3bf05a4aa2464d8c9a4e6a8ecc47b228d36e60b48db8a3ab119c443888b2256224c45586f3a4aa2e1c2af848e8ca71bcc39643958ca61edc1ca872d0bfa1e528e6c7510f45471e351849884f307f413c51498126121c8a451bd8ef6154a53ac06d14e946e617882fd07c9345636a8d14a33f1acc2d55191a9aa410a8bfc6d50dc617ea41cc47b10722d9a8bec3f322f91c063808f5ea2fb11d422e41db83b6010a8bdc337219116ae2d59414a2c705ac99f515fa4aa49ec95f515d899251428aac05b2259375ea31851c8e8701546eb465794be352a082c457222d015e0b084670166050c2c68a63147a4bac6bb91e3109a21443a183950cae20c40cf92c523ee041402b892e8ed7131c894412d811a0224031812c8ecf07dc13f917a8beb07f42fa46c18ece1b043b5513d873a06c40c24ee7889a113c3ad4d17a2fe3b9a66dc34906be0d5c66d4d1399ea344c68b8cf69dd343141228ee8a26b016c897d1f72256229c215942aa25b50ac93d91f6a24b040c8f6511fa3ee49ec9d950c78d2a4f12844c031042244f2840ce8120ff0844021507d8bbe010a10cc16304310f762e083dc99eb1e2c67a4d5988f2356283cc2b7249926c61f789b0a0e313249f350698d3652f2779c69b297d2abe98893a489674cec2594a6587de4732347c4730d1d1c0e2d18ef2839f179c0e7414f829e2992162c7030589241e23b8aae82ef05dc4835063829a52126fccc211bf123de23788f686c308241b0505b88fa490282bc46f27690b3ea6882ce814302849e150558ea21172826c43d10e50a4e1d68292a01305742a54fbf84ba26f27b9c8ab2ad53bce29592bc9dd744ac44992ec9da3058473b4869887621a273bc46700a649f49ae40e180b61e6c24186830cfa09442ff80e09cd316b4a0a4e3d81564b0c8c2421994c616340a1810304310f761ee91b89bff1a348634deb87de39da6a7c031042201e20e7c1cf0c12353a6f2c77b294617226eec49124ea47b26edcfb700d6471a6ecc0330706222c8af92fe86a308441a84dd788c210c4940482b88f220aa6eac67d083a2b6a6dfc441225d36ee22786409b7311cc9274db7887a50a2020c041233d36ce4c48b869b43224c5c34d938ce20ea43d24d8b8c32497268ccd171a2633e668b8d1899eb33e46898d1719e933e63db87bf0f6233e26c4c3a704f134663e58d189a2f1f443dd8d1699eb1edc3d78cf49a2f1f1c68b45f5874e51c2050c129088216fc04680a105e20cbc28e851b0b2b12ac0a5d37f147d02860948441011a16fc250829703fa052c050859504e1052e1cd83a72755028614b92c68087010c8388ef31b12113423d84751ee641a4050900902963efc2fa9063006e28ac2dc92bd1cd212dc21792611b2517d677980a115f64022050cef301422d747df40a19de6010c83880a120f2362423d8f7308ea41a402d91f7105a21246c591e91cd220bc1c191eb085610bc2fa4d899b12010c8388da1085636a62d8849a9b43028483c8da12012010c8388a6310960e0c2d88da9135239a26d4c04320e247ac02a95329b4329ac7794d9f887a28fa6cbc06f044d36562c7878d174a4d046074d93814241e4416934e8ceb19d410382269b232bac8de45c98ef6477a021c0431de507068b9814d19c6504ca42404380864b9473440439de6010c53590088087) (ReplayFast.packedGroup 6 0x2e436c86e505b23a0ca0483e90d7e0e6c34189d692770e7489e808107d101fe0ef84f700360b444e28d6f03be06e403f839f06461fb449d83e880ff006c16889c503be06e4281895706e60dc409d9549095e0d9c191807f0dae14342d985b112760fa435f82fb073a0e6c341860f2a0e275e1678c82938b00ec66c493b80360c8c0ef81b906e60dc4281813b05a2255c28685b10b3a0ac41e08b1108464b7c81e82cfa8d63c6203fc01b06e60dc40ef850305a255241b383230562271403f812305b101fe37183f70dd200fc1678a2f00fd0b4600d837306e2077c0dc85030276162419180ff025e0b347ec8b5d0b6616c42ce820305a20fa41cd8a5d1275271657592d085a3006c0ef81b9064604bc7ec8b5d0b62167410182cd0782162407f82d124e624ee0218e211e5e3c6475a803108664dd20efc01b06e20dcc1918553263e03540ef812f09e206b41eb83c306e20dcc2a780970a562b6c4968f3691ab138c10241df80360dc41b98553263e00fc04b80d5097a077c22c84530a5e02e403f8d6f059d077e00d837106e6153a03fc03f00fe077a257c01b06e20dcca40953b0a06153a104c0f7017212bc28942058e421c9c4968e03041208123c9c30329410826104879302622e443e28b988f272f7c3e28bd884132e943e28bac840b2e5c5ee8131175506ce22a864680370c8c00d820905f60f840d9811f108506ce191801b04120bec1f081b3037208121cbc73f0ac20e5c3c948a58ac20e5c923459791aa165a361c8d50b31161622593e284371434509420980360824421821b0d8616144eb88a5243e22fe5c786f5172d086e3f9821a814f017c05346c3803608244f389c50b0a275c45286c3073a4a543098b91127622fc5c449e783721fe41f349c5914a16144eb8b96917f24c45cd42098b0a275c45288bf0036184c10485d71e1e279c4f98205138a192456f86351e0d2b7e11a8c6893e716144eac23f1e1d24c63dc89308fff422c12090c489fb09fc5c1421b823e0f9a104c5851e1e16144eb88a50c260c8c104871505ae047c191947703c622942c289d70d860e7494a801b07ce27543ff84fd0435275600d83e703a6487c30988a50b0a275c65d88bf13c6279c4f98ca113aa311a4f9c7ad18ea0d5413f8c3c93cf31241aa8c5493c71bd437d8ca093af06cca0745858b0a034464993db007e45324eac27f18ed272e6508c37188e32249378c80939343144e3c23f1e0d27160dc8d3092772e445c08561173524c639585fd27f9229600d88a5037216cc1f348a58282006c90f893107ce22942a9877b1276091c120908a9277322c86248a596ba2292498c11f114924b6601892d175e15745d1408f811e4322496c55f0ac2301a361c32300361b0a45fc01b06460e6c361c3e1191e0ae2342c271240a09ca206cc2f1bf9081690f8552840706b49f741cd8736081415c4119835a060a00dc1190a1a006c90f941322ce154a0ddc06f08fe538a052cc730f861ebc64f401b93920464286811f02460294342839d03060604242916500360fcc1f884428037029434289c9023e0e740c080cd0306121408c850d22ca024c00d812309f6487c19181bb24c232da052c9c90036487c13e820322ce074c36186130b0a047c05288bf039a0e6c4e480cd01a6459c2c2820306460b441cd8303127627ca0e6d21f04fa080c8b381d30d86184c08c85851392047c00d80a5117e13ec2868729138a496c0e69295043730bc2c08f36814b0a54053918880372724091811f01a6459c2c282030232184c90f801b014a0a6c0f1821b20b23b7c56f806b0306103478740a59392047c08c84fb0a1a034c8b38585040624b414c82052a6e4a5449880a5030524c62718c2f1acd24b690f820322ce074c361872904fa30b245fc9c713ae22fc37a927d26de07e44f148bf9396271c5c989d68d8727248b382030232184c90f850d09f6047c2888c8d190e31fc63388bf252a328c2ae892d0d861bfc37d8c911942078c622893126c20ae43d687f70e4a4ff464d8c97125e193c0fc88e90c0924c6633839b046a314a496d16704060464288850d09f622fc94a861318ce24b41ce833725a924b6101861322ce04642888c67117e4a54651850d191a13ec643855d243e31fc08f80bb26c21eb49fe892d141e4daa45fc2030c26459c08c851118ce27a44f3921f18fe13ec643850d191a047c05d82fb039a4d8492d87ad00d2060c61a80eb2846157c461893127fa328c3f08ca10df622fa4e4d1670b0a080c08c827d0c26487c19182b127b60b5c42181d30da61bbc385871525ba143409783c7035a0f7c27d81172aba07d44e489d5194230d46438c91191a319c31a874128460d54a0c876893ab4dbc61e8c4718820d543e290c8939331ec63f8c3f19021f1440c49c593aa279c4e28b9313914b768b382030c2604a4040818323133c3c2068edea2cf06cc068815d012e4f6a649c32319254596359849e83770ac499d806b037610a281eccb91dd33b7c7978f3722aa3c9265cc0811d6932de82c8442914b050481e42038282080c0dc811f207916168ac916727b5080e10181410232487ca8d420382820c8ca0891592af506ee101916482330c8c0dd82d7023e046414c832303764624452915903a60a6c13e858498ef07dc9b74585a43e1614abd8c2d97062e3c5c28b971727)) (q (ReplayFast.packedGroup 6 0xdc20142b9808a2802132c5df1bc108264be81e18f7625d20dccc211be906b62208da8825b149493c41198af60eac07d87a70dca13a206ac4330066014c233863109224aa416893c7114e07dc18c912b0ece027442c80b98726039c16f40a588660b4203fc053259d018e3589461228d006e03180a512ae01fc00d837106ce0dcc1918553263e03540f081e7025e141c27883d3035a0f0c1eb8209023202e42a741198aa6131415881192a0a06e48fd8a25025908163e282d4825b2f5c5d0813117190466226852b147e2b6c46a8553098a0ac48d691fb0d7e2894a93892d21f9018e094801b06e20dcc05280630a0e154a031c07f04ca018c0f381e30111018e191801b04ca0b3403f81e703c60ae410283c5014a0dc41b982b100c6017c588929502321c9c271812d08190c361f883f70bf10ae600d837123d1081600d8265014a01fc1b883730562456410282ff073a0e7c1e08553235a13c42c0892d1e720904781420580360dc41329159040a0b3403f81e70e8e02941b982b1025b154c28384bb02590816191801b04ca01fc0f38747014a0dc41b3837305620ae42788507061a022408c8063252a16046178361078208140964361a2b20fa41cd8f0309fa2e1215cc01b06e247a4191801b014a255c1b882b9175e3d0c5cb8b910f9e2e5215cc01b04ca074c3a38073014a255c1b8837305710c3604089d707d10ae65c28b83173222fc5cb8b9104fe07dc3e2928084cb01fc19181232349086e5d789c10d6e1afc23c8686840718e42e642018eb628ca0dcc72311a9034eabc83ea814b06e403f80a51022034c28681e30a062e6a0dcc01b06e60dc40dc8503064601fc2d980a503c60734066c29b061a0fa2052c50d0646006c1b983710a0616cc10080a501a6080c166807f0e2a284c06685f90372270431c8baf0b9604ec34385b10d79033605280d3040201fc10181b90a06284c10d832300360dcc2d98baf059a02ec06689570e2a0ac41e083910bf21ac415c866b09ee172c2e7893b041647ec5128bfd17fe2fc45f986f11165086e00d8503014a034c166807f0e2a1b7c10d40a5840201fc19181b90b662ebc052801b06e20ac48d2812f06c2079c8ac850d04ca0bfc2e283e884070c8c0dc85b304022ebc06680a500fe006c1b383730d760b345ae850d0b3a26b4101917f17263be451787af179208d45f046bb80360c8c0dc85b304022ebc281837306e2552409d80a500fe0ac48d2812f06c2079c04b850d0b62022403192950b8a1a1c35d466b8d4a26b494e87a48b8b0e4425dcd490286351210dc21b0bf10d8603f85cb03720c8c8d284f7025e079c2868361231a184433592f087230f0409642658b6606e4281807f00360dc41b983230562469409781e72a9204ec2d8812d073e0f0434386bc840302940dc850300360dc41b98323040204bc8f48edf02863b2a100c2cd00860554a4981cdaa924fd2066c0cd12ae006c1b38bc5046a2f72066c95700360dcc60d82010b66006c1b880cd04ca255c4b989750399099604c8d7e84030c8c2d981b9175e255c60a41cd864616cc0dc839b07d201fc15c81cd0402496c13240cd92ae1ec406687231839033619185b303720e6c1f48baf0a0601fc00d8373057207341008265059a033438a82b109ee038c5c7925a84cb0c8c8d2812f0a1a44ca052c0a500360dc44ab8b96814b255c00d8371064606e42d984bb175e140c1b38373068a278c0528c47187a310c3e189231755029600d837306e2255c0dc850313c60c8c2d984bb175e0d9c1328c69193a17140528ca5283a0e4448545c583720e6c1f484f70f2246842aa89ca84cb0c6c00d837306e2255c0dc850313c60c8c2d9839b07d209f45d7927d06ce0d1415885c50e464a5427b8791234209940fa85550f4a1cf43a087c318fa32144ad8c328e830c6c13e8345283a244c4868b2b119a493410b45c58636278c052941d1746244c4868b2b119a2eac64a81f9249e085a25dc01b06e22e2461d84bb0a1a312a25dc01b06e60dc462a836718921d044ab8c530de206e42d9834506462eb448688cd097609f41f4839f18ae09043d78762897706e4281801b06e231344ab8c5306e631543788bad121a233450789131656242c8bb831b0e320d9c6248741055616cc03f8715068a0c8c4f98aff042e01cc0e9812f09ee02ec62784a3120212ec2e283f9085e17ec469862f18561d8c3c887af18ad27ce1b9837118aa07d40fc929518a2315c39287af13e60ae25c4c01b06e20d9c5c449e393c61bc46404b89846a2e225efc90b17592ebe1cd829907d12eb618d87308f2315e4101474780fe048c40843918e8e0e4449582350f223154327927d19312eae3a086330ec6278c3788c7e974731946348c6b18c2319c319873f13c6248c3b149578a1e255a5cdca1307d52e4e1cf87a692af006c1b9895701aa0dc42a94b8f87e20fdc94985fa92af01fc288801b064646944ab812f03ce204439082b1025a0f14172495792ae006a56fc753228928be5ef8131175927ce1e090b093cf090468b49d7873a0e6c053495787ae0b9249dc119030212143c944af88fa110a16cc5df21590b462338ddc83bf040484940b988b2114c015407f80360b444e281df0372140c4ab837306e204ecaa484af06ce0c8c03f8019004a033427b850d0b6616c42ce84231276) (q (ReplayFast.packedGroup 6 0x1194a6b46d981d20b121b7c3a306dd1b1613f94168bab14ac2a745d3863a1ee40748a81107a21148bb891709ae1b143964595a3f610a226dc709107110e638f82e91186136a17ed055255d02be90180ae845700e4918410f821e006a112c2cf1dd1081e33e82070d05052e2e9861107ee00aa092c38703ee0c4c09240a18f2e4bfa020c77b0d5e467432294a30bda476c25e92968027004c09485bf08822e8404680a122ae128415a945705fa2c449798f3f0252110404685bf0142455c25081c305362e8415a945705fa2c44043803f04560c0402081bd13521ab497389e107c613a41ba86d90dd217e4a3c4013825216fc2208ba1011a02848ab84a1056a515c17e8b11008218bc220801308f228fa009c5bf08821284094808d01420bf46ce814b088204a42df84a1173602840e1808d22ae0a6c5d082b51622021c01f9121002622d41f18cc90fee1ff43ad854907d6146c25584c70baa1bb20a5c129011a070c14d8b8c814316fc22084a1173604a404680a102962e0c4f085c313ea28a4112822b05f6061a112c14b088204a404685bf1706128428d89e10b8628a45cd84390d4e36743f785150e12279415a912100262e841128ba30eb616542ea898c8b2b11042df812909420ad4046814b1706146c4f085c314522e841128ba30b2a1ff435687ef03c60dec12387fe8b2b1104094808d0b7e052c25089e10b861ab42ca89c7218928a61808bab25d127d623b92288b2b16fc22084a1025202340a589e113ea146a0a5c44101f6165436c814a8b2b16fc22084a1173628a42ca84ef0fde481a5d5c03f0455271e97289c693eb1ff44fa49e793ce3cfa2cac4410b7e03ec0948594945303ec2df84410252023441085958b2a147217ec5bf17360bec17a82ff05fa070c514839f13c22eac36c84ab2a9d2eae274937f0b05278628a89e10a352e8e1cc83a327552e86393901a9737113424d495b8c46121c9808a3315d645221d3c1fd074d07363c393f512b607325cccd071a121f1c6754b97898a540a5c8c5bb27fd2e3e21d860927992e361eb86b68eeb52aca5684bd0ee913062608b8995d648f2210c7270e4a10825c2c2f105da06125c1c32d065e146a468c8d115d6558c8da855096f31e1c0e64b75863e0c9c0f747778eda1ddc51947838ee61e0c51942d78e220b5a45fc211006222fa56dc15b2a7528463a58a109597175c19e45278a4e2a22549c58f25c129ee0fd865911fd034606893da81e703cc93543bd870e0ef2517c78d165e198422385ff0ad2134ca834a1f8a56502a4f1c219218504162418887020a278a4abc25d12ad0a1e0298467006610cc1434a0da5fa4d3a500c5330f323b9c2c149f3a69e05ac29280b3027304e441649e3885a221c44592f513af22ac2c492be859b2bac90340df816e01240ac82cd0986037a4e5c4770a6211724d6c4b12771256e22b91f32439255e21980531bb220bc99a493b8d4e288249bc577030124b6019911325fd01be037860b0849248e8a4852f0a5a48d48984535890e14d246ad35911b6513245fc05325fe1e5c8a1454380ca10ec89945358a8614f42a38a98899b133429a48bd85520e2489b835a872f064c3d9839691671bd496b88bd0e5920e61958276874f0e9ca62435b8dfa0d6c16042c5858a2a4c95547918a6615f2086c0e902191d8e3f0837307c5012e06e804b009217e23a3c70b27ed1cee1b987f307c5042e07484a301861364565810a86df0dbc19f46db941a547a35dd1cd134219122d7c3df0b5d17ee35d814f1bc10996217939a829f06e413285bf1ad6053c35d82b50dd61b6c04b85f9093e461c7024265829e1aec15a86eb0db60bdc17a82eb05f209942fd8d471b5a025c2fc91868bf7099423d84750e7635ac6c68def16ba10bc9178d9a84cb0ad491c414f86f20bdc17a82eb05f234cc0a78d6b01221d1c15a814f1ad60de417b809705d608bc35d82650dd61b6c31785fb16ba2de402187631c0e1d9e23c92388ec70ad492b8def0802221c30c87630b5626c46fd4763856a1b6c17582b104ee382c3458cdd1a22333c1278ad68e8f0ad4215842f2a0212746f7844f22f91d060c381bc8e770de450f46e78c3211cc22d414f9bea35ac6e7805d012e053c12282471b611b866108d608dbf17fc6ff46bb89fa373a335c103057a2dd2318c50509fe2032316c43d228113f627e915b1ac210f427e915b1ac20ad4a17849d094235e422f84770b1235942df85bd284e351c6be8d430b9f1e346bb45cd8b7e10f425045c5a45e484c41b44fd80ba2bec6b544bb99ea346467e43c1836202a215ac2b51b9e08f402182b506f22f946b54379a5ca35aa15ac1b90d620f0415a82451ae50ad61e081b90d6235cc27e83c103721ac46a68135056a0a5c14d81b90976348415982b106f2151429f815903721ac435586e70dd618b417c82eb025e0f0417a86e703721aac35987a50db61b846bc8d7d1a36351c6a1873b020620e469f817d126e097461244fd878206e435882b30562171415a829b06f613f215ac6eb0db60ad415881e903d601342f945c59a9a0f0604b8043048a0f040dc44fd848e355225dc6e70db61ac43598788881b12142d1817514310996132804287831ac47024391812e010a1b8ccc714f61ed43e387cd1a1d0d8621b8d1e86472f045e287b917910b7e21993c685a3) (ReplayFast.packedGroup 6 0xcc66b58d6f14663b2c0598aeb0662221c8938a89026e14940af8f370b4653a4aaf80db09ba44a400f858116e21f6c28985170252110a198cf19006e100c20084b708564bb416785b5252e04cc094955086473c3c0258ecb1ade35ac2f38edf02920c8c1988eb5083a3cbc3bd87711e8616441d9815d02c20684a748851242e28f479b441d864618f40258ecb1dbe179c2f6877b1e86107422f847708f23cdc7a0858f0b9d10763b88f0f1d963b7c0a48d6f1ad62b9c0ae8341066e273a198c3230c7a18fc0258ecb1dbe35bc2f78d6b0bce17b42eb8093066211ec573433181263c6401b8d6f1ad63cbc3bd877115ce3d0c4ad84810b223d04167869106790c8e787804b0bde179c2f685d706460cc40498f2f1ade3c646b5841d08560b3c1f9848126c6137c8e8441d9dbe3b2c01b8d6f1ad6517479b859d15d62a52198cf2f0bde3b7c78c804b1d9600dc6b78d6b0bae3ad4233833108025174443889111163cdc8958829115644942478e210b2249247a18f250082462c78243319d6a3cbc76f81491e3210ac97682cf00ca4e248fe8f3701fe163426543238b6235bc2f385ed1ad62bac0258a94844b1ac4322404b9ade17bc78c8d6b0bae012c7108033044a3b7c20e83311e5e517419143538d3a3d0a198c2251dbe17bc78c804b1c42175c1988f2506a6024c20f435386623c941128edf009638842f78f190bae0d4c20fceb502c226d21a9cd6f1ad6179c2f6847b06a618f457343539ade35ac2f385ed06a50cc61989256883b0cc40258e210bde3c64976842f24ae3c92198c04b1ade17bc78c8d6b0bce17b431f833125da0d4e5758ab086470c8c79b43318992175c2f78f190096388401982251dbe1a241988f4306a618fc6b78d6b0bce17b443f43539e323cbc2c8833c86631a2471080330d5a1a8479792ed1e821194a2f42258bda179c6b78049016f047c264814d11a1012e6b78d6b0646179c2f685ef0992012c79b81231ade35ac4c18aeb20c615249038f0f15623b7c2c48f431e5e02dc75a822500ca10ec8fe40b781023c14a61869d10aa22b49d9404b9ad635bc19181230bda01242f384c911a20534575956f1e8617bc0cb87710a8a28cc9dc9551016e012c172920f26e6017c1128eb48647132425f94032251079e231950c8267003400884df096a113421140dba9d247d2022c33103ce04cc3b885e70c7a1c3431f83530e4a011406d841f08fe27dc21340db802a003c22e849903722baa022c3530662079c0998771083a00fc022802d0bce17bc31e863f0bae184419193cb040e036c78c43538662079c0998771008a005400785e70bde18f431f85d706a61094257845d093214b43708d6f277112be0228f19007e011401680db9ad635bc7108f2501b6134c213d4e90a2510960998771008a0034212842708ea1c9c37084df27710d4e0998771001a0c8c212842708ea1c9c26f81b927710c8e02285ef1e3200fc02283228663079c09987710ef600fc0228015005a003c2f385ef0c7a1c342eb872105860bac1988aeb277253a428a845d09a6137c78c83231c423c9406dc45f01b50c8e792842f1c410a8684a82531f21079e2d885410a8a04cc3bd8787083a079c024803f008a17bc386863f22de3c3c1a985b5107225fcabd82a116de4c32150d16f2af6317a0f2c7210a2504ce024803f008a005400780110bce17bc31e870d0c7e04cc30781e50efa1174a1a874d15d614ec18282f32676110c28b91e3025d079631e85ef001e005401f82a1089a15c42f381e504a2117c0088045026610ac3b88323277253a48fa84b509a6137c3d08e211d6a3c9479b8053095e523a3d0ce251e763ca475c8053170e12be44c883502d6028a191c2ff2a950a8631f870d0c7a17bc0078015008a00fc099800d0bce1174a1a849f0e9a2bac2fb844283cb1e1c257863f03ca0a84845877b03ce0c8c2a285b507ce45bc1a943238c7a17bc0078015007e11342b884af0ef618fc0f282a12162011400881330c1e10747568f0904ba0c8a3bec47b0902110a307c7710bce1c34390850527722bac27c84b4895f1e1c02289d482671e1c09985fa883b10743bd82f50e92005400787a716e23c4a20ec41d0e921c8c01f8015001e179c2f7863d0e1a4ee4257877d15d615c622e8b4f08f2110a257c72315be272c257845c883b1dec2b887490e46079c01f85e70bde18f4386863f0f4e0bd49dc89ad083915c63a48045002a003c2f3863d0e1a15c430784830f421e6c8e386e10f49183e31e8015001e1d2439181e7007e079400685e70bde1f6c3bd8f1305ea0e7c9dc860f13e91f6e3ed82c305da3c4a4facbb9179e2fec5288be2883b10743bec77b134110760e9841d0f5a1df43ce87db03a60cfc5e78bd717f60d34567441d8e921e941848b9305da0b0c5e78bd717f62f8c5fc834d194d0bee17d8611083926b61d482fb002a003c006842b0c1e1aec4d68a250c2244fa4d6c00f001a11fc21184b123cd183e21582fb0f42272c3078a2509ce109a3d2d2a5002a003c39187a515be4a823a6c7270e9a26b24f2c3ed08b50e9e19683a693c31bc439f8764938f0e740d483e093530c9c14d89c0931b09048214927863a0b9c435c6f50e611b161cd829507d10b0637e81d7058221ac36249178fe620e2360c6c1124e0b02422d1c90ad920f623f92f08fdf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11542298015004e143c3858a330eb60e641b392b701b21d1a0edc44507f61be428782e509ea266c5348ad10186076c45d936a83b70c3c26a941a83671e2c08c8445084a20742808aab08d6142c55b83fb154d04662228425075a04643c587b5103a183c285850108d62ba458383fb1691046608c8978824b0b945a48445005200541fd8b070e1220840f7864e823310943e685710232049430887db1b261b5441081da824b04642b884450a0211ac092850b0c7a0aa427a83a90ce2364c9a187a90daa1cf43aa85550a1e20840d9889907120a145138afd133e2bc40f98a90850b0fec5188b3f13562c4c54b81f3862607e40748413055610e20d9ca23159a2b644cd8ad1151a2b7418981f90df603a438f84a305560e140f9412588d610943e58445107a234208cc571088a06cc08c850105820494285846b0551049621287cb088a13d42bc934310fe1cf4287850b08d6192c0928ae114462b3456c8ad1151a19a437d84a30556316456e4125907a19a414283fb14aa28c459f89ab1626049454b42859496289c57e899f15e22a44092c2850e3a01d4074812485831114a31850b055221fc36a882085532bb45a683fb1615046621287cd088a0fdc1f9861114a604641c38b0f0e3e076ca3182e51042207c5948a730e122cb4154830b15ea07ec1fd8ad50a22269c0749390836715c421287cd0366294c50382c103b7076c2358b28824b0aac09241db8bae28b4014801505ca07bc0ed8a7285830e1c21287cd088a0fdc1f9946305ca208440f8b2914e61c2459682a906162bd438e81fb07f62b5428882c5134d06ce2b883ad088a0fdc1f9850b06be11ac0d9850105820b9440f850f0e6618d4862837b117a0fec9bd8b0b0b4a0c2245eca4713f62b74534899b0e3a07ec18581dd01ce22f2399caf914aa282c59f8a7713560e1c38e81fb05520c2c162c73301ce44da160c57108d606cc1af850b075a111400a801d07e6143c172850101160b1431a90c506f60b041fd8aaf16164d6c18442c186be288c5238a6906260b02162caf9141626ac5188a770322039c0eb82c491a3142c570489994160fec4ff487f875650b241ecb4307f62c022b8c571084920763088ac9158a1ecc55947db8fb62d843ea8b388fb71f2c3e68b308f4f1c44289460f8c1e1f1c3dd8b6c8f4b1c8c3a482b514651146014801508a207c23d0c5050a911df622a844b0e9b0e6ca9a45798af20c2224ec44b29ea142c24e453b87ee0fcc29d465b848e42da327ca3b1692076c54143c1803a112c1e0463d87ee0fcc3368b6a8c73075c0ec8a768c2b07e457f46118c222db43e08b388c231f343da8b3c8c1f2da43da8b648bdf0eac78942a18542097412a8f788b0f161c84383b72039161e1d883b3201d11aea31846a8ae31f1c4ba453b8cd21832293c3f707e62cfc40f8a3085f711541fb844b07e60bea289c7230e9228ca1adc30b06b5132e22a844b096b26a41938baf0d0d12be221850d010911ae1fb83f10052005496687070bf1117e288808488a3518c0f44445802a45341f88f18884f25c44ba87c312f1109619a8f42883f00a400a801d004e258a20ec4530896161a201d12b1126548a0ffc1ff0c290f364b6864f12f90cf638b82da866b00548a643318d2a521a191c3f107e62894a5242e7890a024c299921885a303a418e82e70e590afe178881c8577097498b42258d2e1a4485940cb8086093c78740c98b4a4762025c2251e6e35bc6b585d70bde17b42f3804b019603249dc8f191d9600dc9a482bb1e8234dc9538f430d121a8c797858b067a10ac97682cf09be20f215dc5ef0196179c9a48d6f0bda35ac57582251e6e175c02580c91d9611bca748549252e540c2c48f430b9e3b7a119c59d0afd08966b78d6b0bae17bc2f685e70096032c06493b9269212f489440c981921dcc3138ecb1ade35ac57593f504661d6c11282bb1e6d08963c582331dbe189c9fa86890ee63c647658037079a1e643cf8f431e82089479784030b221194a0242258c423c647658773079a189c9fa8689006e167c112854f1e0a050412a8403111e221c47d91270cbe26e4235815f13323c92064c7730c4e3b2c19a87590eaa4fd434482331dbe0aec79b83cd2252167406484770f2213b49ad40c9828602cc78c80371e5e100c443888d1116449c41d88ab151204dc064844529050aee76f86891ade35ac531884d115a0aec25b887f27663cba15dcedf14c6212c44582d11e3108ce0a987710465032e6b785e70bda35ac57583231e1e012c76585ef0bae02cc0a3833706621b943b882bf110e449c09b815f0576463c06542bf9e32107c76542bba24e224c54485251e6e168c50c840d27d6160423e8eb509a63c941678b8681970cc43b886270e7a3c3c19b804b1d96051c0598d6f0bce17b46b58aeb064617bc78c80371ada35a42eb875b0f161074797841f111e221c44688fb224e20ec54481370a4e1114223852502be3cdc2d18a010f3e15247a18f41096e1a4406480cb2abe196c32f80e7057e0aec9198f24883f00dc20184b70b6a152220ec3310ee2189c787822508390cc6787833700963b2c0a380b31ade179c2f68d6b15d60c8c2f785d714664ee419885b9083e113c31c92ba883f107c79b842522fa1174792847b08f23ad47df8f40884b11448a3841c883f516c20ec23f1e09) (ReplayFast.packedGroup 6 0x1bb4377834301161eb40ca836912ea1cb448a88d70b3225920bcc0fd010e122404586a7031203cc40381c30d5a0fdc1f883a525321b5439e85f302f206541b481990de21be45a34369863a0c54560419981161eb40cc82d18e5a25d20ccc18901161eb44868915119a235c2cd876506be2aca0cac997136e264c4c5834b077905e60fe84da81e7021c04582b501fa115422983f707ea1c843f180f30eb62742079c1c307460d0c197844b0936114c22084f9046215f4180801d08961b740c381fd22a5021e0438199032a1e2c045845301e61e8440340f3832a06644aa838b010e14ec49c83f107e6110c039808b0f5a03f422a87fb09e613fc4ba896112ba1bc455082d1121602ec061892b129a4acc408864b0c8e1ae2043c19507ee0fcc40f82b50f1611541f88015003a112c1f9896d12b20c8c043836901e60e9c34389490cb205e486d40f392da1e2c1fa801d08960fcc4a0841d01e62584209856721cd0da61f9872712c2104c6f84199832a1cfc3c5808b0f5a0fdc1f9881f056a114c0148015003a112c01383270ffa20040cc8323010e25b44ba89630de21cac485892b067206d44a089490bea0e9c4b0857d0aba37f20ccc08b10021ff419381950e7e1eb41fb83f3103e0ad407e83f10052005400e8027088614ec039896d12ea258c49c831d040a242c48a892b23260ce40da894112920e742fa89610aba04349fe8189033225441f0836912790f6e378808b0f5a2ab439f808b0f5a0ce44c281b513160f6c2fa864b134615743c741b58cb24b120cac08b08be127404581b512fa1fa40cd8955031200a400a801d004e258c0ca8a79128114ee1f883f30a75066e0148015003a009c0cd453b8106110a0dac49d12fa022c3f181b512ea25544a4835f0779127607e844b003a454c0fe84db12f9066e4aa8963033624e222fc7eb12f90f6e0fe8d88823304643d6897912da25d44b489550de20c5c31a85c70e5a4d7c2f143d588aa0fdc1f88707186107d61a5928683af0d8c56740fd81fa25e404581d703b325c422a8015229a19143198f3e83af0fc400a86af0d660c8c8a6822307d645ec4b440fd92f2022c07e897503ae0c8c359849c83af005400e81d681fb25e407e808b128a09f439486f103b2203440285bd0a760c8c0398afe83b3251413e83f707e61aa4359860d064625b4039861481fb022c0ec80fd12e9076600a801d0ffa127419181d788be022207ec08b07b60f543d6894504fa1bc4a0e891316562514014801507e6075c02180fd03da07d40fc899112d9075e0e981d703b22534a3b89688a770fdc1f981f703f2252488a896c8a53141c27d895d12c2508c9b5894101765462293c5bd29e9080629682008a07115c94844db8752486a251c03326e1089634e82248873054c5c844278dea4daa20fc3f513950e3e1cf8762864b0c9439d43898d5216ba1c2c5a1143d0dee23d916486cf020474041f38f7e07ca0e5c52b03950ce63d988a4865311fc5c74313863a21aa184c59d2abd0b8e382891680df11fc03742c5873e4142160c14f1b81022e3ae808a850b53e49f440e188da038210dc6fb0a5104f6237813c841719cc82d42018dca473a0f9c68919f1076e2328ad28013062400441b388de187a0bcc17921f106c60188a42826b0fbc7374131826a3ea2092c3f707e6207a066c979011710940d8808b0052005400e802712ea1f144b1408b819a1434045897d0232049409880cd1352125c1f88015003a0fcc17140cd819a049621281b1084d03360d881190262022c222845507ee0fcc15a81b3064e0a6c4d4881f0d8a0fa45b48b5b14c20e741cc81250e321bc40fd8a17154603341548717150e0c441c781f2819b0a6c19380cd0bda086a0d9c1b1023204c40ed894512b214ec1cf8723056a1114014801d04020ca427b8baf1382082c13e830701de25d4378850303660a148bb8bde850b2bfc21789611282234c4ae42018a7625d4378820103ee24e413f92c884031bc4100827d0532262c52c81f9259108064e083e7063e0d141008ad7148108064e082ef073e486a0f9c503137d06c622281b10a0207be235850b036d077631c8a3103ba28720dbc96912b20fec4ae41b1836204620d9c1f703f22962098c1190262114c0d98501036e15420edc08b12f906ce09881b189b6114c2a4411982322552098c11912aa10944ba87c5011600a400a801d004e258c21287c503b606c44a0897d026206cc4a841db883e06dc49e41b3873e2c62045c08b12f210943d78974824b115422982ff07320802045c78b084a06cc04581250a02076c0f78285150611141f984f50a16143c5908ae913760fec1878b4928c60ce451d81f316ad07be28082b103dd0a1621287b10116049428081db088a0fcc53e84f50a16143c58d8ae1136620f41879463067228dc5a881f380ea104c08541db960e1ec45804125824a1ec43d98b30824b2d843de8b388117114c0f9846b01160494574408b88d60ad40d9878b084a1ecc0ed8b290a0207bc287846b14ee142c2808015004e03742808af91356030c56c83f309ea2c4c045852708263f92045c015003a083404591b283b7114c0ed81f38a161e820edc4250f6606cc0ed81f309b62bd20f9c2b503661e2c28081ef0a0229b40ee801508d600a40f8804283b710943d9844507f6076c56a41ef8e42)) (q (ReplayFast.packedGroup 6 0x125c257419583de11120c2c42500361ee40bcc2e312e90496079801b0052005400e80270fee1f843fc87f312e225f44b1897506361bd407e8395126225244a8839b288504661e68e0081fb061408c40f3896e006c1fb83f10052005400e8027128a03f416280f312fa04944b883cd02f21eb43fc87f312c625d437a872b121646dc495819512d21c347038e090eee17ca0cac0f312da006c162897d003a112c53d88ff12920b8414a839b04f21e540c280a882f3006c21287b711d625d2092c01b058a25f414d87f716be0494212844512ea06dc3dc8965092e1af207ec94500360fdc1f98179056a207c3fb8b5f099610944ba819501fa144a0cac97d0b0a1ee430383c112c905e64a280870efa0654193801b08aa0fdc00e844b07e61f8495283e924fe181c0bc419588aa0fdc22583f305360a540bc41258c7e1ada07ec01b0e221c34369829b056a00a400a88b5066a1e0c0f889e6819b41a4045cef32159022617a83e08037006c00a801d0112033404581250036251407e87fd032903f600d8945011603f40cac28b12a903f63d6897512f21bc400d894506361cb4485892b024a03f40148015003a009c3f5880112fa258c19c8941032a0d941a28363127a271c18f894c832b1bc418d872d121a23344f0408b824a006c07e83f707e20fcc4a2897901160c8c35686a70c1a25b40fc81950332074c84b90911cf210bc4ac849712aa022c3d6881912ea1f8c288897d03360efa0ccc3f107d625a4856907d2121065600d894512da07e44bc808b0f5a049407e83f10ffa25d440c90ad2122074c2ef83eb12d106162aa855d077a25820a5c68d1e1104960ec8978811302140448453299d04662b08940810f115400a8023003a112c01383f3040e052c33e401b803625e4043863312e1021e00d84550c8a00548a6801b010e03f44aa8971051e3c1a043c08703fa03f48f2897901161eb400d81d302320f540f1897503ae253208cc18512f2006c22a86411bf204640ca812503a6022c3d683f707ea24e44aa896912da0c5437c911111c6231c46f84d5121a24941ad8653129a25d438587210dda1cf49d7419588aa006c3208185010e07f407e83f1032a5164080909321be532c869419583a625e400d8969024a066208cc18508aa006c3208df9010e03f408c839b0329066637c864b011611540148015003a112c013867d12da1f9c3f6911112ea258c46d88c705ba2434102419583fa115400e844b0d0a2a1498083a68233112c00e818508aa006c3208df9010e046439083a7015207f407e827105f609d208cc18508aa006c3208df912f2022c04381fd01fa00744028723075204620c2c9790116006c2934119874e1a12043c01b08961154043868301e625e44be894912e225b43d88929125e23a4487942112d20f544ba9309129a078c38a830c810f006c07e89790116021c3f687e701161eb400e8029002a009c4a4897112c625d4378818501e604644b685550ca207ec395890b121a24548db88cd11ae181436481951de61d820cac08b0f5a164a0c2c45507ee112c1f9817882330e9411a895081e70fdc1f981fe810f25e4045801b01fa11540148015003a112c0138955129225c4144808701e6046409287e50d0225b4a7a89630ca242942c690aa823325244b88289070e11541fb844b07e625d408c8179903e1a0208cc3170de2022c3d683a503ea2542079c0fd07e2255400d897105120b04045872307ee0fd4079408781fa0fc44a48955003625c414482c112f2022c39183f707ea021c079c7990dda169c00d808b08a627ac40640879292255400d89710512022c22580fd08aa114c04381250d020e944a8834b0872422a043c01b0a4e03f41f8900f07e6404400d8453202610b44ac85b30f42203200dc9790116021c2de801a81070bc49c0401b810e112c24d84410106006c043808b0d5a03f404587ad07ee0fcc40f896d12aa24e419387fd0fd608c40cc897512fa07f418e872d0e7e06d44a44083803603cc043844b0936022c07e84530052005400e8027088225ac04187e309f224d42be830103fa454c0c2897d1272258c1cb89408107022c1d680870d5a06641fb83f3103e03f411681d3010625340f181188107022c3d6830b06b6220448682d0803703cc043844b0936022c35680fd065a14440418199045a45a40e98301025e02ec00d850701161eb40148015003a009c4b1895d02f225d418b934482f3242c4869177141e14a200dc08b0f5a25d40bc894d003625520bcc31126ae4c22079c0870896126c22994cf01fa021c225849b01e60c9c229808b0fd60f6c2c183a30d4e0f2c00e80a904f21ab43fe83f707e6207c15a83690332022c193818909121eb40ca817887470fd41f983a287b703f4079832701160f5c22989c70a9d0ef61fa83f301f613a20dac5fd03690e8e274830113290da658b8b25161e293c50186590ac243fa0ccc3f707e21bbc37886f90be62d1a0cac195137e15744d341958332022c3d681951216245449588d706d22cb459e8a530e7e06d21b4c08b0f5a166a0cccb690aba2cd20bcc97502f226bc4df83db134d05e60748179032b0c74396417992162454495917711ae135c2cc86cb165a2cf40da8a5281e7062404580870d4e12241fb82b501fa0fd400e81c301e6201c39183ab02f2155493f879904f2) (ReplayFast.packedGroup 6 0x4a120f0c98d03c240520d9c07703661b420f0c1e1206a081c108803100ba4f14344869d1b56361482341e1840e40d408683831156209444482110062118421893c5091e1a2434e820903c234dc81842098b1210041ff85d7096e3ffc823420787223b7a102c15721c907fea2f94dd246107d634d904283df083c46a41e1806240bc0f0900e83cb1004201888683c3084486341dd8eda466a0ecc51d0336146a0ebc05308ce229c455912b0706027c04e92ff23da096c12c80e7161106de2448269206906d615682af101d06be6558cb107f632b20cdc71315490656847819182023dfa0c5c7b50f76306a0c2c55502d236520bcd27b1b7104665ed8b95069e2f4a086c431211103f603592b50902094436f842881e710dc9b140c587ae2032061c15b1a5903062188e62817f118497a9328814b1c9c0f2408988c24afc936841a810f464c086402980660292013c1fd0d01008e175814f04fa0f8200ec0e9124d006e860842d21750056014801d004e008c4ae8015056a006c387851301fa00a41048424804f14040ca4023896e1114011801d004e143c04381b6804f008c00e802709ea022404384b701fa00a4222842512d20aa41fd87bb15c90226014801d00360fd41f98749107d021e07e8029084a078400a801b0e1a02fa013c023096e00a400e81950a31008e07e801d0a1613cc2868023062a0c5c4db40238036009c011870d12d1008e07e80150052109400d83f707e2008c3dd929b168d008e00a82b50036144c0118b4c804f007400d8027010e031406185451301021e013801d0036021c4db80c10a8a27a2043c0fd005210943dd8087002a0ad400d898f0f4e26fa043c01d003603042a2893c804f005415a801b004e25d404381190a25021e014842501fa1eec4be402792ea1bfc07e801d00361cc44868881141e06bc1ac84270a8a276a011c01500360fdc96340158052109400e802300360054013808912aa25c44a680870fa244744ba89410a021c14287895d0a2624e406e82f50186064495285a91b1d022600d82b10e22144c043c029084a008c4aa89710f7e25f2014c01d003611541fb83f508961eb43fa87df01fa00a42ff867d01120c5c07982b10e2205e44b8897d079a0e2c04383bb1c121bb43a7834912a1021e441890f01fa021c044417981fa006c00e87f502f103ce00e801b0fbe25f407e801d00361fd40bc894d01fa0e2c04483170f5a0d5c37b4089803a006c3f88974810f0c5c3d682d48053007400d87df0fea021c4b6401d8046255400d8029002a0074013896301e610943bd808881e7006c07987d30369022600d81850a8e25741fb83f5084a1de43b7818b129a0c2c044834712a20acc1b7918f0dda25044be87270e42258445989748113006c3b787790efe0fc404441858036114c1f8893d0a961c3c0c284250efe1dbc3bd818b129a0d64044c0891ba6431415a814f29ea25c434d90c08317006c3b787790efe0fdc1fa82b10dda0bcc16b818b0992066639095748317114c956818a830b03cc4b24179851e25c2092c24d20850466388894c81fb008c4aa40f38046255400d87d50f8225c405fc7a512f902260148027002a00744b1801b08a60fdc1fa844b0a261bb44be89f901fa430a011c0bf01e6006c0148015003a009c4ae808903120464011921f10860c7c1c78939017625f4092832507c625d43d687f70ff20c744b8896301fa174c4b084ed12b2122c36182d4824b006c011811901e6257490f8089024a0e742a081bc8047046400d80f312ba049449e80bf002a11541fb8029004600742258027129a15044b18179030a0bfc17a8399235e25441a787fe82f300a40138015003a006c079895d011215044b1894d03121eb43f0897d01fa165c0bc41858232006c079895d0e1e02fc21283e305d60cac28989750f7225f208cc089003602fc00a8125012a0d141b983d7129a1e1c4f381d308a2257c4ba4089803603cc4ae870f024a02fc00a809501120dac4a88119030a06641f4839b046a25220ccc37305e60c9c3c1947b13cd061600d80f312ba1c3c05f877f0111046600d80bf05d60bd43bf83e881130fdc1fa83e70ede035c37682eb0111035e17982ff07c102fe00a80f30036115422983f700520fd400e844b004e09f405f87f70fc21fe42fd895d12c625f44b8870f01fa1dbc3768725260227e408c40bf84fa006c222814f030a1c3c289897d03ae112c0cc829b04fa11140a7801b030a1c3c289819b084a005409283f700520fd401387b912ea1c84235850909de4b3437687912826077406b893901fa253449e80bf1f79075e0cd89648333075c0cd8425033225920ebc27d088a053c00d81850e1e144c4be419b81e6006c2a0895c83331ef44b8418581e625720bcc01b084a4c243f98974824b006c079854712b9021e1fb83f3010e1832079c0f300360fdc014801507ea00740138125084a05e43918749058a06644b1819b12e206143e786ed036b1c144ba419b8c96006c3a4872307ee0fd415a86690dda25b438687050e2225a44ba894d120a219c95c4199803605e41cf8125254a155407984b7223a15cc4a0896101d606544728974830b1114146814e82f30494212801b12fa06144b887b702f1061600d83f707e20614386929a830b12dc092818512ca1114079820d07e2005400e83f3036e))) (q (q (ReplayFast.packedGroup 6 0x16349d38f9d096e52540d890c4877710c49f081b2875b1184216803928bd0e5e31282e886470c8c85883b321150d669728e34856310b41ac82b106c90e1e11e8f8086d30244166c52b090a0b520d9c055086204348f58fcc82af0174021836902ae0e9c1c381b305990c4e74c840921a90b3602e83a706d506ce02e83a708c203ac218805503660e5c02e83a70ef60c4c8488dd1226213142f285eb059906ce1d390af1a9e0e0c45581b3091d0e9e2d9877b0d5e528c3228c79072b4a0c2a44387807203ac1c38395072f163411e90a6872b10b43bd92bf115222241ff84b7240e0e4e28f8a64870f06cc216877b257e22a444483ff080212dc2eb9481240d0c76039842d07f216cc2308489257e1d0c45488a701fe222444993a725a612dc26984430a2906ce2c690fe82af0da4075848902ae4b940d9831d070e456c745431d96ba12242188055063a09a47aa91eb070622ac5b18fa6863b2d748ad8fdd0432435a0d9cb5d25ca12240d9831d070f09a471a431da5ca3a820d9c489072a09a40d985910b1a3e820d9c055007210b423083ef257e1d0c04488a9114e22ac19281030e3a18044448893070651746c093a725a617840e381b282af0da4075805d02ae0c741b5c23d1cf2102484843319d42102486d431d81d60e5c21680eb06d24afc454888906ca0f9c1b5839309121a44198908b07660c721b5d2bf115221241c3836b22150e1e85594c721150dae244869d06630edc18ec6bd17d1055e1cb843100aa0cc40ab90b10627353c34a93e082af10c402a8313066211845b1831d114e22ac449838325a647ac269836b226213147e68dd10bca17ac0ab8d9086d72d741b54331a15e0e1c885831d863a353a189c431072a0cc495f8313115222241b2433188c216442c690b1064a0cc2189c031086211843a192bf020622a445788a711560c9444488a311260e0ca2e93a725a604342f0936b211642c450783b30f1a1a444868312872b0dbc1c3c5910b1a44121b7c03100aa10c4230874301124afc08188a9114e22ac192888911260e0ca2e93a725a601e42f088b886d301741b4839b072a0dbc3bd93850d5e0e1c324436fa5ca0e6c1b784851c690e8e71a84091f1d0e6e3c0876a872f16441c943958b3a0d641c74393847a42c21c7c23d0717090c845436f8b3a14ac04889f905aa08048ed436981d60da41b7877b270a1abc32484c7070f1314069436f8b3a0d642aa848906de0e1c13482431f110e1e8ad824321710dbe2188461064a123c2c8825a86d303ac02e836922b608f4848436b847a42c47e2909523d649d45b1436980aa16741ac852b134a1554048832512224afc344859106d21dec9c28c79096e12f42638eef274e476c2eb889105aa4b3c4148485020604347a64369a162092486443658f0e45340ad802d2ab10d6e02a843108c200cc95f80890e8622a445381031112224c9d3840111c210621acc78702b617520a5c69b0295059e0b3891086270c4c3ec434f88c210b472f434b87f241f41f5844317ed0d1e38e871f082d0d06241930313f1059e218805b225a00c423083ef114e22ac8958893036a0e0c7a493d502ce513496992ff0e3a07ec109887b11de231426b86cd095237ac30243398206477a0c9c42d00aa00cc3a1944d00f2211c200407f936a064c03f43358022498a196c8a72256316a192c03300aa10b423088a9114e22ac444889307064e9c20092d3289e47ac2f08b3a86470ebc55a431da4ea4d9a173c4832602451416a4015802a0b9a18dc01517110bf600a82fc862f00545084315802a50d2188c015229d0c3600a914885f700545b842e9802a4742171c0150ced0b8600a874a85bb0054951420b802a082a16bc0150cdd0b5600a845c8057005401540eb81d63b7a159c69505650b461209014858b4bf48d540d181a22f3a157c467055d0b06922927b28610ace12b92a881a30b6c8e980d1098e1472158c88b13ad0abe524927b06610ab600a892281d74b9407542a9802a121c504805f0076468c0558091012e2dc40c082f101e22d5214fc759068103ae0758e5a852b00545a984870126102c50985e90a6a133426042078c364972075c207048a03aa04ec0550a5621f42d0915102be134c04e898925a503ae76f915b01d50786241852b036f167497a40eba086005404882070062078481a81b701d64fec8c186230d4a2dc469b87710bae093481540eb8062118421880eb208a12449d48689080640ac82388870ef62c7420041b783c2081c0e981b727f6460c3c387810bf2172c51a82431ebd06de0f081b71ecd0a3e082923b225101de01888a9114e22ac444838308020ffc03c81d500ed0a260a389f2849b10c4200892d110e083412691170cf62e4c14f42799eca162c7b5425b84864322075c03100aa118421883ef1152229c45588892256224c0da83831e924954a2692d300f207ec1c980eb0e3a084c174887b118623bc12d865510ee12a42b284d684b740bc482840084b3157c96941b7836e4112126c0552256224c99a867f289903a6230843107de2444691945f24624f1445488a71156171c2ee890524a2224c1c188e711da129496984a311ba230c0748522815f485405742358a562a6c24189f8841f1184218945f24624c1c69193c50b8e1bfc45581f907064a2c18c84a283c3078480a42098a56) (ReplayFast.packedGroup 6 0x105e13e85fb251d104e01a83508807054c3ba410981ca04221fdc03506263c121f8c3ef07e10fde01a8f3e820b10b401a91d5020a3ce21fac1011d6d0fce189909087e321dc449864c87b700d47a043cd8d2e2cda1e0c0351c410eb612090d8806b00d41d6434b8c5e0d2a1dec62929d10eee3148774875b104453580ea874739b41218366806b062401a41df83be3e0a01ac09700690e2e11f90c28467051c119436f828e04f21b5c3671c590d3e311810528490b160a380b3038e0cdc4098a8e850f20b444a88a92a824c1a119c05b058900d6208803483df00cc143918b274e1004417912b0dfe0e0c44b88a703de4bfa0ffd15d20e21cbc43841f99abe408a0d9c4830365079629982d4813b00cc69193c504220272074c03301d106ce299862b05a9059e922927b03b501fe03f8f1a81131224044810082af00cca2e409d806610c423093c503f207fa01cc30505fe05f44fe401181d600d40d9803908c20794317804306a210c402a81571e0a004475a8167225a1a5c79b809d1e85004601c835108623c646b7846107de0174243826b00223cdc2c6942b114e224c450944d0bfe058c292948b0ada185ca6d401181261314295859d2252352c50d862924463f6420780111aa205720f2c03900ba010c0f28f3f1ade3c6475a8623098a0d44218803104663cdc2c681692a724ce441882111e0a215435293f51b0a3c3c7a183b32af60682119c2fb270a44a40cb8f4283cb024c79f8d6f1e320bec1a8830d1e6e14b429792351fb2064e10c8eca80730fe402e80390c5e064c2c485910b1a3d0c79b804326360fac1a789670d1208d20c9c62f085a192c95f88a9114e2224449943b03263aac02d912d22be2e1c778815f09a614ac241823283274afc4558383114e224c454888909122b0c0808e15011309f40c9403980ba3cfc02180390b1216442c68f431e6e1e6c43e86a1041208d44f69572807300e46b48d6d085a192c23083ef09124afc044836f1152229c75a8e2110922224450830d03ca10041ff851f1e6e17842ed816314c652342b592010ad9079604982fb158506ce01a80eb036607947a0868d00860dac0b3835086d707947a0804309123ad4004835102ae3c120f2c42d03ca0b047a041e58c5e12247a083bf048a3aaa0d9c0351e7e00d40f28f41036603ac78c84c506a20dac2c8858d221d0dae21884c522aa3cdc2ce9129270a1dc43c38f430d222d8c60488ab10ba0e0c7ec95611d9507960d9803501d63cfc02e80431e820abc0f285d71ade3c148ce8f430b2205848af435988620d4678c84091c4106ce01a81b2864b02047824313847a010a156c5910b1a3cf2147c901123a1da20d9c04303663ad2115c4091e3106ce2448f4104d208f4782407f877e3d1201ac03500fd03463119198806b10fc07580d116ba06cc1158ff9006a010a115c09105f6010c11583132a7220b442492e514c6391a115c09105f610c4018822b23be040c7ed9135285108ae86a85c51fe506ce02d864b01220174216912d03660ab404480390b121644115868921fa10b404882dd06820a3c11a86290c564d34a7494950f110ab602d842d225a41ec29584830b3a4bd445392bf260e16443448235210906ce02d842d225a192c04882fb008602242c88d372201034606881b307820ab46ed8358855b01741d182a91a6a0ab474441b381d6010c5ae843100aa06cc1928ff923d64b7c41283cd21890c9604882fb1bb60af20d9c055086203ac02180d116ba11840d990ad1ff2353c411889325a6134c86c8047098a103c68a8325043243f2192c52b0b3a5254894915115dd06ce04880eb00ba0bec0d982bd9f3608647aa41b38366208c449944d0bfe024417d862308c2121c15e858d07761a24980867d055a1e2c6bb8fda857b37f415690d481a303ac02183ef00ba12242168b5d01a20c9415e83511f450af604882fb25ca0af21a8c03915863edc53f92df1c9201440af90c5038e0524059833722d90c962168489064a0cc60808fa2864b024417d82bd05523e6ca1f8f54857b391ca1f8e98821b212453140d1885a0fe4325848900e60dbc2c485910b1a043419283311f6e4b7c0068ff90886431404a82bd01a10c9604882fb1bb60e9c7d0410d8c960dbc2c68325260e1a242c8858900aa10b4048835105f60dac41291eb021a3f2a1b5c03900fa22249d38401096e175c56d8fff218606c47fb435189120404198c3bd1ead0ac6125804282af00c41a8407f887e03ac0ab807f05624b9474f42b188622d749178ff8845710b4230822b260e0eb477588a680ff055c075805d00fe010c158833106d64b941d38e891d4650a421583f0856303ac021805b085a44b49728e99056236f20f2c039085a07941d64089885a016c896803922be4afc04481651152229c444912b11260ffc2008f49170e176c12dc1fb11b221b4302407f82ae03ac02e8431008601fc12d83a707162d74018915b08620f6c7ef83f1979a2d8a1edc103104d0e2e5ae838b16ba17147fd438ba45e3f7212dc43125be096c45f838a84b708f4857407f8862016c8968325257e4c1c2c4859100fe1a242eb83d528fe096a1eac77b18f23bba1e6c07d03610efe134810082af055c24480431f46441c13483be87833a7c20490d8877f08f485643bd807210b402a91eb020620943a1807d1112)) (q (ReplayFast.packedGroup 6 0x443118035009654fc8c1800b1e6e16340438495257e0d62043c163115222c4424885714c63b0452d8ec2810b14ac1868eb480c309a40da400b80c2002c01a80e101f2002c30d80e1017a104407585b5010e0184218809d04fa17ec042864b002200d445488a711e244ac4499255170e057c269871f160a358c6b38f3d0d2e03a40668f1681c302f404380610862038205ec087013a021420880eb006a07549348f36810f0184218800b08c20fbc04380bd00c2002c01a861b1362229c07cc91101831a5c7a140bd882203ac04e827d0bf60044042803501563ad2058c0330639021e09c808724a102ae0558a7f0d520f7c2e094f91b0608844ce4061806a004420880eb010a02740608061001609f42fd84610b6a02c401f822322ea32e407080f90d2e1244453912b112649545c3815f09a62aa45828d67163d02c601a8011082203ac042809d018201840058e1f017a120c295816f016202fa060c42b10e653ec0604087820a4d4c453912b112649542b28b8680c31554005809d04fa021420880eb0022074c2da821d0136016c084803f044604a48ba8061026203e434b858b03ce4aa45dd8b7b114e07dc18c8893042a2e1c043886082631aa485e8b15030d042610e83f1001604e401a846107de3864928810526a6457c45385651b4104162ad855702d903e601a8f4281c3027413e85fb010a104407580350d520f7c2e094f901c23cda05ece0f24d2387a058c6971c4d002e04e827d010a1044075801103a600d41f780f900b607bc21681310066083c34481fb020a4e9c20086ff00163ce4241852b0b464bd441188a7289e4bfc95f8287063202c2005c1ef085a04c401980f90022074c04e827d041e1a2404281fb020a10049d380351aea35c4325800b1e8e162c0eb92be801710b409c86ff0022074c019820f00b611841f784110f5a0c7412c8823289e4bfc18c869f039223f40058841017a04220fdc033085a188c69b918327f60d3c2eb8771049904c601a8f3f013a021420880eb002200d40fd93fb1a6e1a942da835102620d046b343519c4e387c0cb82fa83f70214008809d2306175c0f7842d01f21044075803523aa0ff420084b7006e4fec8c180450bce17b42da81fb026204a40cc41fb9a3a02dc70841ef806a00440f783511e3507be04e8085002200d48f88f1881c316a435480e081f30274042841101d600d41fb80f91d69027601a8f05048200d479f809d0022074c0fd843103de0fd4157c0351e3107ee2098085055e07ec45342af802200d4983804b06a507ee8d3809d813a18bc1fa803509120aba04ec1fb043a122401a83f50586021432580111e32012c04e835386a6034635080d0843b0f04610821c87f74c3c6a243f587a600d408843f187f2104a1e9c011006a0d465998f3e865f122420882ce85870fd478d42af9d6a0a4e0808f18843b00d475a8011010a104407580351ade4782066c4c5232d021601a80851e8102c60e4800b016202f4766804908290306244841101810216042841101d6004401a8489019a087475a8293085621cc1674293806a0b0479f421d806a020479f8e210d1a186414940cd802200d40668eb51e0a016c10e917905650336244803502023cfc066861906a20a4e01a846107de10c448888a711264b4c2698b2724423cda0eac0351d6902161ed8085082203ac0ea8011006a0a4c02591dd1c410a4e0088b33046707ec10ec0351d6a0abc78c421380962a720fdc0351e09079631381e4810b021420880eb006a3d040eac03509121044008807316663c6401984431ade18bc61081d30b6a0754782820f008256220eac0330862118434a93592462229c45584b711260e0c9698af7289d0216208808501d5029e31094b4810b0f040408c21006a3d047828695010200d47828d6f0022017c093803f025216d41a88085260e083410e88af133a219405381c304a20a4a0dfc2fb1e7906d671280811d7105be43e820902be134c0b6cdb324a904e6230882d112a22a437940ff8b6646f2070c3df0f36038440584570c5618a439a94f322a101e609c92548023104400880790836010a072cf0f0486010a03cc489046601cc20880e5088610c400883fb006a06240218f371e3201e475a80551ade09f42fd83ef0b6a07045fa8ecb0b1601dc2928f43260e0f7c34480ff1e8229fc96180ab1b06267408b832f07ba20342a3851c81ff00c401a8d6f0862118412283f11e7e221c8e5919c81cb00d479b80e5013608cc021803100aa10c4208801107f6118426285b5235605ac4179139112e03fc96984d30a2e05b40a98b9707a64cb40df872f058505b604d8f0f03fe0a2476540e5806a3ad4208801107f608cc0218031006a35bc02a843100e609f42fd848907de13140e085b501ca3b2c7a085251f6e4b0c055800d022e284c9df82c524ed039602184c50b6a1494a588f3f183e106203cc03100aa10c423083ef23aa1004072912b112606d412c8f4924aa4e6c96992bf02de05b438e81fb0aca22a4455889b0706195403c88ff042621d2072c4310062475420093a70dfe01541f78823114e513c03c92bf04260754143800b01ca02f42538a8a84b344ac449825924a908ce0218411002200d471082331e6e106e01a82451e7e51b420cc2431e1d08ce1fd80350822004465c81c128aa3b2c78780b30465) (q (ReplayFast.packedGroup 6 0x37c66240e18c1219f206fcccb0f6a333203dcf2f0086017c03d8e20800704fc00180a280f7038423f8c2100f610ac21984211e32277491584c50bd61794007813305d101ee06f84630062017c0e481bf03aa08b403d8bb9086a458c75841bf83924cec186852f0a5a30840df8f188393037c0e481d5942a10620e4c0310c463c141248d371e1e3d0ca9f869d0b162b2a06fc05f01be08b403d894305f608f478140df942a1a946108f371e1e0bec06f83370472253a0dfd23513b9037e17d801f08fe188c980925f0d021e7c304839b00c10236269856880bf023404080df00be3cba0dbc03521c5017e021808d0102037c02f4131926e02a202fc131011a4cec610805f090e024c311915308760ca49e691af25964a9a098c08d010200d4098408da5ca0234797416d90a62144424912b147104e621d8af2811b4b9475a8139249204e4046862302fe3b7c79b81610b1a24fc5d28b4f0a722e040a1816d1d9505be2d9828482db01944344167970a4fe20a5c5910b1a43aa09cc03525ca3c92098c23d1dfd04261c79049047e414a046ca2b1e5e3ad40708c21011a04160a9847f0b6a10ec19484210ee90236070808d1a6e49240ff8f0f1e0a3d0c79b8ecb0d3a051c07c408d9842038423f80650c461a9498081290b6a10ec194808d15e6205c8d794ab09ca137c8f391b1020a14f46eb410588fe108403786a10b82277c0ee828481f3119c2c58a3d264d038601a8f2480b71b4c1524035806a025c07080351bb64b9404886a500160fbc3118a6b27ea2d7416e90c100b63dbc7188f971ea200c402a813080b7002c208805b01f20414416882f10920e0c721810923d610aca148a24826314941624109a98e3fb2082ce5720720a247d640f9a4aa05ac0058c5b207103a62c794a881c3038404b803481c3002c18990a081bf28ac15440db94563cba011c2f5004502f60d982e68177002c85040b18dd617e204ec94312de0a444a940898b7a20aa043d0812115021686083231fa2404a03fce9520fe428203dd07f1e0900d60058f2e803b08fc7574011a12204047c0400b8162007403f80850c321a3400883f9001600d4710809d01c224447ec84cf1152175c03d408587a6004203fc4090023007400880b1006a0cbc160406181b61bb2008c061006a3cfc01a80b1003a002c0c4805d002235bc025919d02ce3d0a030c0b1003a026c119401d806a3ad401a8085003a1224005818900fd007605880610c3200d4042814b0c5e0074005801109120fbc2088409098a21cc1ae86b9085630042eb93cb2862304ca5888a901c235a46b6860111e202ec10d863680c30f4c00ec0351d6a021c00e82af0c5e021400581890022074c01a8489085a0efc0808f3b00c21634044942a803b0abc0428489006a002c0c48087003a01fe1348f40803b021424480350016062403f8085006a00747a086951e09007621680850016004401a9307115202c406f80bd01761324091930b003a0e4cab7401d80e6062424482ad0d7a0c8c1f38ce719d6339461384f30a1633a400e8cf281bf10b4042800b006a1224208844317f21af42d98bf50b1a3cda05ec0bd08c210b4042800b0312017401a80df0ef616cc07480f9261e12dcab240f9806a3b2a074c77b2a7e52043138625252e12dc1fd94e881bf062424486bd28fe033619180bf87ce2fa205ec011006a012a058c08507b5021e042800b031200d424480870c5e3d0475a83bf1e31021e01a80850016062402e84891d6a1674295809300fe12141cd89f905aa476c10084bd27090216005803501620fe40428087013b016c79b83592259021e058801122f200d405f8085001611840b78f43065a0f32042c0350022002c0c4805d010a02c479f804d1d6a35bc14a842b010e3cdca1588a70c3626c2043c00b0312017400880351ade02c40498b530cae09047828081013a021c7a180df0d2e0382058c0350912104416780bd001600d4058805b225a3cda058c0351e32033407c80bd01d21a5c05840899152229c455888911260e0c04440b1801600d42088cb91e863cdc710858d016103a623080f90922229c4498347019a00d465c80e881f302f4042800b0022074c01a84891d6e0b0c78d8f39010216341ad8e22817b00d42448411059e021424180f902de041401a80c1090602f407c41058a56002c01a8f1b1e8e164495f81b7114d03e601a848908220b3c05f8035019a3ad40058035012603e43448697031201747a185a1046903e604084610922229c449834701d3192c01a8d691e3203a471040e19d96180c71040cd806a3ad4042803509120a4a05fc08507ed02f6295859d017d02765a9852b0126246432b84bf0b3a4022043c4830a5608242d0877f0e4e2a62042c00b0312004401a8623010a012c8c180d12a7e0c8c1f3895305f6021c3448641013a16340b48be722be150478291950d3a3c7a04ecf030d3a06fa043c00b0312021401a80110096460c311953f01a20c8c1f3895305f6016c88f8f36810b188c0058011006a012c8c180d1010a1a2432080871d5a1a7475d40878096460c0c480d10c4654fc1f383230126121c18682fb062a14fc79b809d0b1a31b2042c011006a012c8c1800b01a2188ca9f8323091210440428f37010e16340b191ef013a068442a88ad059e125204ec623009654fc0c4957a810f) (ReplayFast.packedGroup 6 0x425a0cdc00b21e1062e34e8691215d061e3d487a305da1b5413b416f8b4e53aa093c4dd024d055e2268dd4827f10cc0ab41078b660f52071c10701c5049e24289cc821f1c9c0cd409d85ee0272085c481027d0416264932a81db11bc51740578b1a015a071c1590399034634687ee816f0c3c085409d86021e4a02fd191205500d61888186801f00d4007805f012e3c92030cc211bcd009e075903280431c8c3a986ed096212b428c401f9e46162c790400f803e4924007401f801e0de40f6847f001e01940ff805f007e073c311802700c21e043bd87710f0e46bc37683e7003e008409383e303e618fc0f883b9021e05340684061804e07b40308d3708fe003c03281ff00be00fc0e786230c960f9c1a2953f27ea17b41438aeb23ce008407682c712ee25cc1f489c10de20e644bd81e7129d009e0f68027013a024c05b877b22de01847bb81ea81a3130c06c40b7801e02dc35080bd887605ba05bc09d08b2009c02f800f051207b40f1409d8c46017c23f81cf001e01940ff91af169e14bc03281ff0a5a4ee432340618522003a013c1ed08fe003c03281ff00be00fc0e786230c960d14a9f878712124fd42f6828715d6479c186810502fe254c4b9897713a62d0437890b126320a04338897a801f06e404e80b705f6062c23f801703fe0084007801f00be073c31180e3004e184c10a80610bda03445ba83e702ee0f8a013c47f05f6005c0ff86232a7e2424013946d038607a204ec0b70736062c05e80b705f6017c04e80e308fe005c0ff801f039e188c0308215031a0c2205ec05f016e0bec0c5809d01c6188c31783452a7e242405e409d85d60bdc15a85fb04620272071c47f016e0bec00b81ff003e017c0e7878101c5062e23f80b705f6005c0ff801f00be073c13e918327f617ec2f680e38ee2018205bc05f0c4602dc071818b04e20bac17a82b527ea0f82138cd3700be02dc071818b08fe188c1f393f5038607a41798baf264107a6311818b07ce54fc2f693f50f0e073c57581e923ce2ebc14241c3857e25ac193911b0969062e23f86230d4a28548c193010e9a34dc2f683e5044207a2071c1b91a6e07b405b805f039e11fc31180e30386062c8d780931eee45bc0f5c93f12a6253c19183370e01062e05b81ed01c6062c0f5421b828e051475e41e3a3ce3ddc4a9893f0646217a0c5c05f0386073c2f68aeb23ce0c347bb893f12ee254c191835f0e01038e0f6805f039e188c31783452a7e1e1c2f6818b15d6479c05ec1d3017a25dc4a980e303c6252c37e830b0d8107b623f86230d4a460c980827a816f02dc0f5c05f0c4654fc0e1918301a2073c23f86430c8e07ac15a91af001e00840f6896b254a086a05bc0b703870bfc13840b79a6e02dc0e1805f0bda073c23f827b22c207a41f18fb505ea07cc575863f050a479a0f4c1cf05d60c7c57591e7001e07a205bc1c305160bfc02f81cf0bda0bd457591e70042003c176827b016e25ac8eb428b851609c623f862306064cec98093210d4a09c2145c1c3037216d469b805f0bda073c57591e7003e005c00780211992258c4a789530692023a13dc05f0bda073c23f862304fa4fec2fd8771235e2bac9dc94e9003e47120e1c05f039e1e1c4e181c307860f3c13d81530b6a0a4ca8187750a0e0c143a041c380be270c0a987870bda073c23f933d03860bfc19d8aeb28e64ee20e1c5b502a61e1c60f854f15d60c1499d84210a0e061c0e1425982d6058c7b1424d849a3e340b09028849b05ac0b18f6080df11fc03281ff087601bca2242359a0e096468440bd92a6250c071828b2161011611a80450f961f4460d404597d61f0c5f640278bda073c23f8623004e191405e8373008a07a20f5c2e5049a07aa154c033006e3842149c47f00de1084149427ba67611fc1e78e3c81c7038c5a0827a854b2afc6058d530fa6307214acc1518321ebc60b4293a3f6494c183429180be0a2601f8b58850f518c91f428581da250c13f894684f7518c4b9418b8e421c8c0c58e0c804f25ac193802684b31ebc685424d926a06ec27c806e846b305c60a87c717d108ce5cc82331a1a1f4467742338f961f243e18cec843745841c6821a83172fbc0c58d5717d5086e858823f2191085629994e083ff1c9c2fb41fb83f60d349aa41fb97960d5c5ea408380d6086c68f40278106009c11841f387963ed41cf925e804f446c01341e9804207a20e4ccdb04f506de67a84bb1a2607cc3e18cfa80f72f441b1834d181a0cfc5ec405f80be07240db405f80f602448f3852f0c46017c0aa815b0f0e54fc03f834303df01fc1768399234a0e0203fc37f06fa0c7c8d2405f80f602448f3829f0392430402f81ef00fe08b40fd41ef84fa17ec0f741dd80a611c497f8797013d072602181ff00f6024417d805f006a188c0e48cd927ea54fc01680470d12175c51281dd263a517c74341dd99b2011c50a815501220bec10a41c980f6017c01a81ff01220bec53580eb16ba07740e441ff83fe010a10ed42b264a531a0ffc07b25be07fa10dc4ed085108565d9820f086608f40ea420f9fb6435410c902a83ff01ec61081ef071d07ee19b8bb483df02448f3847f05f6188c35293fb260234dc8d786091ba9079e3d7923683bb439c10c8fe483ab429c7e6943f202907261218e7e837f014c896413f80d6347c279842881bf))))) (q (q (q (ReplayFast.packedGroup 6 0xcc0f140e384fa17ec01681cd001e40fc07190c31e2e3cec0a2869108ca430c1d981e703da3acc04081e91c3d07b62c881610452076a0f4cd67006610cc005923128be3c8c25b85d7251a46fc05a41e78d22430c1d987ad02ba31bc0f39369010230cc0b08eb283cf1a4486183b318de1eb44bf8c231d92040c70f40e3801e00b40e6903f1e2e51fc2eb90ff03d2020413481e701c64cec6f641e983b6229c759912b02c20aea0f3c69108ca0aa470f81e38866517a0dbc78727ea528c1ca40bf9d363b447cf405d839a40fc016c1cd0f5a00b402e80bf03d2043c1f387ad064643042c787ad001e1aec5ae81b70f1a11bc67b86931aee3f220dbc58f214a3fc45378a62821f1e1c2e881c30e421eb417982ff0e460fa40db410b8b1e043a05fc05d0b1e00b40e687ad001e02fc08590c1076607a45ae81ed0f1a11bc0f18269012e453400681671aee3f820f1d0c1001e051412c817f03ce078a0f6c097048641d20f4c05d005a073405f810b1576003c8608f330f1a0ecc2c787ad03d21eb4237878d021643041d983ed0b1e003c35d8163021e079c30b93690c8a151463841e9801e1aec678936902c632fa0f3c6bb187215143228cc329e20d5465441e384b205fc0f18b03195d078e12c817f197d042e96f858f02161e349fa810b08de185c1f6810f8a4a058c422410b801e3cca05fc02d21a101760e6802d207501661348097004e01ac0b3402d805a01641db810b0d3a09f40e687ad25be02fa02cc02d0d3a162c0e680eb021e016402e41b5a39a1e8c3a982d480bb043c3c681cd01d6042c016869d0b1601743d6800f036a4b7c0f183b11ebe095c5cf8e5308763174076c8af114e23ec45080ec83c709f41f38cf7074a501c6708cd704ae50320dac27d039a1eb40078f611b4a095c0e183e70b0e33dca038cd6821f07340079044821700b434e8463039a003c08793b3115e23ec085878d014d042e34e827d076e06d4005858b001e3ca40f1810b001e2ef20f1c7ad03ce09dc675878b0f0e08d4195816307d20e7465e41b58b161eb40078c0917d20afc1f38b03227a1e1c14a8c19175213d42b38c04821f1a742c580eb021e0164771410f8d3a1eb47718ea90f1a095c60c9407178501660468c5c805b07343d6800f03e600b402c810f036a003c85741b5a5be1e341f383230d7633da087c271001e40640f18f5c80b31eb40078f091da61e3410e805908c6162c0058493011a3bfa02cced303e23ab2016c10f03e6118c2c581cd0f5a003c016808100b2025c5ae92df229a0264006816701d606d40f4878d04d235dc72041e98b1602640da80811d4106d609f8c090bae151432441678102120495a89210262098c9b482f1045e0a9a02cc1cd03e6043c016805903d206d202cc00f03fa3b8a016c10f03e6118c0e6805d0f5a003c10a92e516ba1aec0f6878d046600b402c83b302c6059a02cc58b0f1a342c02c8e2d1e9e10cc0818d010a1a30a202cc58b02d2016473b8d24805b4b9466c947f038608c401685d71a5e517a119c1e31ecd08c69fa8cd90386113c00681fe83db2d7497284630b1608c424988a9114e22c4444912b10ae07b411983b3049a38e41458f58849b05a4a1980e90292392a119cf8b28663a120f6ccd902b600b40f642319ed2490472e4215821e07cc0e6800f03d2085210ec58b0f5a08c210ac4630b163b8c75c849302d222c442b82151e22051407442159af60fb49fa80e30c2e0a1a087c1f3039a01743d6800f04f61e340878efd201e370c11981c307ce0c8c67b934302c632ca0e1d3f502b64a0c5bc410f801e07342c5827b0f1a07cc087823304d2070c8a68099001a151432294610c2e149447b41c388c6162c10a8f14821f003c0e6858b04f61e340f9805d0f5a08749728b5d0d76342c0e1810f050a0ecc1268166850b3e1c73e8fd302d2040c6608c29170a5462087d3f519b251fc0ad8b79089e189c312800d021e13fc00594e90846377a0e1d2e50b163d840e18e54843b1e34231858b0f5a3ac476b8169043a3c2c1d981e702ce2c0c9a18cb282cf33040b38cf6843b4fd430b825d27a20aea0f9c1cd001e1a44142827a836b026c00781b5086607cc10e8f108517040c9c54285801e162c348828505164b9475083ed08c64d7409f88a70bae190c30b948c8517003c3488f40850f4bac76742859dc6025c96f900d0503090c812427b9e3a40bc9728e8b16ba08647ee427787ce0c8c6754271801e07f480c42338b163022118cd0b0f520eac0b18cbc842b124c046c48100d61e34231858b011907f63c684630b1603ac035848109260236453808d20ae228412885ff149a4bdc21441f38102003ca3f85d7027e3a8202cc4630b16124c45388a12256002c3c687ad223e05a49ea805919824c5c2b6856f170a4fe413085210e3e136467b88c5076a21ea0f8c169119d07a63c687ad001e07a20f6d47f28022de20f5cd0b160626840c38232839b07345358f36839b07345358f2e811b120403586910b1611bc3c688af114e415c47d88a10bfe2cbc2148447011904b6310812c83d31aec60c41cd83d21a442c5878d0f5a003c0e641e9801e29ac7a041e79a162c0c67541e388c6162c24988a711424b8209ec0b30279073e15382a303fa553411741cd8d76550a0e1d34f262a4b820c5c18b21421a4c87c40bb8176) (ReplayFast.packedGroup 6 0x1cda0dfceb51e6e06fc76f41ff8902024c29581e505aa18942ce84e129d24e1428140cb81963c620c9c59d27b104ee0e490c482674d8c215950f01f90466357840481970134481804d0bf604642fd8b4b02762774262922b001a10d40998873019504ce0a985b50515046608c84c5245610d44ee81331e7e07fc2d980458d12122479b80451e85046608c81931e7d0a2e0528775168a2dda0c9c78716962e5c09dcedf03263cda08cc119218a090c2a68ef4823313145a5922b086a27748ca800d026617ac2f282db03fe16d42d9815d027645bc31f8119047107fe2f285eb098a029494f92348277154409d81ff15d508ce1198eb485133d0c2c58f36850f3c240468f02850b10d48e1427b89121a2434b8010841b119c106427780163a3a138c489001e3a7a07cc69101f1033e21a80ce84531d5c11442698166283481f4259914e44ac119424d8b8a3f92067cd1f00d6024c023809728ca02540e880cf124108e624490c9008a430a11ac48100d6139427081308467014c12e93348463040c9ba42298eb20b5210ad07d07d62e9a067c0cf0055036e2309304819b036c00580cd1e0a489484b420d88ca3e1206dd0a1019b036c1898a2b019a0774114821505120832114ca2b13a908560078214800714940b5800281c7118c071421d84aa3e9210ac77b0b760ad4a3693b108724cf41d2852f0a5a520440387212771006e11f801a81db162c076420d8016090479341fd848227220f7c7f527b9077635f800f0d7903360f781dd019a49240e641f580163bfa0f7c1ef03ea002c5158efe83eb07bc9728f0083e70e1c02141ef83ba03340e681ef001628aca3681f1847e3c320f7c0cd03ba0734a368a9e83d3119c2318eb283bb28ac89d40ed81da124a066ca2b019a492402680da83634924026419d88ae066e0b78a5e819b28ac066416d80163c8a083c00b1e51038e2339546819b10247a18011019a3cbc610843b025217045d0877b020e038c25e84c7022b476c32240e38ef610ec5d085490a3a113422c852d0e6a4f342e582e8819b03340cd8f2e819b004479780e3001e04a406640e381c6043e00590cc81c7003c61081070bae1dec83183ed28d6038c0058f231d8a3c34059836e81c73b3c7888f3b006e14940a38401110e449c52b40cd8b8210e41eb81530a5e53dcab940bd836222da05dd0a30b1a077c0ce9092802302f400890ac8043002c023922b212d004605d81dd002202f4858810f0016425c21a8021019902ee0ee801102da02f407180bb0016011c915840928523dec0758e73225d02ee7be9013081239d45ae85c51f91004605e909101c602f40b690a1202a16340f4810101c602f40ee816d0176428480a8011216205a45ae85b30b1a118c7e6817f197a045477984d3027107ae01d907883d300440b48e771cf104e6032813883cf24841ee899c83bb02f478241db837e3ab20cec1691ced05b60b680bd018a42c20b6c0bd2205059e0059096821f428405ec19d075a090419880bd02ce043c12080e31d3e10cc029912d2085059e0878241017a038c79f82b902ce3a7c019843304a607720a4c03305bd02f6120833101c6043c12081db221237e40808f3f034205240fa90690b1a05a405e816d218905e62c6817883b728ac79f41d980163e4a0a4ca2b029105b62388525028a05b452d417982f2317203ec3ed00fa432a0e1c3ed00fa36e20d8c80d073e200a0cec19d0482043c0d0c00b21d9067611b818784823cfa0b3d07f1d3d05260b5817f175101360058f248043024c21a804d0816284c2f88020818b16ec0a983d7018a4704996410f821e43da010d33b056e0082062c5bb0efe0312010c48100d64d8c68f80f509d613c42e5802103b1043e79780970561038e853824121f9033647c94651a3e172c89140bd88761dfc05e83d1078a0a4a05fd07d182102de26884c30635008617084eb10061d4401082d4816b16ccaad407d906a1b9a02cc02d22b63cbc022c0590f1a162c02240758f5a07aa022c6910f5a003c02289a118310116348800f1812002c01687ad00ea3064581804480eb061c172850f0a02142c03e84f519be30a46818d0128c634146688075016d01761e3805c80fb1404285840680bb02748c24059805a003c8ad8f40805b1eb400781cd005a016403b805d21ea40e484f8693076e043c1f3800f21ea430c12a833700f901763d681cd00ee016402e80b50d22043c06640b580ba01643d681cd00ee043c19183e7005a003c855869d17d101f6670823919ad01de0168f2d005a016402e81cd0f5a003c79d8691019a00b402c8f03047a3bc4025947e80b300b40e6827d0bf6038c5ae80591be640e47f681c321860ecc81c90c302924b947498103001e43d403b819d2072057c0b08f9704d22484870407790a601f40d8809720dd0166071802d039a003c02c80770b222d7497287ad00fe430c1d98145016a164400581db1162215c0d281a102be02fc7468161124238ca05fc1031fc63b444908f52816b4b9405f809700164534874800d02cd01fe5ae878727ea51fc04b815b00fe07bc92c4077805a435202cc0e316ba4b9413e85fb005a07343d6800f208240a46d380eb1cb23ebc232869107da070c019843300b23d9402993c703c612449878077041a175c25b900723764a348e280b481c700b407190f283c7)) (q (ReplayFast.packedGroup 6 0x2d74240806b0aee24840558189011a060417882d301f604cc2d990c5299201ea055d2b504c64b7c240806b0aee24849eb8097091202ac0278a6b03024da4178822f0d6a0a9a055d2b504c64b7c9eb8097006610cc1fc80d100be08d405580c70801034699d815103cd031e44788fb01fa5482055d00b011f090c862408da56a098c027c06b0126082a004c041004217ec004804d011e013c244800f01563d04244800f2b060ab49ae80451e6e02347a140ab809e023c99d919d0bae04fc79b408f8912003c04781070912003c02783ed07f2023c07588850866110c0558045018e3cda00fc4891e56007c09640c7851204b2055c489001e1abc3bd85bb07be03144068809074a031c3a380aa818f16ec0a693f10a1236ba057c267258102ae0058a671e19023e244800f009e10cc05580452b0600cc2489231096e023c76e8ee3011a3b92047c489001e011425985b512420f640958c1f02be07140a095831e820fb479b8621011d02ae2448edf00d64cec00784b3292e046202ec59d073608044fc91da809f0134244800f00574cec0ff40098bf60084020800900563cfc21983ed1e6e420ca15402b80560684027802b01d610cc1f68f3700ba02bc7a080ab08c60a247a185250c361a5c93c40af8c32118c019843307da3c947658525136202cc068813508b6221c1448895109e0ffc96984b70abe4cb4904807f828e3c3a02ec48908660d2a027c02b01d605340e084c90b6a047c6719173168a0664165805c80573cfc015804f1dbe01ac99d83ed27ae12cca4b89212b060bbc1ec85b5022e057c0e2814100fe3b3c30d91711e7501fe30c8f3707da45c4765404f9dbe1324035933b0966525c0a6811d05de07e2015c43327ae3d041f694310c320914453948d1de100260268f3f0082122403f8021086600240158f4104d629340af81930f363b2c7a181030286164408d924a8057122403f8041001217ec015933b090a53947a0826b018e09bc30480e08057002c0698f3f09120084020807f015e01ac1fc804f090a024c019843300120764a72931b03a21004015888b01ee22ac104924b1e8502be00580af01a7069487640af808201fc24285fb267601ac069815902260964057910684b3192c2ce8193061202d42f78104822712242fd804100fe034c0ac806b2676121400481d9015f09ac66a94e50c1602bc1648113293507661228ef681a73cfc035933b090a122400480d304d63354a7286090c160386057819309c21e7c14540d3848e3c4203fc0410bf64a3c76f404181c2034c020807f16ba0af203fca6b1ecd010606980e1004210cc2fd805303b22d7403f912d0526366412c804104be3fda12cc489001e3ef44ab8ff480ff2d74535807f22b205041348489001e014c1f68faf1f66188492e407f94d6119c219893306ca01fc4458f7283b3034c070802103b210cc5ae922f00a610cc8968ff283b303840698b5d14d63ec40ec9159028209a20ecc0e114d610fc82140d381a617ec0708a6b01220964005826104f20762130c0391f290966535864b00720762069c5fb0042038412c8b5d0912003c53583f90b3a00e407582610d5e1dec0698c790081034e1cd86af0ef6034c6f14261886648bc0058feb04bf164476842598042038412f800b0bf629ac295809108662d742ce8261090606cc16e89f90c5253a4a4a827901d609640058293048e3f52149c433245d09e62ce852b164619cc53a819284c3002c5358433007203ac9178fe884bf17ec0738b5d0c96002c5358433007203ac12cd22f1fcd066e0a886cf0e061c3c2d1852b0122120c16e89f903360c5a0dfc58d04f1038675a80e1004210cc0df80e1004212242fd82610c5e097c0f484330526011412c8490852716d41ef86af29f206dc02080e484c30084130848904be00840708f3700a60fb4103426181ce3cfa070ceb501c20084130848904bd09860058f2508ce00cc2198f3f0612057c7d5882d2256222445383ff275212dc9c28f4284bf3cfc119c00f1e81038675a80e1001608cc0108f411dbe3c940c983090f36057c7a185911ced075e0bb830909c2489c0dd811681c33ad40058233004200cc21985fb08ce10fc0e98f411ada35a46b78f250906075c24886890d2e3d0c3cd838904121de43b784e70dda297c07040e78c321a342328433286222bc47d94d9114e44ac1228053029200a440a92a91f56039c18c826104be21ba119c021086650c4453912b0465023e2448525089249e442689f1011d09de244834a849b09147e14227a3d612e210cc24503ad046617782f10b821ce408c41a58016091477640cb8282056c19181a48043008406590908043032c01080cb1e09033e0a994528197032c74480cb04ee08dc06740ef8c42542a067ce210197032c06780ee841f1c3468a8788819f1224067800f019608dc86c80cb02fb025c21f40cf8196033c077d15b041d033e065817d012201ac24092b51242098c06792df16ba025c535820b02620bc407782d3044e3ee4801821920c1089e102822713c63f4a113c66b1fb50816121901c82fb032c0be8205041f002c96f90b5012e090c82e420580163e4c57d80eb00160814126417d819617ec11b8a6b16ba083c01cc09108fa138429580390612064c16a89d9075616540be8301044d0a46018802f1f810a2e2ce84bf0226) (ReplayFast.packedGroup 6 0x13c9898149114e09fca9e404f85060a340508a70805700ac30e889b0cbe19743a285c7113d00ae38d871d0cc1000e00480031d02091c1384011812209e2001c5fb00420024008804f008201a40058003010603ac7178e9100f639fa001c0031ca63494694836b1d0a430c02b8b5d1c7d000e0348003028a01dc71c8e9b00560584428824701d23a941d38ea680ef051407183ed16ba01dc1d380070115000e7158e5d00063962045ce291c6e4eb47194077828a038c03b8e391d3600ac753816110a203a203bc1450116023403b8e9d1a7234ec02b4077828a01da046ce4501f23932045ce291c6638ec2c685ce810717ec0048011009e010401c806980160d9c04b806927ae020a034c09706ce002c045808316ba025c1b3848100d64ad4490813104c6063417880fb05a610a48c6808d074604cc034408d9bc64da40fd408b812e0d9c005808d0107090c732407b828a001e19b81610c42097415d882d1092218c003813680ef0ecc0f64003866e000a034c2431cd5000e29284630c4209744f28835109e000a027ca6b00830024710402b9c7228f474d4029a4fe1034a3e80690fb9004673c800980120084019843307f2122401581010022010403d804f011609ec0f1923109221bfc2ef88a7115644ac1c180c716ba01dc0298815029200a47d592a903ee0c6410b885910b602e450786c7044e368a03bc3f900f610cc244808b04f61244458885703c6177c08081911eba01dc7a681bf0105013e01083f9001200ac020807b002242c42448101086603440a8804f04f6078c24885df114e44ac03b8053102a05240148fab255207dc18c821710b202e49a78dca80ef45647b6404f87f212240ef90a90b164902020c009002242c4244802100560404005803308660fe4020804f01222d7405d869700ee09e47bd80db1b8e371410c849080ef12240808076817712240ef90171f9e1644118404f8b3a0024244802b002242c40208f070d2e077460485912029010629585fb0b46010424189f9009e024438181b3077a0b52027c009002242c42448021005604040198433009e12dc85686972462119c756404f8042122401580090a56168c020848313f205dc0c48011216204041fc85fb215a1a5c02784e10326077405f81bb180a075c60081d3022e0b945bf86d917a5013e0058f7b01b6371c6e2804e8083002400890b1091200840158101006610cc1068225246212dc3818040802300240108433002202ec5ae81d500121224010802b0202004405d80910bf614ac2d080d30196120c43e82090f3627e407d84ab09de42740c1880681a7168429580bb012217ec2a487790196120c16e89f90339032e05d8009091200840158101002201de2fd803900ed02ee0048489004200ac08080110866032c063408ba02e02ec85440118f5a0024244802100560404019843307f217ec2dd80d102a2022c03d80110d1248c424881e3096e229c2eb92bd2512154c895877901a62bac06a82d902ce1824a76907d209d035624486b881a7361c9a78dcc811712240808033086617ec3818385096e066c106808b2461032e01080090056010410484e103e901de2448101001642647bd80e72135010624481011e123c1c0738eac8057122400480210056010400780ca808301dc24480090042003c015804101a62d7421981d481a71dec019843302a216ec2a984b724621a246f240cb87f242c435e802c8107040c0654077801200ac0108433010601dc063cf0303b63b4a03bc0771e063b040638eac80ef1224007804108660fe490590b100ee1a2424888a722563c0c9a78eac810700240058eff001212240158083256a01ac240800f016f490c0984083801212240078f0900121224007802b004210cc04180b700d6120499d80930912003c0208033086617ec2dd877b01a612dc07a84bd098e48c46fb82e90d121b8c45b40d387da4cb407f908b02823c0c09e8ec081070024244800f005601040108033086617ec04180b7a1621a4414393a881070534240933b012616ec3bd85c927e2115c04184b7016e48c42e58689233100ae244800f0016002401084330bf60344069802b16ba00e40758f7b245e3f1a015c0d106d2189c31280090a561224007800b0bf600ac6e4859d00ba53a493840d38a5612240078033086605443818a050b9212dc10690b1031648c2015c489001e17ec01540d180123c12063c03308664d3c059816b105a2834aaa936480f7122423384630329013e06a81e28083119423190aa80130084019843307f212242fd80410012025c96f8b5d009e01ec0078a6b229a0264075800d0282002c1d3805d110a052c9ae88a91162222442b84010bae031ca3c84432695031e054813102be06349b482f1033e0b4c08181fb1fa901762958369090a0172055c24320f501ee2fd80210082002402792df012e002c2198277218a090c835404f81264f5c0358481256a24842bb8263009e29ac04c808d030203ec669918d0cea50e416a404fa56a098c96f848100d615dc49093d716ba025c055818900f6013c0c080f101f6334c8c680d1018e441a068c48100d615dc490818105e20b4c07d9369199204cc0fd90c480f702ac0c492b504c61204035857712424f5c5ae8097086602340c080f101f6334c8c6807b1ffa031e83e824d02062df203dd2df012e))) (q (q (ReplayFast.packedGroup 6 0x5140a4c13f1f99051609f90a71e0a29ac019842f0672405209cc11b003d04d609a8e9f027204d4a5940798166050c0b08078827304e409fc6ab0ecd04f62d4815103360eec08e4139814604d609a812c826f004c769413588f206b2099d1f702630434416412da5ca007a095c0d5021a02fa094c4372712005c92b81930a560b5a093c5bf2739047ea78829f05a9047604882dc82374b7c08341198d565052089c623001e11e404882d50a7203e2087d07d21a904265d284971751041e12380e2806300c40178ebe81d311dc07440f58f5a03d207fc27d03f901662aa805881fb115c0ab40fb8a62049a04ec2ef013903e66ac800e81ef1a8c00740f58c960612078c6ad144103b60a78d5a81d7167c2ea40e98b3e2b8c18b85d481cf40b4125900281cb090c0714003800615fa042d0cb106623ec03e85630d1d0006000808481c7000486040e180023cca06dc0011e6103660008e1c81ab000476d40d380023cd2068c0011fdd032e00090f6818f000474b40c1800241ca05fc0011e5902ee00090d08173000476340a780024282051c0011d29028600090f2811b000481d4083800243ea03dc00121c501de0008f2080df00046f4406b8002417a034c00120dd015e000904a809f000483b404d8002399a022c001200900fe0008fba8057000483a4021800236d200fc0011e5d00760008f9880371a2c3af95110fad002e2a789a119fd0016444825d0009002623e852b05a9001e1029002800b11cc41688f501462c340af878b2999000e2f7857c800301dc00192e5000a1a5424480030002020406684651dbe002c792924908763cdc68f8069276500160018001010200140f58166800b000c192800180064b9475a800325ca01ec002801d007e000c24489c5000e05e4000801b24920e2a003c04f008a001400189c522b2050401f800721150016027803f0006013492480828003188434a825707da01140e98467001218bc9ac801f056622a445780050002218c44d88fb0476517c25282ab0dfe00aa00ec04f007e00740019091004249240bc90d4809f002400192e508ce30841d3804d1e86492421d8f3704ba01ba01fc003091200fc0668045012e3b7a01fc0450012025c001803f0446150c075821322e90116001800925ca015c00192e500d61a54782804f001201ac00192e5011a0112041cf3702f23c12035c06b00ef000c00492e500ad01ae00192e500ee119c0508493114e44ac041924900ee01ac79b40838106000a050c00325ca163402692491e6d02360048c21074d022e3a381c881074b94026407780ee000c9728ede80f71224119800880ef000c24480cd28aa000c97280e4801301dc004406f80061a44076400980123cfa035c169057500260be800880cb05ac8b840098482000c1bc8f05000610fc01f822300121a2434680c11e82013423f8065027201bc21d923f07921e748fe84f710150026004806b00061224561843f044601ec79b81e9009a3b7c8c0858d092650f4765407b80f610fc0018129200212240358ac3001207a41f685b5004a35bc765861b163e0714554814102be45c203dc009000610fc01f8b5902d901ae0358077a5ca000a035c01d1e31013e00192e50362000a004c009009e025c026404f80064b940d24021821e0076204800280134924001c0090006008400e862f030d0126298816e806b00348a5401d803a002604b8008803b002c792801d006a08dc0274035803a00d42a6801d00060124010404f80063a22024c23d1c2900d60018e18803b007411b8f3f0006008413e80350912003c13a801d086a2ae483f822d17620106129821c806b00748ad80350006061c01040358006008413e801d0912003c142401d8012025c0018f188013000c1898020800700241208002801300740048e9e8007000c96f8040801300240278009048201aa012c5b5029a45cc264811f0382012440d80d9037a00941ce803480d70074004848904fa0cc200fc69508ca0acc0009230803b007c96f801f0006025c00e823f047a3982034c5ff271e22ba00fce21003b122400784330012002c00e801f01d601ac034807702aa025c1b28fe920da22440818211272d01de034806b003a00240058489001e42fc04b824920d901a6035801d001200cc21984650d2a48c40f184b70bae2b6c04b806880d70074004800b006610cc244800f07da3ca4232869526b248c445384b7047e3c343c38621291a44a4791401f803e1224007800b21de05448ac800b04fa00cc21984650d2a078c91885d7096e2b6c084401f801600cc2198489001e0fb479484650d2a48c425b806b265a51b400f8f2280d7002c0f84069801609f4084401d803a025c1898008803b015c004827d006610cc244800f0c5e0fb4232869526b22e7c0f19231115222bc2eb84b70dfe23ec034801d068a1e1c56d82751a7a350412a8621014e246c44d8bc70b8e12943a2828e803b007404b806900122e7c13e81f2803b01a40048b9f003901a6219800926b222bc47d86950066119491884b703c6175c13e8489001e120403580690f0e54eca4081530a92246c2ff92b5124210a49218575026101a60358481086600249ac88af11f622a434a803308ca48c425b827d0912003c1f6823f0c42246c44d85ff0a3e10a494b84e10d7a08e202bc4890465013e019843308ce) (ReplayFast.packedGroup 6 0x1a2c2a5851f01dd02961f684710149002e7a1806d0b624e7c01780530f1a004430c84710aaa01245cd8f191e4a0fb421780650a96002c25b80a5a2d60ffc2ab889c80cb11c40a0806480db0044317843d00da3b7a031cf430b6203d202dc5b1002601247a08edf01ea3d0a025cecb25be3f5c7658243072101061208011826a16c400880ed0312023c09a805b0096074c04d8db7014a0104358914700c604fc8c387810161010602581d3026a016c0478011017a4b7c076818907ce010205ecdb70ef61ab42d59393093e11346dd9297253a141405e404180b6023c96f80ed026a04f41918040827b1dec3569393093e18c4ab640418136004413a8bbf00220102076c05b14d604f42fd81350136012c0e980ed0c960294047805b202a04fe2d88b5d25be36dc04c86b1228e0e9c0319187039e1e042a3883912fe17e428b86e923724dfa008c08f00b6044c872801081db016c024804b25be29ac14040a5a5ca016a047c05b00964b7c047405b9e7e012c0e9813f026a1ac42d880a504fa03b40a2947f00b606da0a2c419009502962d886b109fa509c21e84c50b9a12640528b45036e057209fcf05027b08f40254135803e012c04c815b01c9012e0258135008504e62da8402826b025c00f404b8096010a098c201083d012e04b804b1e7d04ae0948f2482431ba436b85e70241012e2d8804b025635ac6b781350d6204c4a9f9481072904dea748548826b012c324412b8f0e04ac098c9d51e0904ae02585b10d62461c8a34129886e005a093c42f01a103ae29585a508ee4b9c73481510e0603ac276850703de000a091c78d0b1e33c208ec5a50d6e505208cc50301ce15f2088d3bd05a60c7c15340e78a661d4416a407d81ce092c03e8e4e820f0fb41f7902681df11cc310867901dd04160248f4081ff0b5407ec2e12ad1010604d804113dd036e9e984410b62132497c84a117362d7c2a440898b621e1c0824017a712005c04440d9802240ba066c4412a5502fe0989264811344649c48d97001101c602490da80db16e45cd85c310e6131450d84070a92054c10740498022012403684791b3d01b6024801115f6007a024c06d0022123404480cd00da0044481806d0022026c2ce852b017e286c024815d05f20bdc038836c819b01b400884c5292a1b8402440bf801e01b400889a50b3a14ac06d8a1b02b2041a024c00f00da120c008859d0a56131489489f9003e024408e949526ee06cc3148aef0e1a0124376406d802201b423c843d1b510226204801080db0184008915b081202e406a80d9017e50cc095882c807b004c0664011811200f4036801101f305342648ae2811300f4008809b004901de26481ca807b00f40088b5d1e3100f601e848300ee09b40074077807a022403b803d0022007c79f84c9039603fc77d4077807a01dc044c9a5002101de01e801f0d56241a01ec01116ba01dc00780f7007a026c0bf808924ae3b7c007847901ee188c0b0893f05aa03f42ff8f3708e250cc417889704ca3c9203bc0771dbe00f407c8f37286620b44248109298e4312084c2471e1d03e6008803d1dbe056404d801f118205fc0b08f370b6200cc2388b9b17022e94215818e807b00f403bcb5d002100f601e8e211b7e003a037c161174d00f60088b5d01360044036817f0b6211e403792390d121a9c01e8e1f1c26389c24d816b0b1e042201ec09b02fe16c42648441007a048c9b982e5268e03741f3833511d6518c03b8ee1026e3b747728ed502d61d7c65a407782c20c8c0d7406f80da0fb4355955324ae388c70f8e1b040d01b6008806196ba007a013c00f0b4a03e2008c011001e16c407c4011802243640088fdb00ee009c03680611cd20ad42d4848300dd01de09a8027002201dc03640d1a45a558203bd02b106e12dca4a865a80db004478c402780223f6c036802700223c6415c83f280db009c1d08061802202ea013c01121aa04d4008934f105a2124531902a802300447fc8077004e004403085ad08f214ac4fc8f3f1cd20ad409e406180ee009c008813500e6026c030806d01a248bc81b40d1a9fe208cab0904280ef00447fc8027002204d479f807721fa11e42df849f0d56049c0368033057211c4856907f22c501de09f90fd00ee10ac97d9043215a0514884407780660ce4821406d885e43b2013c0cb002304e401380110b4a04641208fcc804f0344008c011027201b4013406f8a5627e409e406d8b4a01b408c8e69056a05246e8813c80db0e84088402782720044013813480c310dc9c4806d002e44643048483084213842d293f303660ad433486630b02107c4ec86ed025e1454384851a804f04a42d285550c96009c0a5811905a1009e2d28f25206a37c46f7811d012204640d98629212e53a49f294952175004609c8135004e004424185a90a5627e400f81b90279004604d8011003d009e0398a25004e01bc030807680df16a42418033029e007a013c073144a014c037912b224e05548fc802682ab01cc51281e080df208cab0808c80c301bc030813c829f14ac38192f502e5052e217846d0066040cab09139104a208c0b288892256224c20083ff1e924b6413285d904b5052615c82b08273090409c4145820605a4a1991ff034504e609a81450272052409f90a70296049c84b414b80a646ac416884914c640520a2c1350272)) (q (ReplayFast.packedGroup 6 0x19601b91d90d6245340258345120e015e5108111001a047c02b93690151010604b8005009e00d473592df04860102027c005006a4b7c0274057813215140e4404f848e01061b3908a806b025c021804104963a7a014c02914d6002a001c4770a56141427c80030a9100ae1cd802508ee14ac16a8131072d00a620b802924d2024c17d802b020202ec02781750b52138c07d80930a56261c02b82e30069015e24280930a56131432b8a990e1a103a027c0250371001602480070009013623d809305ba167c295890726b618a4332857d0cce454c27680191aa101163c68044809702648a681ab2219011e0bd949e808b303c5ff8497183100fe2de837a804b0ad42d88d27004900ae23d80ac80432d7400bc097006e005c53582430089005e01b800f0082011c0108007074e017401f800f048600ac027801700d1011e1218056807f090c01f402184860082020c23f006f456c008c00701220044313804101c611ec1708647006e0042020c6270ee6191c01bc09725390046008802fa5be038a008c00708f65104003847b035a29ac003801101ee34aa008c007012e4b7c043822d08f603c41f3802f218643240488011006e0b5401c800d012a14fc29c80df0b1e408201cc47b016e2d9a01bc087045a43241f385b108ae11ec971849f0c761e841b8402f800e4b7c04b847b01220bec1b48a05120e167c295935b0d5a18ec1168549002643241f3808709de247c2bd837080234a643d583a914b9001e04c8113008229ac96f8b5d012e001c02582430099001e00380110db61ac448392df012e011c1218039005e005c01b4047808e432400b90c2800f025c021823d000d012696f82470091018e2a583750a91017e09680a280b71b84a74405381260b32002c0051c6d01360028f4e809700147a54049800a3e22023c0051ebd01060028fa4807300147ad4037800a3dd2017c0051ee100960028d8c803b062c00780cb0d32029a00dc0d5028602e200bc78d08de163c6bb4011800a0072005c0051d6900260028fa2800f3e04002c0410012001c05080051b6e025c53580110c5e0fac0048007021e026c0bf806f0012001c81f4009800a024400880490c5e1674295800b08ee0b5400492df233e005c9ad4009800a012400580eb202a002c004801b000a54a423b852b0b3a269473c81271f99006e00580051b6e4242005c005012e00bc005801b004a002400289a5007e0134035842f14d648bc022402f848a0042012c005007633640718011049e010a00dc005002218bc02384c5081e336410791288017001404b80430a56001406180e48013002c004852b0b3a00140488011009218bc03d92df08ee467c9ad82d5002f004c27680fd2421004e08c82d4801314ac2ce80050122012404d847d09c2064c00480e70a0617ec01c806d002d002e0538dcf000a012404d80eb0072425a002cf05003e001c79b85b1002214ac23b9529002600140058e211dbe10bc0688ecb00ee0422005c48d1e3100162468f192a5211dca8f80f91e860aa4734868925ce10ac00880490252386c295862f000a4844067819701fd00160058011096e00141ff4013809204aa005c10502fa0042003c00b003e001c005801b005e004c2aa80110136509c0128ed7286620c44658a931e3e02d4631402f80920384a138f1c8037002c0248f4100220fb400980531b15004e0058007003e509c02084710aaa0044024809b002638647128e1707da186401285251c26226c4648a931c4e1acc92b8e1b24b9004e06d800680172d74003c00b009611c4008802f23d205ac0a0800707da186c8b840078016006c01791e90282012c0038db70026026c05992b1009200dc84682a1137900de9a8884d10621494024803701b201e486740379b72095c031402f8016006c6db8007009611c40088049006e29ac0178e7b1ce20194728402f8096002c00d852514d636dc008862f005e095c05f809700f900be025800b006e29ac024802f1cb900de02580b3001628340a08098800f006c00385b700161acc250842b2a3e11d422692df012e012c2388011009218bc6db805b00da041c02f902b006e1004443912729164d4430c8147204901b60a88daf0a0e4af202dc00b003636dc00385b7019a1acc250842b0096016c9178e8880b7002c00d8011012e001c2db86b3094210ac025803720fa10048d48886800f002c2aa80110c5e026c02d800707f2025c0bf816b0429019630c821e800f001c02d801b0016012404b85b11b6e419c80180f520c9001e00d800b000e36dc03840078036002c96f81d300b616c46db90dd01ea001a031d01f204d016e535800a805f094c05f401b8016046c008400b803e4e7c005801b020a3c1412e8471007a386c04f882f112e3c940088e210496010c8268f19010a4b6200dc0491e823b7c008804b00163c142d8825d0136012413a85550c5e05a4932883311f61a3c00d81c304562e744f38b852a3241345b981031c31006e2ac8bc08017012c00586b3020a006c2e680c5002218642388f1907da05ac03f91708037002c02580cd0d66495c70d81331dbd002e0248f410096018c02d8e211e861e34008868b0c3216c42aa804900a600bc036800b085610dc76f8f191e4a0fb403280b1096e141c1ff80a5277e071444780751e1e0a6c14c88a3003502c6008861900ca) (q (ReplayFast.packedGroup 6 0x8400086ad056a009c535802101ee2af400340038006017c2d880048007000c9cf801e8007000c00f80091e4a004401280010d5a006407b8689085e01547a18f41076e003c76591eb1046224ca4784d3001a002c79b858f0089003e00080f71e821ab47a180190b6200ac01c800b1e6e01240914009803e004c78c4001801200041a28037001e005400b804100c2034c070803101aa017c349825502062f0c5bf804700ce00fa00bc015010600a40e6401580020d1401b85b30f0e31e4a518645240e189c312805a800300740c4801b00da00b40048061002e00042d98015098a12f426380bb0046045200dc02d000200740c480090082038c1d780610036003cab985b3074a022c406402d803a0624004804101c60ebc024803a8037018400b801b02ba499c0248b8a803b00742d8801d0b6a023200ec06f00e90006000806f0ef6020c00e80e300820ec45f480590ef6012401480a080031dec29b8545005a43242d880330b6a005c024800104362e2a016c77b0b3a15042d885b5005a00048ca80410092017c01a907f176d009601e8a6b0312004600880251dbe35bc017823d0086013c4ea403b97d20074041402f805e453401d80110482023a017cf3f048200ba002c00500c9011e17782ed009500fe039812e806b01cc01a40058882001201ec03d000900ee01d8004804f009c02e40398112018200dc061003500ce46080608063018405c401180060104031801100e210dc33684a10b7e00c2008c003008210dc034400380062d74017400380060132004c0192471000e004801100a201040158002802300240208051002200ac02b4011801200fc028804100a6185c4838689007210bc0178039028600cc04b907d0802223c446809911e620ec0ad8637148a0d8c0354009807e00bc5358011007210bc02a800923d500e60238013008100ae013802a802b1decab2400380060052003c0030072001a038c361000d014e029800680df349c003403d800600f202ec05d000d002e00581b4803b000c00e400180060002036c00301ad01ae001908a80d3000c8e1800680cf000c9214065a5c6001a031d2b5000d015e00190ac80a3000c853404d80063f32025c00304e5012600183e6808f000c84840418006029a01fc003212d00d6001822c805f000c782401988f6001a009c06d000d00460019014801b001c005847b0b3e14ac0094003800e00bc035800d00223cdc003802f019200440018f3e80234b7c0178011012e003400190c50156002c003802f002211eca8f80990082167c9ad852b242213b400940118016001c04b8b5d08f60192006c00b000e00bc23d8555001a2d7404b80190d6247648ad8011229a012c1a280568033001c006802f000611ec00c8d2706f6126c04c80710282057c21e90d9006a014400383ed16ba000c0408005012e0a447fc80b32412212c40981c7008500d60058007005e01c423d8099012e2d740018b670aee0a6403492df14d60104037813a803316c4017400d800e000c017847b001a006423780351e4e14941b092b5006210dc2ff82510b7e367c31084a11e361a240264035801a0064003802f23b2162423d94470d6211bc21b803f23c601247958ed91e2a1494310878d02c60fb44224019800e000c017847b1e8a3ca4aab8030801b3d04003846907de000c017847b1e7e4764aab8525007e162476f8f430c42058c00c4003800e00bc23d80031b3e000c535802f006a1acc7a1800d005e000c1d0861b04a200a478c83ed1e82357479b400d800e00bc001804704fa17ec5b3800d00ce018c03b829d229a35bcaae8043049e3c3c0a993c880ef001c017847b14ba000c023827d0bf602741ec81a9230a02646b74063800e00bc23d8a5d0006011c13e85fb013a069c04c8d6f022d011e003847b015d00d6003802f23c6000a018c007046a03ca00cc78d1089000e003802f1a5605f401786ab000600640188f1907da3d0430c846f0f1a042c76f4031800e01b40174019805e1acc0be8f42800705f479b800b000e00bc35586b3056a1a240be862f08f6027404080050b3e4d6c0298171008e14ac00189f90856185c00982fd060e00d414b829b04424b6c1908b670032003427680dd24222b8c018815d0eba1e14101840f22f64e541528f1e806b001c017847b013a011c15a81710a56167c4fc83070d664d6c35580030c5e002c003859f08f614ac009935b09f613b49088ae30082018c01a406f85a60cf4908920c8083002c003847b05c214fc3c4806f008100be03a801f005e025c1238243018101d6010801e807f00fc0034071800e11ec563404d87da21e2024c62d000d00d61bb83328057001c00580530c4a12140f2852b0b3e27e4012802a802b005401a80490a5600a408e80c3204101260148ede806b00a41238125202d00560248007001600a4038859f090e14ac4fc82dd0c52005417d893b120e4d6c15a82d70cce01342be915301d213ec27684dd006a00640068a5f0e2203748a6815c80e300a404640499e6e29ac81f400b8126001a004c10d1049001e0248009000e002a024c049001501be36a956680db10f4a25406b88f65492034c2290685013e0908138800b00147104041812611ec16a402b80561dec01ac5b1026d001601a8041000a39e2020c04f0042031a002c005012211ec5ae80970082) (ReplayFast.packedGroup 0 0x2f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33485 : (runProg 6 (evenMask 217) (s33485,get4 s33485 0) p33485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h13 h21 h22 h38 h52 h72 h77 h85 h102 h108 h110 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s33485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,Z7400,(R u1 Z3 1)⟩,⟨(R u91 Z973 91),Z4222,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),(R (R Z4872 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2606,Z6684,Z2606,Z2606⟩⟩,⟨⟨Z183,Z3615,(R (R Z7563 u52 52) u116 116),Z183⟩,⟨(R u22 Z1203 22),Z4462,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u101 Z1997 101),Z5163,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2855,(R (R Z6835 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z570,Z3833,(R (R Z7845 u52 52) u116 116),Z570⟩,⟨(R u91 Z1390 91),Z4608,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2261 108),Z5785,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2955 57),(R Z6974 u6 6),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4052,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1552 u86 86),(R (R Z4751 u8 8) u72 72),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2431,Z6101,Z2431,Z2431⟩,⟨(R u110 Z3201 110),(R (R Z7114 u52 52) u116 116),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,(R (R Z7440 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z1026,Z4270,Z1026,Z1026⟩,⟨Z1812,Z4904,Z1812,Z1812⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z6727 u6 6) u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3666,(R (R Z7663 u52 52) u116 116),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1250 u72 72) u86 86),Z4510,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5190,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2887,(R (R Z6879 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z605,Z3875,Z605,Z605⟩,⟨(R u91 Z1422 91),Z4644,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2287 37),Z5962,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7001 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4090,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z4774 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u110 Z2464 110),Z6294,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3257,Z7166,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,Z7481,(R u65 Z65 65)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z4372,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u108 Z1862 108),Z5081,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2800 u102 102),Z6755,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z472,Z3721,(R (R Z7708 u52 52) u116 116),Z472⟩,⟨Z1329,Z4544,Z1329,Z1329⟩,⟨(R u110 Z2148 110),Z5309,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2915 57),(R Z6905 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z671,(R (R Z3984 u8 8) u72 72),Z671,Z671⟩,⟨(R (R Z1498 u77 77) u85 85),Z4678,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u110 Z2367 110),(R Z6031 u6 6),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u57 Z3112 57),(R (R (R Z7032 u6 6) u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4122,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1634,(R (R Z4819 u8 8) u72 72),Z1634,Z1634⟩,⟨(R u108 Z2480 108),Z6454,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3274,Z7212,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3514,Z7526,(R u65 Z116 65)⟩,⟨Z1168,Z4420,Z1168,Z1168⟩,⟨(R u37 Z1959 37),Z5129,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2831,Z6795,Z2831,Z2831⟩⟩,⟨⟨Z511,Z3782,Z7771,Z511⟩,⟨(R u27 Z1371 27),Z4576,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2201 108),Z5659,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2938 121),(R Z6943 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 Z726 13),(R (R Z4020 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u22 Z1517 22),Z4716,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2392,(R Z6070 u6 6),Z2392,Z2392⟩,⟨(R Z3179 u46 46),Z7072,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z918,Z4170,Z918,Z918⟩,⟨Z1653,(R (R Z4848 u8 8) u72 72),Z1653,Z1653⟩,⟨Z2561,(R (R Z6554 u52 52) u116 116),Z2561,Z2561⟩,⟨Z3294,Z7257,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3314,(R (R Z7407 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z4230,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1760 u102 102),(R (R Z4885 u8 8) u72 72),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2632,(R (R Z6696 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z190 u72 72),Z3633,Z7638,(R Z190 u72 72)⟩,⟨Z1210,Z4470,Z1210,Z1210⟩,⟨Z2011,Z5170,Z2011,Z2011⟩,⟨Z2859,(R (R Z6844 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z588 u44 44),Z3854,(R (R Z7850 u52 52) u116 116),(R Z588 u44 44)⟩,⟨Z1394,Z4618,Z1394,Z1394⟩,⟨(R u108 Z2265 108),Z5848,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2975 121),(R Z6980 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,⟨(R u27 Z1559 27),(R (R Z4756 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z6126,Z2435,Z2435⟩,⟨Z3206,(R (R Z7124 u52 52) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z7448,(R u65 Z33 65)⟩,⟨Z1036,Z4282,Z1036,Z1036⟩,⟨Z1817,Z5053,Z1817,Z1817⟩,⟨(R u101 Z2738 101),Z6731,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z348 u72 72),Z3690,Z7679,(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4518,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2076 57),Z5257,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2894,(R Z6886 u6 6),Z2894,Z2894⟩⟩,⟨⟨(R u108 Z609 108),Z3880,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1426 91),Z4652,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 (R u13 Z2296 13) 37),Z5987,(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨Z3052,(R Z7007 u6 6),Z3052,Z3052⟩⟩,⟨⟨Z806,Z4098,Z806,Z806⟩,⟨(R u91 Z1597 91),(R (R Z4780 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2468 108),(R (R Z6334 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3262,Z7188,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3443,Z7503,(R u65 Z69 65)⟩,⟨(R u22 Z1106 22),Z4386,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5103,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6761,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z481,Z3752,(R (R Z7729 u52 52) u116 116),Z481⟩,⟨Z1345,Z4552,Z1345,Z1345⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5372,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u57 Z2923 57),(R Z6912 u6 6),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z683,(R (R Z3996 u8 8) u72 72),Z683,Z683⟩,⟨(R u22 Z1502 22),Z4688,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R Z6044 u6 6),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨(R u121 Z3132 121),Z7038,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4134,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1641,(R (R Z4825 u8 8) u72 72),Z1641,Z1641⟩,⟨(R u57 Z2493 57),Z6460,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3278,Z7230,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R (R Z7535 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z1183,Z4432,Z1183,Z1183⟩,⟨(R u37 Z1969 37),Z5136,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,(R (R Z6802 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z522 27),Z3787,Z7789,(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z4584,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z5728,Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R Z6948 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z733,(R (R Z4028 u8 8) u72 72),Z733,Z733⟩,⟨Z1529,Z4728,Z1529,Z1529⟩,⟨Z2403,(R (R (R Z6085 u6 6) u52 52) u116 116),Z2403,Z2403⟩,⟨(R Z3183 u46 46),Z7080,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z930 u86 86),Z4180,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1657,(R (R Z4855 u8 8) u72 72),Z1657,Z1657⟩,⟨Z2577,Z6572,Z2577,Z2577⟩,⟨Z3298,Z7263,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,Z7425,(R u65 Z21 65)⟩,⟨Z1001,Z4242,Z1001,Z1001⟩,⟨Z1765,(R (R Z4890 u8 8) u72 72),Z1765,Z1765⟩,⟨(R Z2644 u116 116),(R Z6714 u6 6),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3641,(R (R Z7648 u52 52) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1219,Z4480,Z1219,Z1219⟩,⟨(R (R Z2034 u8 8) u38 38),Z5180,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2867,Z6854,Z2867,Z2867⟩⟩,⟨⟨Z593,Z3861,Z593,Z593⟩,⟨(R u27 Z1398 27),Z4626,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2269 108),Z5857,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2979 121),(R Z6990 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z783,Z4074,Z783,Z783⟩,⟨(R u27 Z1566 27),(R (R Z4761 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,Z6178,Z2455,Z2455⟩,⟨Z3233,Z7135,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3386,Z7452,(R u1 Z38 1)⟩,⟨(R Z1040 u116 116),Z4292,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1825,Z5066,Z1825,Z1825⟩,⟨(R u22 Z2766 22),Z6740,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z406,Z3696,(R (R Z7684 u52 52) u116 116),Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4526,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2102 121),Z5262,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2901,(R Z6891 u6 6),Z2901,Z2901⟩⟩,⟨⟨(R u13 Z621 13),Z3885,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u91 Z1430 91),Z4660,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2313 101),Z6000,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7013 u6 6),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z813,Z4106,Z813,Z813⟩,⟨Z1621,(R (R Z4785 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6358,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3266,(R (R Z7198 u52 52) u116 116),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7511,Z88⟩,⟨Z1148,Z4394,Z1148,Z1148⟩,⟨(R u101 Z1897 101),Z5110,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2813,Z6781,Z2813,Z2813⟩⟩,⟨⟨Z497,Z3758,(R (R Z7744 u52 52) u116 116),Z497⟩,⟨Z1353,Z4560,Z1353,Z1353⟩,⟨(R u110 Z2162 110),Z5414,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u57 Z2929 57),(R Z6932 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4004 u8 8) u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1507,Z4696,Z1507,Z1507⟩,⟨(R u110 (R Z2380 u102 102) 110),(R Z6048 u6 6),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨(R u121 Z3142 121),Z7045,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4146,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1645,(R (R Z4831 u8 8) u72 72),Z1645,Z1645⟩,⟨(R u121 Z2525 121),(R (R Z6480 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3282,Z7237,Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R (R Z7542 u52 52) u116 116),Z139⟩,⟨(R Z1195 u85 85),Z4442,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1973 37),Z5147,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2841,Z6819,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z546 91),Z3811,(R (R Z7793 u52 52) u116 116),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z4592,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2253 108),Z5737,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2947 57),(R Z6954 u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z755,(R (R Z4036 u8 8) u72 72),Z755,Z755⟩,⟨Z1538,(R (R Z4734 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2411,(R Z6089 u6 6),Z2411,Z2411⟩,⟨(R u110 Z3192 110),Z7090,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R Z934 u86 86),Z4198,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4859 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2587,(R (R Z6588 u52 52) u116 116),Z2587,Z2587⟩,⟨Z3302,Z7270,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,Z7432,(R u65 Z25 65)⟩,⟨(R Z1014 u52 52),Z4258,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1787,(R (R Z4900 u8 8) u72 72),Z1787,Z1787⟩,⟨(R u37 Z2703 37),(R Z6721 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3651,Z7657,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1236,Z4494,Z1236,Z1236⟩,⟨(R Z2058 u102 102),Z5185,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2874,(R (R Z6874 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u108 Z600 108),Z3866,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1402 27),Z4634,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2273 108),Z5872,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6997 u6 6) u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z790,Z4082,Z790,Z790⟩,⟨(R u91 Z1580 91),(R (R Z4766 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2460 u44 44),Z6216,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3240,(R (R Z7148 u52 52) u116 116),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,Z7463,(R u1 Z45 1)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z4306,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨Z1851,Z5072,Z1851,Z1851⟩,⟨Z2780,Z6746,Z2780,Z2780⟩⟩,⟨⟨(R Z455 u77 77),Z3713,Z7695,(R Z455 u77 77)⟩,⟨Z1307,Z4534,Z1307,Z1307⟩,⟨(R (R Z2140 u44 44) u46 46),Z5274,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R Z2908 u116 116),(R Z6899 u6 6),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R Z3976 u8 8) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u21 (R u13 Z1467 13) 21),Z4668,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u110 Z2359 110),Z6025,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u108 Z3097 108),(R Z7028 u6 6),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z822,Z4114,Z822,Z822⟩,⟨Z1627,(R (R Z4789 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u110 Z2476 110),(R (R Z6386 u52 52) u116 116),(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3270,Z7205,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3508,Z7519,(R u1 Z100 1)⟩,⟨(R u21 Z1160 21),Z4404,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1902 101),Z5115,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,Z6788,Z2824,Z2824⟩⟩,⟨⟨Z507,Z3763,(R (R Z7763 u52 52) u116 116),Z507⟩,⟨Z1357,Z4568,Z1357,Z1357⟩,⟨(R Z2194 u44 44),Z5587,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2933 121),(R Z6937 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4012 u8 8) u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1512,Z4706,Z1512,Z1512⟩,⟨Z2385,(R Z6060 u6 6),Z2385,Z2385⟩,⟨(R u121 Z3150 121),Z7051,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u22 Z896 22),Z4158,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1649,(R (R Z4842 u8 8) u72 72),Z1649,Z1649⟩,⟨Z2547,(R (R Z6518 u52 52) u116 116),Z2547,Z2547⟩,⟨Z3289,Z7245,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3578,(R (R Z7557 u52 52) u116 116),(R Z164 u8 8)⟩,⟨Z1199,Z4450,Z1199,Z1199⟩,⟨(R u101 Z1987 101),Z5156,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2850,(R (R Z6825 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R (R Z7813 u52 52) u116 116),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z4600,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2257 108),Z5750,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2951 57),(R Z6958 u6 6),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z768,(R (R Z4044 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1547 u86 86),(R (R Z4740 u8 8) u72 72),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2418,(R Z6094 u6 6),Z2418,Z2418⟩,⟨(R u110 Z3196 110),Z7108,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u27 Z945 27),Z4214,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R (R Z4864 u8 8) u72 72),Z1712,Z1712⟩,⟨(R Z2591 u116 116),Z6618,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3306,(R (R Z7287 u52 52) u116 116),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3311,Z7401,(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z4224,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),(R (R Z4876 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2613,Z6688,Z2613,Z2613⟩⟩,⟨⟨Z187,Z3616,Z7564,Z187⟩,⟨(R u22 Z1205 22),Z4464,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u101 Z1998 101),Z5165,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,Z6836,Z2856,Z2856⟩⟩,⟨⟨Z576,Z3835,Z7846,Z576⟩,⟨(R u91 Z1391 91),Z4610,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2262 108),Z5813,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2956 57),(R Z6977 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4054,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1553,(R (R Z4752 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2432,Z6102,Z2432,Z2432⟩,⟨Z3202,Z7115,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7441,(R u65 Z30 65)⟩,⟨Z1027,Z4276,Z1027,Z1027⟩,⟨Z1813,Z4917,Z1813,Z1813⟩,⟨(R u101 Z2729 101),(R Z6728 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3668,Z7664,(R Z326 u5 5)⟩,⟨(R (R Z1251 u72 72) u86 86),Z4512,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u57 Z2067 57),Z5191,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2888,(R (R Z6880 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u108 Z606 108),Z3876,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1423 91),Z4646,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),Z5974,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7004 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4092,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u110 Z2465 110),Z6303,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3258,(R (R Z7167 u52 52) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R (R Z7483 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z4374,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R Z1867 u116 116),Z5084,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6756,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z475,Z3722,(R (R Z7723 u52 52) u116 116),Z475⟩,⟨Z1330,Z4546,Z1330,Z1330⟩,⟨(R u110 Z2150 110),Z5312,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2916 57),(R Z6906 u6 6),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z3986 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R (R Z1499 u77 77) u85 85),Z4680,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u110 Z2368 110),(R Z6034 u6 6),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u57 Z3116 57),(R (R (R Z7033 u6 6) u52 52) u116 116),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4123,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1635,(R (R Z4822 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2481,Z6456,Z2481,Z2481⟩,⟨Z3275,Z7213,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,(R (R Z7527 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z1180,Z4422,Z1180,Z1180⟩,⟨(R u37 Z1960 37),Z5132,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2833,Z6796,Z2833,Z2833⟩⟩,⟨⟨Z512,Z3783,(R (R Z7772 u52 52) u116 116),Z512⟩,⟨(R u27 Z1372 27),Z4578,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2203 108),Z5668,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2939 121),(R Z6944 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z4022 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u22 Z1518 22),Z4718,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2394,(R Z6081 u6 6),Z2394,Z2394⟩,⟨Z3180,Z7074,Z3180,Z3180⟩⟩,⟨⟨Z924,Z4172,Z924,Z924⟩,⟨Z1654,(R (R Z4849 u8 8) u72 72),Z1654,Z1654⟩,⟨(R Z2563 u52 52),(R (R Z6556 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3295,Z7260,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3315,Z7408,(R (R u1 Z18 1) u5 5)⟩,⟨Z985,Z4232,Z985,Z985⟩,⟨(R Z1761 u102 102),(R (R Z4886 u8 8) u72 72),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2639,(R (R Z6698 u52 52) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z191,Z3635,(R (R Z7639 u52 52) u116 116),Z191⟩,⟨(R u22 Z1212 22),Z4474,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2028,Z5171,Z2028,Z2028⟩,⟨Z2861,Z6846,Z2861,Z2861⟩⟩,⟨⟨(R Z589 u44 44),Z3858,(R (R Z7851 u52 52) u116 116),(R Z589 u44 44)⟩,⟨(R u27 Z1395 27),Z4620,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2266 108),Z5849,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2976 121),(R Z6982 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z778,Z4068,Z778,Z778⟩,⟨(R u27 Z1560 27),(R (R Z4757 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2443,Z6130,Z2443,Z2443⟩,⟨Z3211,Z7126,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R (R Z7449 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R Z1037 u116 116),Z4286,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1818,Z5059,Z1818,Z1818⟩,⟨(R u101 Z2740 101),Z6733,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z349 u72 72),Z3691,Z7680,(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4520,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2093 121),Z5258,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2895,(R Z6887 u6 6),Z2895,Z2895⟩⟩,⟨⟨(R u108 Z610 108),Z3881,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1427 91),Z4654,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5990,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7008 u6 6),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z807,Z4100,Z807,Z807⟩,⟨(R u91 Z1598 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2469,(R (R Z6336 u52 52) u116 116),Z2469,Z2469⟩,⟨Z3263,Z7191,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,Z7504,(R u65 Z70 65)⟩,⟨(R u22 Z1108 22),Z4388,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1894 101),Z5105,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,Z6762,Z2806,Z2806⟩⟩,⟨⟨Z484,Z3754,Z7731,Z484⟩,⟨Z1347,Z4554,Z1347,Z1347⟩,⟨(R u108 Z2158 108),Z5401,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2924 57),(R (R (R Z6913 u6 6) u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z708,(R (R Z3998 u8 8) u72 72),Z708,Z708⟩,⟨Z1504,Z4690,Z1504,Z1504⟩,⟨(R u110 (R Z2377 u102 102) 110),(R Z6045 u6 6),(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨(R u121 Z3136 121),Z7039,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4136,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1642,(R (R Z4826 u8 8) u72 72),Z1642,Z1642⟩,⟨(R u121 Z2516 121),Z6475,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3279,Z7233,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,Z7536,(R u65 Z127 65)⟩,⟨Z1184,Z4434,Z1184,Z1184⟩,⟨(R u37 Z1970 37),Z5137,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2838,Z6803,Z2838,Z2838⟩⟩,⟨⟨(R u27 Z531 27),Z3789,Z7790,(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z4586,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2250 108),Z5734,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2943 121),(R Z6949 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u13 Z739 13),(R (R Z4030 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1530,Z4730,Z1530,Z1530⟩,⟨Z2404,(R (R (R Z6086 u6 6) u52 52) u116 116),Z2404,Z2404⟩,⟨(R Z3184 u46 46),Z7081,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R Z931 u86 86),Z4182,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1658,(R (R Z4856 u8 8) u72 72),Z1658,Z1658⟩,⟨Z2584,Z6582,Z2584,Z2584⟩,⟨Z3299,Z7264,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,Z7426,(R u65 Z22 65)⟩,⟨Z1003,Z4246,Z1003,Z1003⟩,⟨Z1773,(R (R Z4894 u8 8) u72 72),Z1773,Z1773⟩,⟨(R Z2645 u116 116),(R Z6716 u6 6),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3642,Z7649,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1226 u8 8),Z4482,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5181,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2868,Z6858,Z2868,Z2868⟩⟩,⟨⟨(R u108 Z595 108),Z3862,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1399 27),Z4628,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2270 108),Z5869,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2980 121),(R Z6991 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z784,Z4076,Z784,Z784⟩,⟨(R u27 Z1570 27),(R (R Z4762 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2456 u44 44) u46 46),Z6190,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3234,(R (R Z7141 u52 52) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,Z7453,(R u1 Z39 1)⟩,⟨(R Z1041 u116 116),Z4294,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1831,Z5069,Z1831,Z1831⟩,⟨(R u22 Z2768 22),Z6743,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3707,Z7685,(R u13 (R u1 Z411 1) 13)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4528,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z5264,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2905,(R Z6896 u6 6),Z2905,Z2905⟩⟩,⟨⟨(R u13 Z628 13),Z3891,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1446,Z4662,Z1446,Z1446⟩,⟨(R u101 Z2316 101),(R (R Z6014 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7014 u6 6),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z815,Z4108,Z815,Z815⟩,⟨Z1622,(R (R Z4786 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u110 (R u108 Z2473 108) 110),Z6362,(R u110 (R u108 Z2473 108) 110),(R u110 (R u108 Z2473 108) 110)⟩,⟨Z3267,Z7200,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3470,Z7513,(R u1 Z89 1)⟩,⟨(R u21 Z1151 21),Z4396,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1898 101),Z5112,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2815,Z6782,Z2815,Z2815⟩⟩,⟨⟨Z499,Z3759,Z7745,Z499⟩,⟨Z1354,Z4562,Z1354,Z1354⟩,⟨Z2170,Z5415,Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R Z6934 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4006 u8 8) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u22 Z1508 22),Z4698,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u110 (R Z2381 u102 102) 110),(R Z6057 u6 6),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨(R u121 Z3143 121),Z7048,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z883,Z4150,Z883,Z883⟩,⟨Z1646,(R (R Z4834 u8 8) u72 72),Z1646,Z1646⟩,⟨(R u121 Z2529 121),Z6494,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,Z7238,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z7543,Z141⟩,⟨(R Z1196 u85 85),Z4444,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1974 37),Z5153,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2843,Z6820,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z548 91),Z3816,(R (R Z7808 u52 52) u116 116),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z4594,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2254 108),Z5747,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z6955 u6 6) u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R (R Z4038 u8 8) u72 72),Z758,Z758⟩,⟨Z1539,(R (R Z4737 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2414,(R Z6090 u6 6),Z2414,Z2414⟩,⟨Z3193,(R (R Z7091 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R Z935 u86 86),Z4202,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4860 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2588 u116 116),Z6612,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3303,(R (R Z7283 u52 52) u116 116),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,Z7433,(R u65 Z26 65)⟩,⟨Z1016,Z4262,Z1016,Z1016⟩,⟨Z1788,(R (R Z4901 u8 8) u72 72),Z1788,Z1788⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6722 u6 6),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z300,Z3661,Z7658,Z300⟩,⟨Z1245,Z4498,Z1245,Z1245⟩,⟨(R (R Z2059 u72 72) u102 102),Z5187,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2875,Z6876,Z2875,Z2875⟩⟩,⟨⟨Z602,Z3868,Z602,Z602⟩,⟨(R u27 Z1403 27),Z4636,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2274 108),(R Z5954 u6 6),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6998 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z796,Z4084,Z796,Z796⟩,⟨(R u91 Z1584 91),(R (R Z4767 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2461 u44 44) u46 46),(R (R Z6218 u52 52) u116 116),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3245,(R (R Z7163 u52 52) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R (R Z7464 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4308,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1853 108),Z5074,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2781,Z6747,Z2781,Z2781⟩⟩,⟨⟨Z459,Z3715,(R (R Z7701 u52 52) u116 116),Z459⟩,⟨Z1319,Z4536,Z1319,Z1319⟩,⟨(R Z2141 u44 44),Z5275,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2909,(R Z6900 u6 6),Z2909,Z2909⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z3978 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1477,Z4670,Z1477,Z1477⟩,⟨(R u110 Z2361 110),Z6027,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R Z3100 u116 116),(R Z7029 u6 6),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z824 u72 72),Z4116,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1628,(R (R Z4792 u8 8) u72 72),Z1628,Z1628⟩,⟨(R u110 Z2477 110),(R (R Z6387 u52 52) u116 116),(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3271,Z7207,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3509,Z7521,(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z4406,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1903 101),Z5116,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2827,(R (R Z6789 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨Z508,Z3775,(R (R Z7764 u52 52) u116 116),Z508⟩,⟨Z1358,Z4570,Z1358,Z1358⟩,⟨(R Z2195 u44 44),Z5596,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2934 121),(R Z6938 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4014 u8 8) u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1513,Z4708,Z1513,Z1513⟩,⟨Z2386,(R Z6062 u6 6),Z2386,Z2386⟩,⟨Z3155,Z7068,Z3155,Z3155⟩⟩,⟨⟨Z898,Z4160,Z898,Z898⟩,⟨Z1650,(R (R Z4845 u8 8) u72 72),Z1650,Z1650⟩,⟨Z2551,Z6522,Z2551,Z2551⟩,⟨Z3291,(R (R Z7253 u52 52) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3579,Z7558,(R Z166 u8 8)⟩,⟨(R Z1200 u85 85),Z4454,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1988 101),Z5158,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2852,Z6827,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z557 91),Z3824,(R (R Z7814 u52 52) u116 116),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z4602,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2258 108),Z5751,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2952 57),(R Z6971 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,(R (R Z4046 u8 8) u72 72),Z770,Z770⟩,⟨(R Z1548 u86 86),(R (R Z4744 u8 8) u72 72),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2427,(R Z6096 u6 6),Z2427,Z2427⟩,⟨(R u110 Z3198 110),Z7109,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u27 Z954 27),Z4216,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,(R (R Z4865 u8 8) u72 72),Z1726,Z1726⟩,⟨Z2592,(R (R Z6674 u52 52) u116 116),Z2592,Z2592⟩,⟨Z3307,(R (R Z7288 u52 52) u116 116),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3312,Z7403,(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z4226,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1752,(R (R Z4879 u8 8) u72 72),Z1752,Z1752⟩,⟨(R Z2616 u52 52),(R (R Z6690 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3620,Z7565,(R Z188 u72 72)⟩,⟨Z1206,Z4466,Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z5168,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2857,Z6837,Z2857,Z2857⟩⟩,⟨⟨Z577,Z3839,Z7848,Z577⟩,⟨(R u91 Z1392 91),Z4614,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2263 108),Z5834,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z6978 u6 6) u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z775,Z4056,Z775,Z775⟩,⟨(R u27 Z1554 27),(R (R Z4754 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,Z6114,Z2433,Z2433⟩,⟨(R u110 Z3203 110),Z7116,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z7442,(R u65 Z31 65)⟩,⟨Z1029,Z4278,Z1029,Z1029⟩,⟨Z1814,Z4923,Z1814,Z1814⟩,⟨(R u101 Z2732 101),(R Z6729 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z343,Z3670,Z7665,Z343⟩,⟨(R Z1252 u72 72),Z4514,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u57 Z2070 57),Z5192,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2889,Z6881,Z2889,Z2889⟩⟩,⟨⟨(R u108 Z607 108),Z3877,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),Z4648,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 (R u13 Z2291 13) 37),Z5985,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7005 u6 6) u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4094,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z4777 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2466 108),Z6312,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3259,(R (R Z7168 u52 52) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R (R Z7484 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z4382,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u37 Z1879 37),Z5085,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6759,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z478,Z3724,(R (R Z7727 u52 52) u116 116),Z478⟩,⟨Z1331,Z4548,Z1331,Z1331⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5366,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z2917 57),(R Z6908 u6 6),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u13 Z674 13),(R (R Z3988 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1500,Z4682,Z1500,Z1500⟩,⟨(R u110 Z2371 110),(R Z6036 u6 6),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u57 Z3117 57),(R Z7034 u6 6),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4126,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1636,(R (R Z4823 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2488,Z6457,Z2488,Z2488⟩,⟨Z3276,Z7228,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,Z7529,(R u65 Z118 65)⟩,⟨Z1181,Z4426,Z1181,Z1181⟩,⟨(R u37 Z1961 37),Z5134,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,Z6797,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z515 27),Z3784,Z7774,(R u27 Z515 27)⟩,⟨(R u27 Z1374 27),Z4580,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2205 108),Z5713,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2940 121),(R Z6945 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z729,(R (R Z4024 u8 8) u72 72),Z729,Z729⟩,⟨(R u22 Z1520 22),Z4724,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2395,(R Z6082 u6 6),Z2395,Z2395⟩,⟨(R Z3181 u46 46),Z7077,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z925,Z4174,Z925,Z925⟩,⟨Z1655,(R (R Z4850 u8 8) u72 72),Z1655,Z1655⟩,⟨Z2573,Z6558,Z2573,Z2573⟩,⟨Z3296,(R (R Z7261 u52 52) u116 116),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3316,Z7409,(R u65 Z19 65)⟩,⟨Z989,Z4234,Z989,Z989⟩,⟨Z1762,(R (R Z4887 u8 8) u72 72),Z1762,Z1762⟩,⟨(R Z2641 u116 116),(R (R Z6700 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3637,Z7643,(R Z192 u72 72)⟩,⟨(R u22 Z1214 22),Z4476,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2032 u38 38),Z5175,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2862,Z6851,Z2862,Z2862⟩⟩,⟨⟨(R Z590 u44 44),Z3859,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),Z4622,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2267 108),Z5850,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2977 121),(R Z6983 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z780,Z4070,Z780,Z780⟩,⟨(R u27 Z1564 27),(R (R Z4758 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2444,(R (R Z6154 u52 52) u116 116),Z2444,Z2444⟩,⟨Z3219,Z7132,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z7450,Z35⟩,⟨(R Z1038 u116 116),Z4288,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1819,Z5061,Z1819,Z1819⟩,⟨(R Z2748 u85 85),Z6737,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z350 u72 72),Z3692,(R (R Z7682 u52 52) u116 116),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4522,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2096 121),Z5259,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2899,(R Z6889 u6 6),Z2899,Z2899⟩⟩,⟨⟨(R u108 Z611 108),Z3882,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1428 91),Z4656,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5994,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3074 u52 52),(R Z7011 u6 6),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z809,Z4102,Z809,Z809⟩,⟨Z1606,(R (R Z4782 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2470,Z6338,Z2470,Z2470⟩,⟨Z3264,Z7194,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3446,(R (R Z7508 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u22 Z1110 22),Z4390,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1895 101),Z5106,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2807,Z6763,Z2807,Z2807⟩⟩,⟨⟨Z488,Z3756,(R (R Z7737 u52 52) u116 116),Z488⟩,⟨Z1350,Z4556,Z1350,Z1350⟩,⟨(R u110 Z2160 110),Z5402,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 Z2926 57),(R Z6914 u6 6),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4000 u8 8) u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u22 Z1505 22),Z4692,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u110 Z2378 110),(R Z6046 u6 6),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u121 Z3137 121),Z7041,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4138,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1643,(R (R Z4827 u8 8) u72 72),Z1643,Z1643⟩,⟨(R u121 Z2519 121),Z6476,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3280,(R (R Z7234 u52 52) u116 116),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3569,Z7537,(R u65 Z129 65)⟩,⟨Z1193,Z4436,Z1193,Z1193⟩,⟨(R u37 Z1971 37),Z5141,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2839,Z6804,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z541 91),Z3791,(R (R Z7791 u52 52) u116 116),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z4588,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2251 108),Z5735,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2945 121),(R Z6950 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z742,(R (R Z4032 u8 8) u72 72),Z742,Z742⟩,⟨Z1533,Z4732,Z1533,Z1533⟩,⟨Z2406,(R (R (R Z6087 u6 6) u52 52) u116 116),Z2406,Z2406⟩,⟨Z3186,Z7083,Z3186,Z3186⟩⟩,⟨⟨(R Z932 u86 86),Z4186,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4857 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,Z6584,Z2585,Z2585⟩,⟨Z3300,Z7267,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R (R Z7430 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z1010,Z4250,Z1010,Z1010⟩,⟨Z1782,(R (R Z4898 u8 8) u72 72),Z1782,Z1782⟩,⟨Z2646,(R Z6717 u6 6),Z2646,Z2646⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3644,Z7650,(R (R Z295 u72 72) u102 102)⟩,⟨Z1232,Z4486,Z1232,Z1232⟩,⟨(R (R Z2037 u8 8) u38 38),Z5183,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2869,(R (R Z6859 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z596,Z3863,Z596,Z596⟩,⟨(R u27 Z1400 27),Z4630,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2271 108),Z5870,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2981 121),(R Z6992 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z787,Z4078,Z787,Z787⟩,⟨(R u27 Z1571 27),(R (R Z4764 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2457 u44 44) u46 46),Z6194,(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,⟨Z3236,Z7143,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,(R (R Z7457 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z4298,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u108 Z1846 108),Z5070,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u22 Z2771 22),(R (R Z6744 u52 52) u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,Z7688,(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4530,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,Z5266,Z2112,Z2112⟩,⟨(R Z2906 u116 116),(R (R (R Z6897 u6 6) u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u13 Z634 13),(R (R Z3974 u8 8) u72 72),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1447,Z4664,Z1447,Z1447⟩,⟨(R u110 Z2356 110),(R (R Z6016 u52 52) u116 116),(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u108 Z3090 108),(R Z7015 u6 6),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z816,Z4110,Z816,Z816⟩,⟨Z1625,(R (R Z4787 u8 8) u72 72),Z1625,Z1625⟩,⟨(R u110 (R u108 Z2474 108) 110),Z6370,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,⟨Z3268,Z7203,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3472,Z7514,(R u1 Z92 1)⟩,⟨(R u21 Z1152 21),Z4400,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),Z5113,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2819,Z6783,Z2819,Z2819⟩⟩,⟨⟨Z501,Z3760,(R (R Z7759 u52 52) u116 116),Z501⟩,⟨Z1355,Z4564,Z1355,Z1355⟩,⟨(R Z2191 u44 44),Z5417,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2931 121),(R Z6935 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z714,(R (R Z4008 u8 8) u72 72),Z714,Z714⟩,⟨(R u22 Z1509 22),Z4702,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2382,(R Z6058 u6 6),Z2382,Z2382⟩,⟨(R u121 Z3144 121),(R (R Z7049 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z887,Z4154,Z887,Z887⟩,⟨Z1647,(R (R Z4838 u8 8) u72 72),Z1647,Z1647⟩,⟨Z2537,Z6498,Z2537,Z2537⟩,⟨Z3284,Z7239,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z161,Z3575,Z7544,Z161⟩,⟨(R Z1197 u85 85),Z4446,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1985 101),Z5154,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2845,Z6821,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z550 91),Z3820,Z7810,(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z4596,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2255 108),Z5748,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2949 57),(R Z6956 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z759,(R (R Z4040 u8 8) u72 72),Z759,Z759⟩,⟨Z1542,(R (R Z4738 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2415,(R Z6091 u6 6),Z2415,Z2415⟩,⟨(R u110 Z3194 110),Z7094,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z936,Z4206,Z936,Z936⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4861 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2589 u116 116),(R (R Z6614 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3304,Z7285,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,Z7434,(R u65 Z27 65)⟩,⟨Z1018,Z4264,Z1018,Z1018⟩,⟨Z1799,(R (R Z4902 u8 8) u72 72),Z1799,Z1799⟩,⟨(R u37 Z2712 37),(R Z6723 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3663,Z7659,(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1248 u72 72) u86 86),Z4502,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R (R Z2060 u72 72) u102 102),Z5188,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2879,Z6877,Z2879,Z2879⟩⟩,⟨⟨Z603,Z3873,Z603,Z603⟩,⟨(R u27 Z1404 27),Z4638,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2275 108),(R Z5956 u6 6),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6999 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4086,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),(R (R Z4770 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R (R Z6219 u52 52) u116 116),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3246,Z7164,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,Z7467,(R u65 Z63 65)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z4310,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u108 Z1855 108),Z5076,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2784,Z6750,Z2784,Z2784⟩⟩,⟨⟨Z463,Z3716,Z7702,Z463⟩,⟨Z1324,Z4538,Z1324,Z1324⟩,⟨(R u110 (R u108 Z2144 108) 110),Z5294,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R Z2910 u116 116),(R Z6902 u6 6),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z3980 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R (R Z1494 u77 77) u85 85),Z4672,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u110 Z2362 110),(R Z6029 u6 6),(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3105,(R Z7030 u6 6),Z3105,Z3105⟩⟩,⟨⟨(R Z825 u72 72),Z4118,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1629,(R (R Z4793 u8 8) u72 72),Z1629,Z1629⟩,⟨(R u108 Z2478 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3272,Z7210,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3510,Z7522,(R u1 Z103 1)⟩,⟨(R u21 Z1164 21),Z4414,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5127,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2829,Z6791,Z2829,Z2829⟩⟩,⟨⟨Z509,Z3776,(R (R Z7765 u52 52) u116 116),Z509⟩,⟨(R u27 Z1364 27),Z4572,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2197 108),Z5639,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2935 121),(R Z6941 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z718 u77 77),(R (R Z4016 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u22 Z1514 22),Z4710,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2388,(R Z6066 u6 6),Z2388,Z2388⟩,⟨Z3158,Z7070,Z3158,Z3158⟩⟩,⟨⟨(R u22 Z901 22),Z4162,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1651,(R (R Z4846 u8 8) u72 72),Z1651,Z1651⟩,⟨Z2558,Z6526,Z2558,Z2558⟩,⟨Z3292,Z7255,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3613,(R (R Z7561 u52 52) u116 116),(R Z167 u8 8)⟩,⟨Z1201,Z4456,Z1201,Z1201⟩,⟨(R u101 Z1995 101),Z5161,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,Z6829,Z2853,Z2853⟩⟩,⟨⟨Z560,Z3828,(R (R Z7843 u52 52) u116 116),Z560⟩,⟨(R u91 Z1388 91),Z4604,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2259 108),Z5752,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2953 57),(R Z6972 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4048 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1550 u86 86),(R (R Z4745 u8 8) u72 72),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2429,(R Z6098 u6 6),Z2429,Z2429⟩,⟨Z3199,Z7110,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z967 91),Z4218,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1733 u38 38),(R (R Z4866 u8 8) u72 72),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2593 u116 116),(R (R Z6676 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3308,Z7290,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3313,Z7406,(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z4228,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1759 u102 102),(R (R Z4882 u8 8) u72 72),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2619 u52 52),(R (R Z6694 u52 52) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z189 u72 72),Z3632,Z7633,(R Z189 u72 72)⟩,⟨Z1208,Z4468,Z1208,Z1208⟩,⟨(R u101 Z2000 101),Z5169,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,Z6839,Z2858,Z2858⟩⟩,⟨⟨Z582,Z3840,(R (R Z7849 u52 52) u116 116),Z582⟩,⟨(R u91 Z1393 91),Z4616,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2264 108),Z5847,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2974 121),(R Z6979 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z776 u77 77),Z4058,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u27 Z1558 27),(R (R Z4755 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z6124,Z2434,Z2434⟩,⟨(R u110 Z3204 110),Z7118,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z7444,(R u65 Z32 65)⟩,⟨Z1032,Z4280,Z1032,Z1032⟩,⟨Z1815,Z5008,Z1815,Z1815⟩,⟨(R u101 Z2734 101),(R Z6730 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3689,(R (R Z7678 u52 52) u116 116),(R Z347 u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),Z4516,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u57 Z2074 57),Z5235,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2893,Z6883,Z2893,Z2893⟩⟩,⟨⟨Z608,Z3879,Z608,Z608⟩,⟨(R u91 Z1425 91),Z4650,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 (R u13 Z2294 13) 37),Z5986,(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7006 u6 6),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z804,Z4096,Z804,Z804⟩,⟨(R u91 Z1596 91),(R (R Z4778 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2467 108),Z6332,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3260,(R (R Z7169 u52 52) u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3441,(R (R Z7485 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z4384,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u37 Z1885 37),Z5086,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6760 u52 52) u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z480,Z3750,(R (R Z7728 u52 52) u116 116),Z480⟩,⟨Z1344,Z4550,Z1344,Z1344⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5370,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 Z2921 57),(R Z6909 u6 6),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u13 Z677 13),(R (R Z3994 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1501,Z4684,Z1501,Z1501⟩,⟨(R u110 Z2374 110),(R Z6042 u6 6),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u57 Z3118 57),(R Z7035 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4128,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1640,(R (R Z4824 u8 8) u72 72),Z1640,Z1640⟩,⟨(R u57 Z2490 57),Z6459,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3277,Z7229,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,Z7530,(R u65 Z125 65)⟩,⟨Z1182,Z4430,Z1182,Z1182⟩,⟨(R u37 Z1962 37),Z5135,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2836,Z6798,Z2836,Z2836⟩⟩,⟨⟨(R u27 Z518 27),Z3786,(R (R Z7787 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R u27 Z1376 27),Z4582,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2207,Z5721,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z6947 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z732,(R (R Z4026 u8 8) u72 72),Z732,Z732⟩,⟨Z1527,Z4726,Z1527,Z1527⟩,⟨Z2401,(R Z6084 u6 6),Z2401,Z2401⟩,⟨(R Z3182 u46 46),(R (R Z7078 u52 52) u116 116),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z929,Z4178,Z929,Z929⟩,⟨Z1656,(R (R Z4852 u8 8) u72 72),Z1656,Z1656⟩,⟨Z2574,Z6570,Z2574,Z2574⟩,⟨Z3297,Z7262,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z7424,(R u65 Z20 65)⟩,⟨Z995,Z4238,Z995,Z995⟩,⟨(R Z1763 u102 102),(R (R Z4888 u8 8) u72 72),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2642 u116 116),(R Z6713 u6 6),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3639,Z7647,(R Z193 u72 72)⟩,⟨(R u22 Z1216 22),Z4478,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5177,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2863,(R (R Z6852 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z592,Z3860,Z592,Z592⟩,⟨(R u27 Z1397 27),Z4624,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2268 108),Z5851,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z6988 u6 6) u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z781,Z4072,Z781,Z781⟩,⟨(R u27 Z1565 27),(R (R Z4759 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2445,Z6174,Z2445,Z2445⟩,⟨Z3232,(R (R Z7133 u52 52) u116 116),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,Z7451,(R u1 Z37 1)⟩,⟨(R Z1039 u116 116),Z4290,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1822,Z5065,Z1822,Z1822⟩,⟨Z2753,Z6739,Z2753,Z2753⟩⟩,⟨⟨Z352,Z3694,(R (R Z7683 u52 52) u116 116),Z352⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4524,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2100 121),Z5261,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2900,(R Z6890 u6 6),Z2900,Z2900⟩⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,⟨(R u91 Z1429 91),Z4658,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5996,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R Z3075 u44 44),(R (R (R Z7012 u6 6) u52 52) u116 116),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z810,Z4104,Z810,Z810⟩,⟨Z1620,(R (R Z4783 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2471,Z6340,Z2471,Z2471⟩,⟨Z3265,Z7197,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z87,Z3449,Z7509,Z87⟩,⟨(R u22 Z1113 22),Z4392,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1896 101),Z5107,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2811,Z6779,Z2811,Z2811⟩⟩,⟨⟨Z492,Z3757,Z7739,Z492⟩,⟨Z1351,Z4558,Z1351,Z1351⟩,⟨(R u110 Z2161 110),Z5404,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u57 Z2927 57),(R Z6915 u6 6),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z711,(R (R Z4002 u8 8) u72 72),Z711,Z711⟩,⟨Z1506,Z4694,Z1506,Z1506⟩,⟨(R u110 (R Z2379 u102 102) 110),(R Z6047 u6 6),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨(R u121 Z3138 121),Z7042,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4142,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1644,(R (R Z4828 u8 8) u72 72),Z1644,Z1644⟩,⟨(R u121 Z2523 121),(R (R Z6478 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3281,Z7235,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,Z7541,(R u65 Z130 65)⟩,⟨Z1194,Z4438,Z1194,Z1194⟩,⟨(R u37 Z1972 37),Z5144,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2840,Z6818,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),Z3792,(R (R Z7792 u52 52) u116 116),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z4590,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2252 108),Z5736,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2946,(R Z6951 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z744,(R (R Z4034 u8 8) u72 72),Z744,Z744⟩,⟨Z1536,(R (R Z4733 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2407,(R (R (R Z6088 u6 6) u52 52) u116 116),Z2407,Z2407⟩,⟨(R u110 Z3187 110),Z7087,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z933,Z4190,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4858 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,(R (R Z6586 u52 52) u116 116),Z2586,Z2586⟩,⟨Z3301,(R (R Z7268 u52 52) u116 116),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z7431,(R u65 Z24 65)⟩,⟨(R Z1011 u52 52),Z4252,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1786,(R (R Z4899 u8 8) u72 72),Z1786,Z1786⟩,⟨Z2700,(R Z6719 u6 6),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3645,(R (R Z7656 u52 52) u116 116),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1234,Z4492,Z1234,Z1234⟩,⟨Z2054,Z5184,Z2054,Z2054⟩,⟨Z2873,Z6860,Z2873,Z2873⟩⟩,⟨⟨(R u108 Z598 108),Z3864,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1401 27),Z4632,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2272 108),Z5871,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2982 121),(R Z6996 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z789,Z4080,Z789,Z789⟩,⟨(R u27 Z1572 27),(R (R Z4765 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2458 u44 44) u46 46),Z6198,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3237,Z7147,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,Z7458,(R u1 Z44 1)⟩,⟨(R u22 (R u21 Z1047 21) 22),Z4300,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R u108 Z1849 108),Z5071,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2774 u38 38),Z6745,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3712,(R (R Z7693 u52 52) u116 116),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4532,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,Z5273,Z2117,Z2117⟩,⟨(R Z2907 u116 116),(R Z6898 u6 6),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z3975 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z4666,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u110 Z2358 110),Z6022,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u108 Z3094 108),(R (R (R Z7027 u6 6) u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z819,Z4112,Z819,Z819⟩,⟨Z1626,(R (R Z4788 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u110 Z2475 110),(R (R Z6385 u52 52) u116 116),(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨Z3269,Z7204,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3475,(R (R Z7518 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z1158,Z4402,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5114,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2821,Z6785,Z2821,Z2821⟩⟩,⟨⟨Z506,Z3762,Z7761,Z506⟩,⟨Z1356,Z4566,Z1356,Z1356⟩,⟨(R Z2193 u44 44),Z5538,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2932 121),(R Z6936 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4010 u8 8) u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u22 Z1511 22),Z4704,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2383,(R Z6059 u6 6),Z2383,Z2383⟩,⟨(R u121 Z3149 121),Z7050,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u22 Z894 22),Z4156,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1648,(R (R Z4839 u8 8) u72 72),Z1648,Z1648⟩,⟨Z2541,Z6514,Z2541,Z2541⟩,⟨Z3288,(R (R Z7244 u52 52) u116 116),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3577,Z7545,(R Z163 u8 8)⟩,⟨(R Z1198 u85 85),Z4448,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1986 101),Z5155,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2847,Z6824,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z554 91),Z3822,(R (R Z7812 u52 52) u116 116),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z4598,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2256 108),Z5749,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2950 57),(R Z6957 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z760,(R (R Z4042 u8 8) u72 72),Z760,Z760⟩,⟨Z1545,(R (R Z4739 u8 8) u72 72),Z1545,Z1545⟩,⟨Z2416,(R Z6092 u6 6),Z2416,Z2416⟩,⟨Z3195,Z7107,Z3195,Z3195⟩⟩,⟨⟨(R u27 Z941 27),Z4210,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4862 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2590 u116 116),(R (R Z6616 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3305,Z7286,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,Z7439,(R u65 Z28 65)⟩,⟨Z1021,Z4266,Z1021,Z1021⟩,⟨Z1808,(R (R Z4903 u8 8) u72 72),Z1808,Z1808⟩,⟨(R u37 Z2714 37),(R Z6726 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3665,Z7662,(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1249 u86 86),Z4506,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R (R Z2061 u72 72) u102 102),Z5189,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R Z2881 u52 52),(R (R Z6878 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u108 Z604 108),Z3874,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1421 91),Z4642,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,Z5958,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7000 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4088,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),(R (R Z4772 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u110 Z2463 110),Z6226,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3251,Z7165,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R (R Z7479 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z4370,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u108 Z1859 108),Z5079,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2790,Z6753,Z2790,Z2790⟩⟩,⟨⟨Z471,Z3718,Z7703,Z471⟩,⟨Z1326,Z4542,Z1326,Z1326⟩,⟨(R u108 Z2147 108),Z5297,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2911 u116 116),(R Z6903 u6 6),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u13 (R Z644 u5 5) 13),(R (R Z3982 u8 8) u72 72),(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R Z1495 u85 85),Z4676,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2365 110),(R Z6030 u6 6),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u57 Z3106 57),(R (R (R Z7031 u6 6) u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z826,Z4120,Z826,Z826⟩,⟨Z1631,(R (R Z4815 u8 8) u72 72),Z1631,Z1631⟩,⟨(R u108 Z2479 108),Z6390,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3273,(R (R Z7211 u52 52) u116 116),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,Z7523,(R u65 Z115 65)⟩,⟨Z1167,Z4418,Z1167,Z1167⟩,⟨Z1958,Z5128,Z1958,Z1958⟩,⟨Z2830,Z6794,Z2830,Z2830⟩⟩,⟨⟨Z510,Z3780,Z7766,Z510⟩,⟨(R u27 Z1369 27),Z4574,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2198 108),Z5649,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2936 121),(R (R (R Z6942 u6 6) u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z724,(R (R Z4018 u8 8) u72 72),Z724,Z724⟩,⟨(R u22 Z1515 22),Z4714,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2389,(R Z6068 u6 6),Z2389,Z2389⟩,⟨Z3173,Z7071,Z3173,Z3173⟩⟩,⟨⟨Z911,Z4166,Z911,Z911⟩,⟨Z1652,(R (R Z4847 u8 8) u72 72),Z1652,Z1652⟩,⟨Z2560,Z6536,Z2560,Z2560⟩,⟨Z3293,Z7256,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z175,Z3614,(R (R Z7562 u52 52) u116 116),Z175⟩,⟨(R u22 Z1202 22),Z4458,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u101 Z1996 101),Z5162,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,Z6830,Z2854,Z2854⟩⟩,⟨⟨Z565,Z3830,(R (R Z7844 u52 52) u116 116),Z565⟩,⟨(R u91 Z1389 91),Z4606,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2260 108),Z5773,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2954 57),(R Z6973 u6 6),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z772 u77 77),Z4050,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1551 u86 86),(R (R Z4747 u8 8) u72 72),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2430,(R Z6100 u6 6),Z2430,Z2430⟩,⟨(R u110 Z3200 110),Z7113,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u91 Z971 91),Z4220,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),(R (R Z4867 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,Z6682,Z2594,Z2594⟩,⟨Z3309,Z7399,Z3309,Z3309⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33485 ok33485)
