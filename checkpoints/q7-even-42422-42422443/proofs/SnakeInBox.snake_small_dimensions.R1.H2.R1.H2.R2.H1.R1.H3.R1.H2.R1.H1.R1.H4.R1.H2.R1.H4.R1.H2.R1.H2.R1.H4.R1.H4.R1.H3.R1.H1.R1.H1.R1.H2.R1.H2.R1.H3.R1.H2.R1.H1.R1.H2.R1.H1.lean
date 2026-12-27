import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s18802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530592428078) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 7305649318299359805448) (lf 1433647) (lf 1433647)) (lf 1745045) (lf 3195139)) (node (node (lf 1155085) (lf 963880284506996808) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 114359544709146) (lf 3825541145) (lf 3825541145)) (lf 53332690001951) (lf 3506491)) (node (node (lf 10671562903) (lf 1080990363735162982) (lf 10671562903) (lf 10671562903)) (lf 12819226783) (lf 16711983305) (lf 3539321)) (node (node (lf 10773348927598900822020) (lf 1008901985586118702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1679555) (lf 16712114389) (lf 878307491057238046))) (node (node (node (lf 1335435) (lf 963869285632622644) (lf 1335435) (lf 1335435)) (node (lf 1369155863667154984) (lf 108861046964236) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 16711868629) (lf 3293453)) (node (node (lf 11879440525) (lf 1008922877850550356) (lf 11879440525) (lf 11879440525)) (node (lf 104466222637210) (lf 108864268189756) (lf 104466222637210) (lf 104466222637210)) (lf 1843297) (lf 3490121)) (node (node (lf 10404369013426366930962) (lf 1144050654123114616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1614019) (lf 16846266603) (lf 954870333587488792)) (node (node (lf 3154452519) (lf 963886880033259604) (lf 3154452519) (lf 3154452519)) (lf 15906513101) (lf 17114833147) (lf 94569275416616))) (node (node (node (lf 9463472261) (lf 900827140340645946) (lf 9463472261) (lf 9463472261)) (node (lf 16174817457) (lf 107761669537806) (lf 16174817457) (lf 16174817457)) (lf 16711950489) (lf 3359007)) (node (node (lf 1812111379) (lf 1026938375871692886) (lf 1812111379) (lf 1812111379)) (node (lf 106115557187765) (lf 108862657576996) (lf 106115557187765) (lf 106115557187765)) (lf 64328208785445) (lf 3408215)) (node (node (lf 10537361557) (lf 954857689472204828) (lf 10537361557) (lf 10537361557)) (lf 98530627489893313900199942) (lf 9298226494919463764140) (lf 756690508633669660)) (node (node (lf 31338833158153) (lf 8855274923874838855732) (lf 31338833158153) (lf 31338833158153)) (lf 14966989007) (lf 139104664527037) (lf 1134999474403246120))) (node (node (node (lf 13355901063) (lf 1008911878976176192) (lf 13355901063) (lf 13355901063)) (node (lf 1396149973103722518) (lf 114359142055956) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14967070931) (lf 3211569)) (node (node (lf 99516339658901) (lf 1117015862219309152) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084401006900703232156) (lf 129755660517446) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1612345298024710182) (lf 3244397)) (node (node (lf 999903581552427150) (lf 9150611967044938924060) (lf 999903581552427150) (lf 999903581552427150)) (lf 14027399367) (lf 2056419) (lf 1008913529384468508)) (node (node (lf 163834346455074) (lf 9298276029010826690656) (lf 163834346455074) (lf 163834346455074)) (lf 5839167571) (lf 8523817057) (lf 123158389948512)))) (node (node (node (node (lf 286739) (lf 1116988374428614702) (lf 286739) (lf 286739)) (node (lf 3154436111) (lf 103363220307976) (lf 3154436111) (lf 3154436111)) (lf 16443416725) (lf 3416479)) (node (node (lf 147336437276676) (lf 1035937878545055816) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416622761) (lf 96767358402586) (lf 12416622761) (lf 12416622761)) (lf 123710025162911) (lf 3375425)) (node (node (lf 1253401) (lf 1135033559263707238) (lf 1253401) (lf 1253401)) (lf 4362575921) (lf 16174882985) (lf 3539325)) (node (node (lf 125906229436579) (lf 864793394579767354) (lf 125906229436579) (lf 125906229436579)) (lf 1695939) (lf 16980549813) (lf 963857191004717086))) (node (node (node (lf 1597603) (lf 1026927929504596020) (lf 1597603) (lf 1597603)) (node (lf 12953460911) (lf 1146892) (lf 12953460911) (lf 12953460911)) (lf 15101255833) (lf 3244303)) (node (node (lf 14027202703) (lf 1035944475614822484) (lf 14027202703) (lf 14027202703)) (node (lf 137451705688218) (lf 122058944790596) (lf 137451705688218) (lf 137451705688218)) (lf 15101321425) (lf 3293515)) (node (node (lf 8043618172539944263818) (lf 9371846792941266337816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1613893) (lf 1639378441399517284) (lf 1026904287253135384)) (node (node (lf 11745435815) (lf 1117010366875762774) (lf 11745435815) (lf 11745435815)) (lf 13758931085) (lf 17114816747) (lf 878307491728326696))) (node (node (node (lf 10000375941) (lf 1080971125435793466) (lf 10000375941) (lf 10000375941)) (node (lf 11363464596172608667668) (lf 129751902421006) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1117010369560772760) (lf 3326245)) (node (node (lf 14161240211) (lf 1117010364661170262) (lf 14161240211) (lf 14161240211)) (node (lf 103916399599773) (lf 107764756545596) (lf 103916399599773) (lf 103916399599773)) (lf 15369789605) (lf 3539287)) (node (node (lf 12684861589) (lf 1144008873822109724) (lf 12684861589) (lf 12684861589)) (lf 8486430125394151096454) (lf 7584194609) (lf 878297595318222876)) (node (node (lf 10920724715757726105608) (lf 9150593972437638709312) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14966972559) (lf 2089087) (lf 95669055479854))) (node (node (node (lf 9740061028098481635332) (lf 1035933476740448320) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564839) (lf 6936714443421567451156) (lf 1564839) (lf 1564839)) (lf 16980386005) (lf 3473717)) (node (node (lf 6641530511650192507012) (lf 1144037459983581280) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362592315) (lf 127008761233574) (lf 3482023)) (node (node (lf 319523) (lf 1080958479173025822) (lf 319523) (lf 319523)) (lf 13490512009) (lf 8389599349) (lf 1080949681804935196)) (node (node (lf 130304007577765) (lf 76974940848136) (lf 130304007577765) (lf 130304007577765)) (lf 14295916691) (lf 8523620417) (lf 131954482970736)))) (node (node (node (node (lf 1204357) (lf 1144021519413788718) (lf 1204357) (lf 1204357)) (node (lf 104465417232526) (lf 108860778528776) (lf 104465417232526) (lf 104465417232526)) (lf 1540282755446358038) (lf 3383707)) (node (node (lf 1215997190170861574) (lf 1117002671837872200) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953526425) (lf 107763145932836) (lf 12953526425) (lf 12953526425)) (lf 140202699579551) (lf 3178821)) (node (node (lf 10330428896601853558792) (lf 1117024658312331376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 869299194305118384) (lf 1080990369708572840) (lf 94568201674776)) (node (node (lf 125906229436549) (lf 1135009372222488634) (lf 125906229436549) (lf 125906229436549)) (lf 1794243) (lf 2039929) (lf 1026927928028200990))) (node (node (node (lf 1409359877) (lf 1116991672963498036) (lf 1409359877) (lf 1409359877)) (node (lf 11879686313) (lf 122055186694156) (lf 11879686313) (lf 11879686313)) (lf 15101239497) (lf 3408153)) (node (node (lf 14027202697) (lf 1117009268907638868) (lf 14027202697) (lf 14027202697)) (node (lf 68723839311931) (lf 1622086) (lf 68723839311931) (lf 68723839311931)) (lf 15504023779) (lf 3260753)) (node (node (lf 15944730714125) (lf 8855148809891132719132) (lf 15944730714125) (lf 15944730714125)) (lf 11953940559313576148996) (lf 132507057823917) (lf 1080971123154092056)) (node (node (lf 15503515811) (lf 1117024660526923888) (lf 15503515811) (lf 15503515811)) (lf 1695823) (lf 2072701) (lf 963862688562855976))) (node (node (node (lf 13221666949) (lf 1144016569262653498) (lf 13221666949) (lf 13221666949)) (node (lf 103915996881045) (lf 103363622961166) (lf 103915996881045) (lf 103915996881045)) (lf 8255168603) (lf 3457321)) (node (node (lf 46730922074131) (lf 1144031962425442390) (lf 46730922074131) (lf 46730922074131)) (node (lf 139101174472885) (lf 129754989428796) (lf 139101174472885) (lf 139101174472885)) (lf 15906676901) (lf 3391845)) (node (node (lf 52228882915343) (lf 8855392004271011168284) (lf 52228882915343) (lf 52228882915343)) (lf 40136939708425) (lf 16175177905) (lf 864776899690758172)) (node (node (lf 11879653543) (lf 9372062987713613070400) (lf 11879653543) (lf 11879653543)) (lf 1513271053890756686) (lf 17114808510) (lf 105564660129856))) (node (node (node (lf 92919001325703) (lf 1116998270033264704) (lf 92919001325703) (lf 92919001325703)) (node (lf 1515577) (lf 8191201126827155750932) (lf 1515577) (lf 1515577)) (lf 1135030266031145164) (lf 3408183)) (node (node (lf 7822230220957683957892) (lf 1080989264223535204) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8523341883) (lf 16712081639) (lf 3539315)) (node (node (lf 124255955353763) (lf 9371846796239801221150) (lf 124255955353763) (lf 124255955353763)) (lf 1646789) (lf 8389566565) (lf 1134992877333479452)) (node (node (lf 103915460010125) (lf 7305577260705321746440) (lf 103915460010125) (lf 103915460010125)) (lf 1531287650685304900) (lf 8389533793) (lf 138551552737404)))) (node (node (node (node (lf 1204359) (lf 900818890849321012) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 84671790792716) (lf 62125695688745) (lf 62125695688745)) (lf 14430134471) (lf 3326217)) (node (node (lf 10671480967) (lf 1144024269602144328) (lf 10671480967) (lf 10671480967)) (node (lf 1531963) (lf 107763951239216) (lf 1531963) (lf 1531963)) (lf 9371954918371161194654) (lf 3342661)) (node (node (lf 10268876937) (lf 1144046256076603504) (lf 10268876937) (lf 10268876937)) (lf 106115490054320) (lf 1925227) (lf 864774700667502616)) (node (node (lf 8412526037914533249156) (lf 1008916279237279816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925259) (lf 2056315) (lf 1116999920575774750))) (node (node (node (lf 2483134469) (lf 1144013270727770164) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 84671925010446) (lf 16174686381) (lf 16174686381)) (lf 14295834777) (lf 3162395)) (node (node (lf 114361021612172) (lf 1144030866671910996) (lf 114361021612172) (lf 114361021612172)) (node (lf 35738221977629) (lf 1818718) (lf 35738221977629) (lf 35738221977629)) (lf 59930162520133) (lf 3391829)) (node (node (lf 1279055281468424204) (lf 783720903631814684) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 8412634141899923931268) (lf 9298240007368016167116) (lf 1135014318682636312)) (node (node (lf 1384489) (lf 1144050656337707128) (lf 1384489) (lf 1384489)) (lf 6375989319) (lf 16980599021) (lf 1080956278874701864))) (node (node (node (lf 4764852231) (lf 954868683447631936) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675520925844) (lf 90169885884436) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1827035) (lf 3195179)) (node (node (lf 46732801187861) (lf 1035951068926492768) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996946589) (lf 122058944790596) (lf 103915996946589) (lf 103915996946589)) (lf 130307497435301) (lf 3506535)) (node (node (lf 855771350710796430) (lf 9150548916650155622428) (lf 855771350710796430) (lf 855771350710796430)) (lf 1477224663142137864) (lf 958547) (lf 954848892238331932)) (node (node (lf 11342749833) (lf 9371954905720602493000) (lf 11342749833) (lf 11342749833)) (lf 15101206729) (lf 8523849841) (lf 116559776407636))) (node (node (node (lf 7379454317793297612932) (lf 1144019867797536832) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639541) (lf 114359142055956) (lf 8120639541) (lf 8120639541)) (lf 1135026967093543068) (lf 3522871)) (node (node (lf 1677910023) (lf 1135032459752079460) (lf 1677910023) (lf 1677910023)) (lf 12953575583) (lf 15503794345) (lf 3424633)) (node (node (lf 55528894308389) (lf 1116987276863143976) (lf 55528894308389) (lf 55528894308389)) (lf 745551) (lf 7852564533) (lf 756691608145297438)) (node (node (lf 1062952877965025444) (lf 108860778528776) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1745107) (lf 8121098305) (lf 864786795295408174))))) (node (node (node (node (node (lf 286725) (lf 1035935128356700206) (lf 286725) (lf 286725)) (node (lf 3288719375) (lf 90169080578056) (lf 3288719375) (lf 3288719375)) (lf 16443416773) (lf 3227907)) (node (node (lf 147336437276676) (lf 1008916277022687304) (lf 147336437276676) (lf 147336437276676)) (node (lf 8120639529) (lf 122056126218266) (lf 8120639529) (lf 8120639529)) (lf 69825498701855) (lf 3522875)) (node (node (lf 14429642899) (lf 1080990367493259366) (lf 14429642899) (lf 14429642899)) (lf 17114325167) (lf 16711983273) (lf 3187075)) (node (node (lf 10773348927599102173188) (lf 1135002775152721966) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1794253) (lf 16712114357) (lf 900806796221415454))) (node (node (node (lf 1597579) (lf 1008905281906409524) (lf 1597579) (lf 1597579)) (node (lf 132503030849709) (lf 114358605185036) (lf 132503030849709) (lf 132503030849709)) (lf 14430150809) (lf 3326221)) (node (node (lf 14026924173) (lf 1026937272601968724) (lf 14026924173) (lf 14026924173)) (node (lf 137451705696443) (lf 122058407919676) (lf 137451705696443) (lf 137451705696443)) (lf 6510338129) (lf 3162443)) (node (node (lf 10404369013426501148690) (lf 1144050657881211000) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1630403) (lf 1941613) (lf 963853892469833752)) (node (node (lf 6912548903) (lf 1117009267364134996) (lf 6912548903) (lf 6912548903)) (lf 14027432077) (lf 16980599019) (lf 107213927809064))) (node (node (node (lf 10000343173) (lf 1008908580441292858) (lf 10000343173) (lf 10000343173)) (node (lf 8855301943827497320616) (lf 108861181181966) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16711753881) (lf 3440927)) (node (node (lf 1812127763) (lf 1035945571368353878) (lf 1812127763) (lf 1812127763)) (node (lf 106115557187757) (lf 107763951239216) (lf 106115557187757) (lf 106115557187757)) (lf 13134604257418382426148) (lf 3424599)) (node (node (lf 10537361549) (lf 1080958479038808092) (lf 10537361549) (lf 10537361549)) (lf 98531217785703672605851654) (lf 9298240007367613317292) (lf 878294296783290396)) (node (node (lf 31339370061833) (lf 9371846808334429126708) (lf 31339370061833) (lf 31339370061833)) (lf 14027448463) (lf 16980549821) (lf 1135014319756378152))) (node (node (node (lf 1122313) (lf 1008913531800387648) (lf 1122313) (lf 1122313)) (node (lf 1564857) (lf 122055723565076) (lf 1564857) (lf 1564857)) (lf 14967070875) (lf 3309873)) (node (node (lf 99516071190661) (lf 1117015865977405536) (lf 99516071190661) (lf 99516071190661)) (node (lf 9298023808194401697948) (lf 122059750096976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 196819494158374) (lf 3309933)) (node (node (lf 1335331) (lf 9372062967922403770396) (lf 1335331) (lf 1335331)) (lf 114912455614601) (lf 2056403) (lf 1026906486276390940)) (node (node (lf 163834346553378) (lf 9372063005305799114848) (lf 163834346553378) (lf 163834346553378)) (lf 6107603027) (lf 8523817025) (lf 125355869429860)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116999921649516590) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4228243471) (lf 8191237149027105013768) (lf 4228243471) (lf 4228243471)) (lf 1761367) (lf 3482023)) (node (node (lf 11611119757) (lf 1080973871060746312) (lf 11611119757) (lf 11611119757)) (node (lf 12416622745) (lf 8191201130125690634266) (lf 12416622745) (lf 12416622745)) (lf 140202833862815) (lf 3408193)) (node (node (lf 31337759285257) (lf 1135033563021803622) (lf 31337759285257) (lf 31337759285257)) (lf 11806208975238779568176) (lf 16711753897) (lf 3383707)) (node (node (lf 99517413531813) (lf 954865387127341114) (lf 99517413531813) (lf 99517413531813)) (lf 1794255) (lf 16443547861) (lf 963877533244899358))) (node (node (node (lf 7158066364012550996100) (lf 1035926879670681652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607919) (lf 6936714439023520940044) (lf 132504104607919) (lf 132504104607919)) (lf 16711868617) (lf 3326223)) (node (node (lf 11879424137) (lf 1080980468130512980) (lf 11879424137) (lf 11879424137)) (node (lf 1548349) (lf 129755526299716) (lf 1548349) (lf 1548349)) (lf 1843409) (lf 3178833)) (node (node (lf 8043618171440365453450) (lf 7379409283991684235292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 55531042054213) (lf 1639378441600868452) (lf 1026927927625547800)) (node (node (lf 11342766215) (lf 1135024765385277526) (lf 11342766215) (lf 11342766215)) (lf 1941709) (lf 17114816731) (lf 900827139132686376))) (node (node (node (lf 11074117765) (lf 1116994971498381370) (lf 11074117765) (lf 11074117765)) (node (lf 11363716799950966136868) (lf 1163278) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1117015867253129368) (lf 3375401)) (node (node (lf 945840594210685075) (lf 1117010368419266646) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 139100906021037) (lf 108864268189756) (lf 139100906021037) (lf 139100906021037)) (lf 130307497681061) (lf 3318163)) (node (node (lf 12684861581) (lf 7822320292945868685340) (lf 12684861581) (lf 12684861581)) (lf 8486466157489704943750) (lf 62129722499121) (lf 810733704162213916)) (node (node (lf 10920724719606218145800) (lf 9298167925027583557696) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1712209) (lf 8523604031) (lf 98967590363188))) (node (node (node (lf 9740205143286557491204) (lf 1035935129564659776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1564823) (lf 7231916391796985692180) (lf 1564823) (lf 1564823)) (lf 15101239453) (lf 3506485)) (node (node (lf 7822122132367603810436) (lf 1144037463741677664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362592303) (lf 16175128805) (lf 3391859)) (node (node (lf 811043) (lf 1116987276192055326) (lf 811043) (lf 811043)) (lf 14027399365) (lf 8121131109) (lf 1080971123422527516)) (node (node (lf 103915728511117) (lf 78074452492296) (lf 103915728511117) (lf 103915728511117)) (lf 14430134419) (lf 8389599345) (lf 136350985707640)))) (node (node (node (node (lf 1335429) (lf 878304193998700596) (lf 1335429) (lf 1335429)) (node (lf 104465350049934) (lf 122054918258696) (lf 104465350049934) (lf 104465350049934)) (lf 1540278906820018198) (lf 3178761)) (node (node (lf 1216014782356905990) (lf 1135017066589290568) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711688377) (lf 122056797306916) (lf 16711688377) (lf 16711688377)) (lf 140202699514015) (lf 3195205)) (node (node (lf 1261038683667218440) (lf 1117024662070427760) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 106115624304824) (lf 1117019166727536808) (lf 107213927677976)) (node (node (lf 6641602578041397330052) (lf 1144016571477246010) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1925315) (lf 206716307144760) (lf 1080950781316562974))) (node (node (node (lf 2483101701) (lf 1116999922052169780) (lf 2483101701) (lf 2483101701)) (node (lf 132503030833321) (lf 81373390077966) (lf 132503030833321) (lf 132503030833321)) (lf 16711950549) (lf 3424537)) (node (node (lf 96766553849992) (lf 1135023663659057236) (lf 96766553849992) (lf 96766553849992)) (node (lf 33539064504349) (lf 129756331606096) (lf 33539064504349) (lf 33539064504349)) (lf 15504007331) (lf 3293521)) (node (node (lf 33537051025421) (lf 9150296715071022415900) (lf 33537051025421) (lf 33537051025421)) (lf 11953940565910645915652) (lf 139104396091565) (lf 1116976279800709144)) (node (node (lf 11745419399) (lf 1135039059036438640) (lf 11745419399) (lf 11745419399)) (lf 5436465223) (lf 68727732019261) (lf 1008898684836642856))) (node (node (node (lf 13221798021) (lf 1144021520219095098) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460773) (lf 129751902421006) (lf 134702859460773) (lf 134702859460773)) (lf 6376087579) (lf 3506473)) (node (node (lf 29139004497941) (lf 1144031966183538774) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557073053) (lf 8191246189211708604484) (lf 106115557073053) (lf 106115557073053)) (lf 16443547845) (lf 3359079)) (node (node (lf 52228882882575) (lf 9150539909450900865052) (lf 52228882882575) (lf 52228882882575)) (lf 44535120453641) (lf 16174948529) (lf 878307490923020316)) (node (node (lf 97318121808009) (lf 9372081002112122585152) (lf 97318121808009) (lf 97318121808009)) (lf 1513271053890756680) (lf 140204511576254) (lf 107215270019136))) (node (node (node (lf 92919001325701) (lf 1116999922857476160) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362543157) (lf 8191237155624174780436) (lf 4362543157) (lf 4362543157)) (lf 1008926177527169180) (lf 3424567)) (node (node (lf 7822230220957885309060) (lf 1080989267981631588) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228243487) (lf 16175128777) (lf 3252619)) (node (node (lf 1351717) (lf 954857690277511208) (lf 1351717) (lf 1351717)) (lf 13490495625) (lf 8389566549) (lf 1135014318951071772)) (node (node (lf 130303739076749) (lf 81372987424776) (lf 130303739076749) (lf 130303739076749)) (lf 1531287650685304852) (lf 8389533761) (lf 139649520590974)))) (node (node (node (node (lf 1335431) (lf 900827139937992756) (lf 1335431) (lf 1335431)) (node (lf 62126769446953) (lf 90169349013516) (lf 62126769446953) (lf 62126769446953)) (lf 14967038151) (lf 3178765)) (node (node (lf 11745353871) (lf 963886877818667092) (lf 11745353871) (lf 11745353871)) (node (lf 4094124059) (lf 129754184122416) (lf 4094124059) (lf 4094124059)) (lf 9371954918371161129118) (lf 3162439)) (node (node (lf 828746454143238280) (lf 1144046259834699888) (lf 828746454143238280) (lf 828746454143238280)) (lf 565315) (lf 8255283307) (lf 878307490654584856)) (node (node (lf 8412526040113556504708) (lf 1080973873275338824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8634058124478226382986) (lf 8523849851) (lf 1135014319085289502))) (node (node (node (lf 4630618117) (lf 1144021519816441908) (lf 4630618117) (lf 4630618117)) (node (lf 12953460905) (lf 90169483231246) (lf 12953460905) (lf 12953460905)) (lf 16711852185) (lf 3195163)) (node (node (lf 114361021612168) (lf 1008923973604081750) (lf 114361021612168) (lf 114361021612168)) (node (lf 68723839311901) (lf 1933420) (lf 68723839311901) (lf 68723839311901)) (lf 59930162520101) (lf 3424597)) (node (node (lf 1279055281468375052) (lf 810742501396086812) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 8412670172895966150788) (lf 9298240007368016167084) (lf 1143997877564981272)) (node (node (lf 22542605918217) (lf 1144052855360962684) (lf 22542605918217) (lf 22542605918217)) (lf 5302181903) (lf 139105067180221) (lf 1080971124227833896))) (node (node (node (lf 9597689991) (lf 954870336271843392) (lf 9597689991) (lf 9597689991)) (node (lf 1098979476296204436) (lf 103364025614356) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1794259) (lf 3244331)) (node (node (lf 83417800140907063963435012) (lf 1035951072684589152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139100905971885) (lf 129755526299716) (lf 139100905971885) (lf 139100905971885)) (lf 9003074083391570215076) (lf 3539303)) (node (node (lf 999886538786652302) (lf 9371909845535072895004) (lf 999886538786652302) (lf 999886538786652302)) (lf 13490512069) (lf 1666398940121808978) (lf 954870333855924252)) (node (node (lf 11879653513) (lf 9371972920119112007752) (lf 11879653513) (lf 11879653513)) (lf 16174948553) (lf 8523849825) (lf 116561320181844))) (node (node (node (lf 1155211) (lf 1144021520621748288) (lf 1155211) (lf 1155211)) (node (lf 4362543145) (lf 103364428267546) (lf 4362543145) (lf 4362543145)) (lf 1135030265628426396) (lf 3359035)) (node (node (lf 5838675991) (lf 1135032463510175844) (lf 5838675991) (lf 5838675991)) (lf 17114341567) (lf 16712081637) (lf 3449251)) (node (node (lf 10773132748219717271556) (lf 1135001675372658728) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 876623) (lf 7852433461) (lf 107213927727134)) (node (node (lf 1062946280693858444) (lf 114358336749576) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14295916741) (lf 8120967233) (lf 878307492130979886))))) (node (node (node (node (node (lf 155655) (lf 1080959577409585198) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 7231916385199915925512) (lf 26941189316623) (lf 26941189316623)) (lf 16443416773) (lf 3252619)) (node (node (lf 17985282052) (lf 1008916280780783688) (lf 17985282052) (lf 17985282052)) (node (lf 8120639513) (lf 129752707727386) (lf 8120639513) (lf 8120639513)) (lf 69825364418591) (lf 3309885)) (node (node (lf 10671546503) (lf 1117019160754192486) (lf 10671546503) (lf 10671546503)) (lf 17114325151) (lf 16712081609) (lf 3219847)) (node (node (lf 99517145063587) (lf 837768498280611892) (lf 99517145063587) (lf 99517145063587)) (lf 1925325) (lf 16980549861) (lf 954849991749959710))) (node (node (node (lf 1335443) (lf 1008913530995081268) (lf 1335443) (lf 1335443)) (node (lf 106114751783081) (lf 122055186694156) (lf 106114751783081) (lf 106114751783081)) (lf 15101255881) (lf 3162383)) (node (node (lf 11879440521) (lf 1026937276360065108) (lf 11879440521) (lf 11879440521)) (node (lf 1126004373065261210) (lf 129754989428796) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1843423) (lf 3195211)) (node (node (lf 6862900449933387776138) (lf 1144052853146370172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1728707) (lf 1639371844329750628) (lf 1008889888743620632)) (node (node (lf 6912598055) (lf 1135023665873649748) (lf 6912598055) (lf 6912598055)) (lf 1679557) (lf 16980599003) (lf 810740301231980584))) (node (node (node (lf 11074084997) (lf 1008913531397734458) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 114358739402766) (lf 1482805) (lf 1482805)) (lf 1117015867253227720) (lf 3227941)) (node (node (lf 10403094675) (lf 1080981567642140758) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 108863462883376) (lf 139101174472891) (lf 139101174472891)) (lf 15906676963) (lf 3473751)) (node (node (lf 12684861595) (lf 1116987276057837596) (lf 12684861595) (lf 12684861595)) (lf 98531217821732469624815622) (lf 1974385) (lf 94568470110236)) (node (node (lf 10920724719606218145828) (lf 9371846811632964010042) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14966972615) (lf 16980484285) (lf 1144006673658003496))) (node (node (node (lf 22541666164743) (lf 1026926277485690944) (lf 22541666164743) (lf 22541666164743)) (node (lf 1515687) (lf 129752305074196) (lf 1515687) (lf 1515687)) (lf 14698569883) (lf 3375413)) (node (node (lf 117110136316053) (lf 1135030260728823904) (lf 117110136316053) (lf 117110136316053)) (node (lf 9298010295745849426076) (lf 129756331606096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15504007367) (lf 3342701)) (node (node (lf 2617548835) (lf 900814494077878302) (lf 2617548835) (lf 2617548835)) (lf 1646791) (lf 137455329886418) (lf 1026927927893983260)) (node (node (lf 103915728511141) (lf 9372081019704308629600) (lf 103915728511141) (lf 103915728511141)) (lf 6107586579) (lf 8523751521) (lf 125357413204068)))) (node (node (node (node (lf 1106053) (lf 1135002772938129454) (lf 1106053) (lf 1106053)) (node (lf 104465417232550) (lf 107761266884616) (lf 104465417232550) (lf 104465417232550)) (lf 52232641372183) (lf 3514795)) (node (node (lf 7527046286980775231620) (lf 1080973874818842696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622837) (lf 108861986488346) (lf 16711622837) (lf 16711622837)) (lf 140202699612375) (lf 3440961)) (node (node (lf 10330428896601853558792) (lf 1144040758518464614) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115691421873) (lf 1117024664420122824) (lf 3506559)) (node (node (lf 125906229469349) (lf 1080966176693944378) (lf 125906229469349) (lf 125906229469349)) (lf 1925327) (lf 16443547829) (lf 1008893187278503966))) (node (node (node (lf 1089541) (lf 1080962875944468532) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 96766418878476) (lf 16174686383) (lf 16174686383)) (lf 14430052505) (lf 3227925)) (node (node (lf 14026907785) (lf 1080980471888609364) (lf 14026907785) (lf 14026907785)) (node (lf 35738222026805) (lf 1605700) (lf 35738222026805) (lf 35738222026805)) (lf 1859683) (lf 3211601)) (node (node (lf 8043618172539877081226) (lf 7895918118056491204636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 55530236715013) (lf 139104396091627) (lf 1035911486507892760)) (node (node (lf 15503532199) (lf 1080987067414872160) (lf 15503532199) (lf 15503532199)) (lf 1679501) (lf 17114816699) (lf 954855489308098600))) (node (node (node (lf 13221601413) (lf 1116999922454822970) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950966136852) (lf 90169483231246) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1117015867118911640) (lf 3408169)) (node (node (lf 1220629) (lf 1135024763170685014) (lf 1220629) (lf 1220629)) (node (lf 106115557138605) (lf 114361826410556) (lf 106115557138605) (lf 106115557138605)) (lf 16443613413) (lf 3514795)) (node (node (lf 846763051944411276) (lf 9371846795140289593372) (lf 846763051944411276) (lf 846763051944411276)) (lf 1646665) (lf 7583965233) (lf 878300893853155356)) (node (node (lf 10920724719606218129416) (lf 9371954901322555981888) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1513262256791076936) (lf 1720444884831944766) (lf 107214464712756))) (node (node (node (lf 9740205152082650513412) (lf 1080969473014235200) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1368215) (lf 96766955749396) (lf 1368215) (lf 1368215)) (lf 16980385949) (lf 3522869)) (node (node (lf 7822230220957885309074) (lf 1035953267949748324) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362592287) (lf 16711999717) (lf 3424627)) (node (node (lf 11208532131) (lf 1135001674701570078) (lf 11208532131) (lf 11208532131)) (lf 14027399365) (lf 8121131093) (lf 1116978478823964700)) (node (node (lf 130304812916909) (lf 78074452492296) (lf 130304812916909) (lf 130304812916909)) (lf 8043744303020015894674) (lf 8389599329) (lf 136352529481848)))) (node (node (node (node (lf 1597573) (lf 864790093830291508) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 78074720927756) (lf 1450033) (lf 1450033)) (lf 1540282755446259734) (lf 3211529)) (node (node (lf 1216014783430647814) (lf 1135017070347386952) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416524441) (lf 129753378816036) (lf 12416524441) (lf 12416524441)) (lf 9371954918371161194702) (lf 3227973)) (node (node (lf 10268893333) (lf 1135039056821846128) (lf 10268893333) (lf 10268893333)) (lf 106115624304816) (lf 1117024664419893416) (lf 810731505138958360)) (node (node (lf 8412526040113757855906) (lf 1008911881190768704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1925339) (lf 2040053) (lf 1080971123556745246))) (node (node (node (lf 4630585349) (lf 1135006071473012788) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 7231790287708884205582) (lf 12953460909) (lf 12953460909)) (lf 15101239449) (lf 3473689)) (node (node (lf 114358739894408) (lf 1135023667417153620) (lf 114358739894408) (lf 114358739894408)) (node (lf 68723570860085) (lf 1704016) (lf 68723570860085) (lf 68723570860085)) (lf 8634112179769926238370) (lf 3342673)) (node (node (lf 33537050976269) (lf 9371657643955939688476) (lf 33537050976269) (lf 33537050976269)) (lf 8412670172896167502018) (lf 132507057627309) (lf 1116999920173121560)) (node (node (lf 15503581351) (lf 1144046258291196016) (lf 15503581351) (lf 15503581351)) (lf 6376005711) (lf 8389500989) (lf 1008913530189774888))) (node (node (node (lf 1006706695) (lf 900825487919087680) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460757) (lf 84672327663636) (lf 134702859460757) (lf 134702859460757)) (lf 6107586587) (lf 3522857)) (node (node (lf 46731190542357) (lf 1026943869671735392) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472877) (lf 108864805060676) (lf 139101174472877) (lf 139101174472877)) (lf 15369543845) (lf 3408231)) (node (node (lf 10551960982613777367054) (lf 8265105201110486532124) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 44535120437257) (lf 132506990543024) (lf 900805696709787676)) (node (node (lf 11879653541) (lf 9371900862525073948744) (lf 11879653541) (lf 11879653541)) (lf 16174948557) (lf 17114579134) (lf 109962706640968))) (node (node (node (lf 11342651529) (lf 1135012668542779456) (lf 11342651529) (lf 11342651529)) (node (lf 3825639465) (lf 107762072190996) (lf 3825639465) (lf 3825639465)) (lf 1135030266031145116) (lf 3473719)) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (lf 12953575611) (lf 16175128745) (lf 3375481)) (node (node (lf 55528088969251) (lf 1008900885806055464) (lf 55528088969251) (lf 55528088969251)) (lf 1712329) (lf 8389566517) (lf 1144000076588236828)) (node (node (lf 130304812884109) (lf 84671522357256) (lf 130304812884109) (lf 130304812884109)) (lf 12544308434414017740820) (lf 8389402689) (lf 139651064365182)))) (node (node (node (node (lf 1597575) (lf 954862086377865268) (lf 1597575) (lf 1597575)) (node (lf 1369155862660497448) (lf 96766418878476) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 999917328870719638) (lf 3195149)) (node (node (lf 7600842271574514024582) (lf 963886881576763476) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11585104751533025091610) (lf 1441840) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9371954918370892693662) (lf 3211591)) (node (node (lf 32437673631771) (lf 1135043454868357240) (lf 32437673631771) (lf 32437673631771)) (lf 581699) (lf 893035) (lf 900803497686532120)) (node (node (lf 8412526040113757855876) (lf 1135017068803883080) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14027432133) (lf 8389615675) (lf 1144001176099864606))) (node (node (node (lf 2483200005) (lf 864793392365174842) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607913) (lf 96766553096206) (lf 132504104607913) (lf 132504104607913)) (lf 16711950537) (lf 3277083)) (node (node (lf 114361021595784) (lf 1008923977362178134) (lf 114361021595784) (lf 114361021595784)) (node (lf 68723570810909) (lf 96768029491236) (lf 68723570810909) (lf 68723570810909)) (lf 64328745918533) (lf 3490133)) (node (node (lf 86322065875085) (lf 837764099160358940) (lf 86322065875085) (lf 86322065875085)) (lf 1630279) (lf 8855504637150434525356) (lf 1144021517937393688)) (node (node (lf 26940786663433) (lf 8855301942174068244526) (lf 26940786663433) (lf 26940786663433)) (lf 6375989263) (lf 16980598973) (lf 1116985075893731368))) (node (node (node (lf 13355786375) (lf 963875882702389312) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319459988) (lf 107762072190996) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 2056411) (lf 3309867)) (node (node (lf 83418980840616371454885892) (lf 1080987065200279648) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100905971869) (lf 114362497499206) (lf 139100905971869) (lf 139100905971869)) (lf 1892455) (lf 3178861)) (node (node (lf 999903581552459926) (lf 9150593952646429409308) (lf 999903581552459926) (lf 999903581552459926)) (lf 13490512069) (lf 2056437) (lf 963856091493089308)) (node (node (lf 6789194545579406164104) (lf 9371981927318366765128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16175079633) (lf 8523849793) (lf 117659288035414))) (node (node (node (lf 1171595) (lf 954873081494143048) (lf 1171595) (lf 1171595)) (node (lf 4362543129) (lf 107762474844186) (lf 4362543129) (lf 4362543129)) (lf 1826911) (lf 3391803)) (node (node (lf 5838725143) (lf 1144039659006836836) (lf 5838725143) (lf 5838725143)) (lf 12819325087) (lf 16175112393) (lf 3473785)) (node (node (lf 10773348927599102173218) (lf 1144008874627416104) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 1486246157188972610) (lf 16980582645) (lf 810734803673841694)) (node (node (lf 1062952877965025420) (lf 129751499767816) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1745093) (lf 7584096321) (lf 900827139535339566))))) (node (node (node (node (node (lf 286727) (lf 1080971124630487086) (lf 286727) (lf 286727)) (node (lf 34637904994319) (lf 8707655911099364409352) (lf 34637904994319) (lf 34637904994319)) (lf 14295802005) (lf 3318163)) (node (node (lf 17985404941) (lf 1026930679290298440) (lf 17985404941) (lf 17985404941)) (node (lf 12953526453) (lf 1261594) (lf 12953526453) (lf 12953526453)) (lf 140202833862871) (lf 3350935)) (node (node (lf 14429708439) (lf 1117019164512288870) (lf 14429708439) (lf 14429708439)) (lf 1581121) (lf 16712081577) (lf 3416479)) (node (node (lf 99517413499043) (lf 864790096044884020) (lf 99517413499043) (lf 99517413499043)) (lf 1679499) (lf 16980549845) (lf 954870333990141982))) (node (node (node (lf 1597587) (lf 1026919680415924276) (lf 1597587) (lf 1597587)) (node (lf 132503030849705) (lf 129751768203276) (lf 132503030849705) (lf 132503030849705)) (lf 16711950551) (lf 3211535)) (node (node (lf 14026924169) (lf 1035944471856726100) (lf 14026924169) (lf 14026924169)) (node (lf 137451571470490) (lf 1540156) (lf 137451571470490) (lf 137451571470490)) (lf 15101321425) (lf 3260747)) (node (node (lf 8043492070650799079562) (lf 1144052856904466556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1859779) (lf 1639378441600868458) (lf 1008913529116033048)) (node (node (lf 11342766243) (lf 1144030865128407124) (lf 11342766243) (lf 11342766243)) (lf 15906480325) (lf 16980598971) (lf 864783496760524840))) (node (node (node (lf 13221568645) (lf 1080966174479351866) (lf 13221568645) (lf 13221568645)) (node (lf 33538661720085) (lf 122055320911886) (lf 33538661720085) (lf 33538661720085)) (lf 1008923978503880856) (lf 3309861)) (node (node (lf 14161191059) (lf 1080981571400237142) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665325) (lf 129754184122416) (lf 103916399665325) (lf 103916399665325)) (lf 15369789637) (lf 3490135)) (node (node (lf 10537312397) (lf 1135001674567352348) (lf 10537312397) (lf 10537312397)) (lf 7896134315035445444742) (lf 7584194641) (lf 783712106397941788)) (node (node (lf 10920688686960707141640) (lf 8855337980866691924032) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13893165199) (lf 1139548161054703804) (lf 1144021519011135528))) (node (node (node (lf 40134926082057) (lf 1026927930309902400) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515671) (lf 1212436) (lf 1515671) (lf 1515671)) (lf 16846119067) (lf 3391797)) (node (node (lf 117110136348821) (lf 1135030264486920288) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 129757271130206) (lf 1564735) (lf 1564735)) (lf 15504007335) (lf 3285391)) (node (node (lf 303139) (lf 954857689606422558) (lf 303139) (lf 303139)) (lf 13490512009) (lf 2007157) (lf 1035935127148740636)) (node (node (lf 97318390243469) (lf 9372081032898448162936) (lf 97318390243469) (lf 97318390243469)) (lf 14430150867) (lf 8523751489) (lf 131952939196528)))) (node (node (node (node (lf 1138821) (lf 1135014320159031342) (lf 1138821) (lf 1138821)) (node (lf 96768768655502) (lf 8191246156226359771144) (lf 96768768655502) (lf 96768768655502)) (lf 1540282755446358086) (lf 3547567)) (node (node (lf 1171471) (lf 1117002668079775816) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 103365099356196) (lf 12953526441) (lf 12953526441)) (lf 140202699612319) (lf 3547567)) (node (node (lf 1261038683667218452) (lf 1144040762276560998) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 106115557171377) (lf 1117024664420122792) (lf 11543863363)) (node (node (lf 125906229502117) (lf 1116994973712973882) (lf 125906229502117) (lf 125906229502117)) (lf 1695883) (lf 16443416757) (lf 1008913529518686238))) (node (node (node (lf 872488965) (lf 1080971125033140276) (lf 872488965) (lf 872488965)) (node (lf 106114751766697) (lf 108861046964236) (lf 106114751766697) (lf 106114751766697)) (lf 16711868569) (lf 3375385)) (node (node (lf 14027202701) (lf 1117009265149542484) (lf 14027202701) (lf 14027202701)) (node (lf 35738222026781) (lf 129755660517446) (lf 35738222026781) (lf 35738222026781)) (lf 6913040483) (lf 3244369)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (lf 11953868501719538221060) (lf 139104396091621) (lf 1080947482781679640)) (node (node (lf 11745419427) (lf 1135033561478299750) (lf 11745419427) (lf 11745419427)) (lf 15906480269) (lf 9372081034554964132026) (lf 954870334661230632))) (node (node (node (lf 11074183301) (lf 1135014320964337722) (lf 11074183301) (lf 11074183301)) (node (lf 11363716797751741415444) (lf 7305757407988951777294) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1794139) (lf 3424553)) (node (node (lf 29138736029715) (lf 1135024766928781398) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115557138589) (lf 122058407919676) (lf 106115557138589) (lf 106115557138589)) (lf 15906676933) (lf 3375461)) (node (node (lf 1302559) (lf 8265096193911231774748) (lf 1302559) (lf 1302559)) (lf 44535120453701) (lf 16175177937) (lf 878304192388087836)) (node (node (lf 92919941079177) (lf 9298276011418640646208) (lf 92919941079177) (lf 92919941079177)) (lf 1513271052884099144) (lf 17114808542) (lf 107214867365946))) (node (node (node (lf 10268778631) (lf 1080971125838446656) (lf 10268778631) (lf 10268778631)) (node (lf 104465954029718) (lf 7305757411287486660628) (lf 104465954029718) (lf 104465954029718)) (lf 16980287645) (lf 3359031)) (node (node (lf 7822230218758660702340) (lf 1035953271707844708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228341791) (lf 15504023753) (lf 3506547)) (node (node (lf 15235063971) (lf 1144008873956327454) (lf 15235063971) (lf 15235063971)) (lf 114912455598217) (lf 8121131061) (lf 1116999920441557020)) (node (node (lf 130304007577741) (lf 81372987424776) (lf 130304007577741) (lf 130304007577741)) (lf 1744981) (lf 8389599297) (lf 138550008963196)))) (node (node (node (node (lf 1138823) (lf 878307492533633076) (lf 1138823) (lf 1138823)) (node (lf 35737416622121) (lf 81373255860236) (lf 35737416622121) (lf 35737416622121)) (lf 14967038163) (lf 3227913)) (node (node (lf 1216014783430770703) (lf 1144024265844047944) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622825) (lf 1343524) (lf 16711622825) (lf 16711622825)) (lf 8265145767599913156766) (lf 3293509)) (node (node (lf 10268893321) (lf 1135039060579942512) (lf 10268893321) (lf 10268893321)) (lf 106115624272048) (lf 1117024664285675688) (lf 878300893584719896)) (node (node (lf 8412490009117514285188) (lf 1135012670757371968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1794187) (lf 2039993) (lf 1116979578335592478))) (node (node (node (lf 1409392645) (lf 1135014320561684532) (lf 1409392645) (lf 1409392645)) (node (lf 132504104607917) (lf 81373390077966) (lf 132504104607917) (lf 132504104607917)) (lf 16711852233) (lf 3490073)) (node (node (lf 936845489046913160) (lf 1144030862913814612) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 68723570860061) (lf 129757271130206) (lf 68723570860061) (lf 68723570860061)) (lf 1876069) (lf 3375445)) (node (node (lf 1279055281468424212) (lf 774711505353768988) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 7822338331541218279556) (lf 139104127590573) (lf 1134990678310223896)) (node (node (lf 15503515783) (lf 1135043457082949752) (lf 15503515783) (lf 15503515783)) (lf 5436465167) (lf 14020088513050675347516) (lf 1026927928699289640))) (node (node (node (lf 4764803079) (lf 900827140743299136) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675520925860) (lf 7231817312605183361044) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8255135771) (lf 3162411)) (node (node (lf 46732801155093) (lf 1026943873429831776) (lf 46732801155093) (lf 46732801155093)) (node (lf 139101174472861) (lf 114362363281476) (lf 139101174472861) (lf 139101174472861)) (lf 134706081079461) (lf 3457383)) (node (node (lf 122606218076303) (lf 8855401011470265925660) (lf 122606218076303) (lf 122606218076303)) (lf 1477224663142154248) (lf 958563) (lf 900827138327379996)) (node (node (lf 12416524453) (lf 9371909869724328706120) (lf 12416524453) (lf 12416524453)) (lf 132506252353737) (lf 8523849849) (lf 109964250415176))) (node (node (node (lf 13490135177) (lf 1135014321366990912) (lf 13490135177) (lf 13490135177)) (node (lf 3825639449) (lf 108861583835156) (lf 3825639449) (lf 3825639449)) (lf 1135030266031079580) (lf 3506487)) (node (node (lf 2080579607) (lf 1117018065000661092) (lf 2080579607) (lf 2080579607)) (lf 12953575599) (lf 16711999657) (lf 3408249)) (node (node (lf 29139809902597) (lf 1080958479844114472) (lf 29139809902597) (lf 29139809902597)) (lf 1646729) (lf 7852564565) (lf 1144021518205829148)) (node (node (lf 846773498580074636) (lf 90169080578056) (lf 846773498580074636) (lf 846773498580074636)) (lf 12544308434414017740820) (lf 8121098337) (lf 810743599766863918)))) (node (node (node (node (lf 1204363) (lf 954870335466537012) (lf 1204363) (lf 1204363)) (node (lf 1369155863667154990) (lf 107761535320076) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 15101255893) (lf 3244301)) (node (node (lf 9597722761) (lf 1008922874092453972) (lf 9597722761) (lf 9597722761)) (node (lf 138001394393243) (lf 107764756545596) (lf 138001394393243) (lf 138001394393243)) (lf 9371950412022486253726) (lf 3227975)) (node (node (lf 10404368998033204142098) (lf 1135043458626453624) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 680003) (lf 15906726115) (lf 900827138058944536)) (node (node (lf 1368103) (lf 1144024268058640456) (lf 1368103) (lf 1368103)) (lf 1712333) (lf 8523833403) (lf 1144021518340046878))) (node (node (node (lf 4630814725) (lf 878307492936286266) (lf 4630814725) (lf 4630814725)) (node (lf 16174686377) (lf 103363622961166) (lf 16174686377) (lf 16174686377)) (lf 15101141145) (lf 3490077)) (node (node (lf 1204243) (lf 1026938372113596502) (lf 1204243) (lf 1204243)) (node (lf 11658900736126696718364) (lf 107763145932836) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 59930162274341) (lf 3359063)) (node (node (lf 103914386186389) (lf 864785696924631068) (lf 103914386186389) (lf 103914386186389)) (lf 56630687899719) (lf 9298240007368015970476) (lf 711654512359882780)) (node (node (lf 26940786647049) (lf 9371846805035894243374) (lf 26940786647049) (lf 26940786647049)) (lf 14027448519) (lf 16980549869) (lf 1116999921246863400))) (node (node (node (lf 13355835527) (lf 963877535526600768) (lf 13355835527) (lf 13355835527)) (node (lf 319511) (lf 108861583835156) (lf 319511) (lf 319511)) (lf 1794203) (lf 3178801)) (node (node (lf 99516071190675) (lf 1080987068958376032) (lf 99516071190675) (lf 99516071190675)) (node (lf 139100905906333) (lf 122059079008326) (lf 139100905906333) (lf 139100905906333)) (lf 196819494387750) (lf 3195245)) (node (node (lf 999903581552459918) (lf 9371954881531346681884) (lf 999903581552459918) (lf 999903581552459918)) (lf 14027399367) (lf 2007267) (lf 1008892087766876188)) (node (node (lf 163831125229602) (lf 9372081006510169096264) (lf 163831125229602) (lf 163831125229602)) (lf 8855446076609906966728) (lf 8523817073) (lf 123156846174304))) (node (node (node (lf 1269899) (lf 954873085252239432) (lf 1269899) (lf 1269899)) (node (lf 8120705081) (lf 108861986488346) (lf 8120705081) (lf 8120705081)) (lf 69825498701911) (lf 3440955)) (node (node (lf 10268893331) (lf 1144039662764933220) (lf 10268893331) (lf 10268893331)) (lf 17114325179) (lf 16175112361) (lf 3506553)) (node (node (lf 10773348921001831055364) (lf 9371846801737359360040) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1695949) (lf 16712114405) (lf 864777999202385950)) (node (node (lf 1062952877763625100) (lf 1114120) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2007253) (lf 3162371) (lf 1008901983371526190))))))
set_option maxRecDepth 524288 in
private def p18802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ca5a5c397070e01fc03e807b029a02d416e84ab08e118ce37d863296930a1c2c782d1168b100412c4b3d8d8a1b5e37486d6966f2cdc0874b39964618ba59bc63116631c1c3334b2d8b5a174a592c6110cde0982327c6fb0c9d22ee38586d29013043c3dec261160e18ba124c24910121ef445d8b25088210bc3d985fd0be21e9c3e080ff85f6168407f85d2964b15145988b2c917701f403d87c50bca1ecc22088bb123b12ac05a48098492151459c8809166e24842f285e70bb22384438891d072e0e3c1c3807d00f6008c00f8017001e02d405c83771176145428b8291086a10a419b83ed068e2c9259bc07d00f62cdc5a18b450bce2cf44304b4580fa01ec4748b3d88822cf25a1c5fd0bca21e259bcb2d0882110c21d854516522cbc1148b36967b22ec05a4abd85022af2404c80916852cd611a87de965b22ec5974b2b85f6174245dc017001e2caa404c809166a0bec1488b3d062e08d42ea8b450fd5220e45d88d9067e220a07fc397071e01fc03e80230042005c007849701fe0562404cb3505f62ce41248545071e01f403d8023002e2d0c21f8291088210d421485150a2e0d1c18b88c9115e12c410a8aeb1012068405a807f00fa018c596811702b21e5c07e8b490c96184435f8af308fa17525a4c1cb038e09d40b98831168f163412d4b43802e003c5958b3d96722cba344c68906152cd659c8249166a0c0c59e8b41168616842e98b2f168b0e5c1c7807f00fa005c007837700f2045c2178159092d2cf659a84a50f912cd659c82490a8a01f403d8017001e02d405c837700f22cb41218b3d168210ec59a4b43968617f42f88874968721842f988e4968321c42fe88e0967b09242a283870046003c22084350a2a145c4388337096217cc48e85a10b0a14dc2e381e509b52ce6124854516630e3c1c3837506ad2c962c284b10042003c11a84e904d2159418985bb05a2230e0c984da8f930c0c2ea43f1867e29da180c33f09c509261c7838704920c041ba855306af12ac1ef430184920c041ab83f08d43183431b43f1900a08e43e4435784920d5c1f889108ca70ff419b440f8b5a15921f8c2390fd50d5e1248301164a0d5c11c87a086af005c1808249164a14140078b311672068400b838f0a0a13c41a48387001e008c27d83390b2a08541cb801f085e10ec22083ed167a090459f827b0396192c32686530c22182430686bf0da61ae4350835707e223b445188bf11aa0f8419f84a3081d0fc626f88a7118615dc19583e107e12cfe434886510ba2cec42c4b3d80460e6401084f109f612d42828883167a090442a4b3d8bea17a444988970b42159259dc33f06562b523eac2390fa92c965928b3980f601f4599c06301692c963dc81a1042a005c0078b25166611045984b33966610ec5978b37965a2cd61cb838700fe01ec2388473029a0b7c16b82429667005c0078b3180f22cbe03e807b01692c96221842b0e5e231414080fb157b072c328860b0c6a044a124c301164a01f403d824900c602ca3f1c42308e50d661c3847684932ca42a7837500f6008400782490b2e13ec2ca87e303fa07ec0cc82db05b20e5c1c383dd08ed0d5e1ab8359140e0cfc476832b114d281e45f832b113528161cb838708f11f8e3e487a1001e00840cb8387072e281410b87d10fc60f7450381790f96095c16882cf08ed281e03e8203149928160078021032e0e1c01183390fc62af40bc87cb04b62cb450284bf140d2cb600b800f120b046403c4249965a2ca42a7837507961ef4482888f0a2620240d087eb00f607f40fd82ab02e6063c41882750392193432986090c1a199c350824b04920d5c2ba857b067e247445788c905be108c3b680d30e652cb6594854f09e213ac3f58b2d07ba2382596c07b0042003c0fe81fb03320b3416d88710bea2472595c37700f12ca603e807b01712c961c7838700fa01ec00b800f12222c94593807908820f7c05c4b2780fa01ec0594b2580fa01ec1bb8375016d2c86369870b0c95282e2f4886c920314742934301872e0e3c1c3807d0046005c007820f164a0d3448081b504260bdc1818301045a1ee4488886d12321e4c2768b21067223c446e84410866109c03c872f1156231424f8067065612145054b2580fa083c116807d041e2444445843d11ba2c84114886c920301f41078215045a1ee44888901034608a4436827b164223742208433084e1cbc45588c500ce03ec19f83e10396104c3258b238e161afa590c5f50bd2245448c8303042316842e8420f841e09a41084b1f88be049a18cc5a7054d0c5618c826306292c76062812696370bec2e94b1988360d1a370c6e10d2b1bcc34a434986460d2258bc92111c217a443840ff820203fc24b83970055195e38186568c0b021430f86050d2a0cc258ac31b097e0cc232ec31b097e00fc19846078c0e1972589c03f06360cc40c086970c8f1b2c32346598e0a196257ccaf90cb12c4601f81bf06a22c3e02b806c961b0a4418b4b0b8e0e1baa34dc7030d352c2628e8524960f1c2c3374b0580b20252581c3050b422bc2580c09506f6078257fc61b15fb1c0c31246398e0618e257dc63b15f31c143134af78dc61b2c3104af58c3e1916379864495e70f842084af18916174a577c1ad04dd2bb617f82a8854b0bfc2d682a495d706d42744ae9895e130a26fc4af09bd) (ReplayFast.packedGroup 6 0x104c1fa8351067e0cac415882709622bac3fb81a116b2085405941ff8cda07fc155883c83ff11b40ff870f049d07fe0b981790e3201ec46687dd117e17ac0ff8531118919b603d85930dee1824333824d049e0aac0b981790fb2228c23681ff0a622dea307c60f0cd91c4614182790f4907360e680f5085210d412487510ee118de07e807f00fa15b41f083f30d6e184435f84130c6e1c4453e834f15011dc603f807d094a056c52a87790f0a1e24141856d0e311d4608c891c8e7f01f403d824101651c661f0859307e61bdc306c7070d71073607a8435072e0e1c0e687410c1a11e20e6c0f5085210d41248283039a18343ac875d0ada164c37a86110d7e1c6439f80fd15e611f424287750e6f16842e7471980fe01f40ad8101091605643ba82f90bc61d42388c0fd02a22bca31bca45069e290231aca21143e0d3c511460d886a003c1c38023087e0cdc214838f002e0d1c03f807d00f612ac252815b0c1a04c450a8a21143e289451181510c69183603f807b0c1a286231ac34f0f05183621f8429071e005c0118347086a003c1c38337095601fc09a8a7b14fa2a0453f85c5069e2a1459485470faa222a0e6c0f5086a281207ac24900fa01ec00b800f01ea2dfc3888719050a1cdc30685df0bc6175c48a88750f8218dc3b887c50862107c03c8893119a019c07d89ef01a620d408982870b1e18d412d860b02e619440e6821507ba02e23e2ca050c6f01fc03d814d05a61fba306c719050a1f1449285ef0ad221e45b48431083e225c468806701f6164c37f860d0c6e044a5b4c07f00f628140a682d30fe52d4603f807b059e053239bc24916fe1c4438c80f5003e003c06687370f8a24942f785eb0ad221e448c8b5116d203ac1678b7106292da61428431083e225c468806701f6164c5b4811096a3007c0078b508e6f09245bf87110e3203d400f800f0bbe178c2eb891510ea1cdc5a8c0e908d603ba39bc01f001e1cdc0758909859e1d2e12083148e6f1f0406682850862107c44988cd00ce03ec088862f0c6e184430686bf0dfe164c2ac856b082623e419f84eb12111c6639b85d70e751c465bf82490e321d2c39d85df16a20b543884b5196d60c523a5c74b00c603d448ec07d00f624723a5c249050a1c6407a801f001e2d44236874b019a03a4075811105a20a1c20f831305f22dda3a5c0f50e3209241428b51171e1d2c088807f00fa005c00789ef094a01e40ad842516ed1d2e07a824916a211b403f807d0e962e2e252815a8e970a145c5874b01ae11a43ac4b8b81a61df407b811296a3092414286370c1a1bfc5a8856d0b252d4638c8b7f01ea09245c588b70bbe22ac03e807b09562d425c7c2d1050e2e362c48258971711a407a479d912e177c445471996fe03d4124807f00fa007c00784a508da11a40ad80eb0e32178c39d8775116e2e2c3ce4719803e003c075807f00fa056c3a888590e322e2c3bf4b7f81ea2e245bf4b8b81aa29520fdc23903f52e262d084a50b9d295603f807d146728cc531815114a92e1e2d084a516352e1638586f496ff03d45bf82fb094a17525bfc24916fe2e0e5c185ef0bd621b25c1c9150bf221d25bfc24916fe2df2109c30304252d661418b588dd31ba43284b8180fa088c1074b7f81ea0f7411c8b2896fb1f442f787ee8f731f042f587b896f722cc2f588aa855316b41544b79906a17ac416466f84c219bc30886f50b252dde07d80f70f11201640285eb10192dd603d823703fa01ec010800f046e14c40cc81f696db21e42fd88e88df31bec37c4b67860a105c24b48e596ce23a42eb88e496cf17b42f08924966b23742ef88e881eb09241cb8387003e003c07a847316da05240778387072e11c42c48b3516c62dbc3ef886111d217e42d08b6711b92cd618a828706260bec59a8b738bee178448c8b71846e1fca5b6c24901ea0e1c1cb847108e601fc03d8b6d02992dbe03d8021001e17ec3c687d10b1216142df819903fd2db616b82df16c12da635086fe81eb092420083fd07fe03d25b1c5e10bc621825acc1cb0f97164c3d0c6510dd21bf23a2c07b12321d143f9478d96d22d623a2c53303f903d61cb838700fe01ec07a814d08ee1e345b185f716d20c543e58b6b0f421da411b874496d71c4411b872e8f971f2c11b882c96c701fc03d814d10461c943d0875e8f1b01fc18c807b029a01f412c826304ce0a1c0ac8b690ebe210c430878d055e2d8a5b4c5f70bc217ec43c87d110da16845b3c5330b8d2d9629785c696c7047453d47a181a601fc03d8a1714aa04cc52d40f587de2d5c23785c501ea1ecc2fd87a705aa1e8207ac2ab05062d8c07a88230e4a1d7c2b780d3107b0934387c6670c1205de37b859281eb0a0c2d88021001e17dc2f085fb01ea0b543a287110e1e1f2c0c980d314b22974532817702f2147429386e1066503d6155807f00fa20543e888790e321d442b782cb01a620f41268a550cce0474304877f0c620c140ac80f5021d2d8e16882db16c31f442fd87de96bf096c264819696af0e5c1c3847716b60b4c5ab4b5d8b26092c59886f696b72d6447285ef10c12d662f685fb10e92d5e3ef85ed0fdd057e182815882b7056c135815e96ab0f8430686bd07e52d4e4708397071e01fc143831305f60be4490849b0f2e120c551829b15052d4612080b8969f0bec18b4b4d8956)) (q (ReplayFast.packedGroup 6 0x10e20e6c46d003e003c2ab80eb171e0e3c00b81cd069a0d2428684270ca203fc41388ed11461ca406b83f08ca3007c00780eb00460e1c19d87230eba226c50380d514e9155e220843f0a190736236807f00fa007c00780eb171e073421e843997161e5a0e6c01f001e03ac40c887d0e3a035c53340ff871e008c00b840b06960e1c007833b08da007c1a6850d088203ac5c781cd067e03fa0e6c82b114e1cb406b832b14e903fe03f807b145e2b545468a77065604c43ac402181fe02dc07a838f070e008c00b800f00421dfc58188790bbe21c428584f70866109c2818855068e0cdc59f402181fe02dc07a8399072e0e3c1c380230042007c00b800f029e10e4438850b09ee10cc213850310aa0d1c19b886910b221740e68865067e21e424f832b090a2b4a21cc0ff016e177c5c4887887eb13142b2424981fa0f8420940ff816e2e2407f41ff966e09320e6c5a1096a14342be8433084e0fb42b240ff8bce17e405b80f5071e0e1c0118017001e248428584f70866109c2818339112e0d2448688b711a22cec47e40b7839a02dc0ff80f5039a02dc328857d09ee008c1cc80210a0603fa108c2fb042102de05b82d5039a1f9c05b82d504921fac2fb87de849303d40e68387071e142c1ef823b165108ce2a6854915c907de2b781f68427106c24b41fb87f215920e6c0b70b8607320fbc27916b9073607a8507016e07dc0e683f483bb07741348316839b0b5c27f802309ea0e6401084b503f60e5c1c381cc83f716f42b241f780460e6401080f509fe13d407fc4b50b4203fc2b241cd87f211ca07fc5a1072e0e3c39b8b670ba102de07a80b70a0e02dc07a80ff0512162412c81cd0802155a05bc0f501fe0a242c48257031a062c03f831907320e1c29e85c70b4210e405b865116a6212a05bc38f070e142c1ef80b681ff03d41cc8397071e0e1c0118021003e03fc119857d0a16141c28183df0426092446e81fb03ee1f9a124c38f070e0f7c12481f703f621842f388e8842715f42d0821307da105c39b41f780f608bc05b81f684930e1c1cc853d0b8e1f7c2d085e50fe508ce07a82330ca20a3c35f86b911c2179412489208d7303d41198651051e1ae235fc0f50466194414789110d7310e417d8311045e1ae2328c65111ba24442fd886c8ca32d0432885f710c11ae611987eb0fbe17dc3f346518bf217ec46e423381ea194435c86bf04662d843f546d38b0a2d9235fc0ff072e0e1c23980ff164e01fc03d801f001e053408c80ee8d730a3c17d823d0621194607a83f5047a0c522abc50908990fd61fa8b1681ff11bc07f4439966a17dc2f0891883ff07ec43081ff11d107ee5a18a0b123102de03e807b03b2075405b40ff8b0e01fc18c80f50732008c01080ff03f616842e383f9042610e429987ea887324445a0828f04930bec11d8310842713dc28184b50ac907ee07a8397071e007c00781fb162e10dc21d842101d2125428384f70492084c43081ff8bce23720fdc0f5072e0e3c011801703f607fc21b843b08420d1c24a850709ee0924109884310461d7c39288830566034c5374249871e005c011834710a220e43ba88d1112e1cec48682b301a60cfc53742138bca1cbc462882d0ed2211c069847f056629c20ffc28f072e0e3c03f88e1109620c43b6892105661794488823d06220be43cb849b0906047454541fb81ea007c00780e90876238449083150bca08f448840ff81ea161c0fd807b01fe16842dc81ff11d2177c46e823d03fa1f7a0ffc07b0bee178448c823d03fa1fca07fc58703f603d42e38b2b01fe17dc2f08919047a1d1207fc8e90bbe03fa0fdc3f50b42171c3c688610bf203fe46e85330fbd03d612481ff042603fc07a8b6e839b0e5c1c385890516155c12c40f583fe09240e680ff07ea168410985fb0f4e17dc43680f5072e0e1c010800f03f620542c4828b05ba0b6c23983f908022d7c2b241fb85560a0c03d856f0b261f4437b85330c12199c125817303f503fe124821303fe073407a80ff0bc210e416a87f28c2315b4579860b8b262e1435f40ff85220bec07f82d7062503fe1cb838701fd10e6148831506260bec5b9421383fe073407a82490426182c47485df11ba10e40e680f503fe084c1cb8387171e2d240708472887310e45ba87de8c170a4417d831308730b543ef4213849207343d9828303fe03d403d83f510c216842fc88dd04261ae421c85930dfa182c32881c502e61f7c29981fa8aaf0384072847288730a0c2ab85670ad615b42b788d5113e208c211843905160394336817307f207142b2864b0962184446c88830da61382388c1c504c22c1c32546b9842e1ffc5c087de8cdb162412d421380fa067c0d082130ffd0fd65b18b6c845b20e406c88b681ff1f8c07f41ff849207345ad88e505f603d41488b570625073607a8249086a07340ff84ab08da0fd45a88b830cda2d2c0318b29045a085435c8b5903421fe42f7880c8d7315a42b688b287eb0fd4597466d8f8217bc3d343f580c62ca410a83f50ade19b43dc8b8304522d640d088048cdb090411c8b7c87eb20d45bc85ef048220520ffc07f00fa12940ad8429087e10d406680e1023207fc2b6856f103907fe38881ff0f5a1c643d841ff8e220e3c00b8023068e01f403d81ff0efa207440c882101fa0f842c986f50dee184430486bf0d72) (ReplayFast.packedGroup 6 0x1e0c2b247e38756133426287b18f2e11dc23985b903f51bbe377861a80a7014c3d847c5899e1f123cec4cf0f390fd626683f48fbf0c0c2e847dd86ca1aea3ecc37f0fab0e3429e46738dae19ca10ec20104391ec61d384d90f61100e290851f07f70fec20185648c471a6431180828f731544268853c8123001c04847ad95fa024a3cec04d075a1ec2351c51d0d451d763dc83308e6f059c25f81e10e6e14923aac6cb0da9054e0a98678880f0314093433b805e020a028c3a500a2101c19d470b8a3a19d2383c453045d1c1602a80928e07015404a46fb83b201e2151c5ad05fe0a8a379c151093e001404946f18a3a080c04a800703c11bbe57e86ed84061f42375c2030129181601d8604845f00dc11746d187661e72366c31b0f591aee1e28b18865f0c6c197433386360cca198c31b06610d1618e834486870c741a14341863a0d02347c75d07661d52341c68f0d05195634786548d4b1bec35246718df619c2343c6fb0d75192634386488c571a1c31546a38e0a1a8a005c70500151b1e36686c68d7b1b3435e463f8d9a18fa365c7070dd51aa638386d08cfb1c1c33e46418e161902342c6cb0d09180e37986028d3f1bcc34f46758e0619d22ffc7030bfd156e378855a8d4f1bbc2ad46a58dda156a1bec6a706f91a8e352837c8cef1aa41be46758d460df2130c67704c119ce33a82608ce319cc13046018ce20982005c6010015180e301800a8bff17fc00547d187762c123e2c04706711f0603f8b1e825301fc094412580fe0492095c07f025504b603f812c86970c8c1a5409d80fa0272093c07f024d0fb619283ec811b01ec046433786420cda1a3c323068d12d619384b4866b0c8419a433b86420cea19cc32106711c8e1908722845f04c4060822f01111ee611f86148f2f11743cb4733874a1cca109c3c504251ece1bf838b08e5134e26384d30ac91ec619083fd06751876382861c809f013c0cb47ad807612fc302461d80761874042471185021c423d3cb2103891e9637085248c331a1c30c479d86a60f3a0cec0570dcd0656130855b161619c2009c19d002606523cbc45b0ac91d763ae83b915c51e4e5118133150119e6130868f0cf118ee382863a8963145c28a84b109d108ce2be85c6810f08cc043465386420e941b980470ca51e36190839d066d1e2630a87858e0a18723c1c32507351dfe19080530671021e0438aa68ec7218c43d85e110e5055e22c8472810f055c55883bb0772291c10a8763010e04bc55883b902ae028c03e8ab7144a04cc09a8a8314c60c5422f80c5061216d409581270ea21dfa0abc76315620eec04384591496055c0518a2882af01f40978133026a2a1c533815716391dfe0fe89968efb0914077477984ca08323bac6dd0ee1021e3b18ab10776021c0518a4a8ee316d42934087957616d4514837b010d08b6252822c8dd71bac2ad47698036065a3b1c76315611c562c387148ec70ecc55a462d8de618b23afc0c102411b0e37d86c2835306a4106475d95ba1d561da8ade8ea30bf43a2c5a705451cee193856486230a3c18847378cae1b721f8c37907e1188e34386228e670ff4239472d87961cb2397c07f018a2c7a396c21501790f4e017808484430f4c11086b38cc61aca373c02f00d918f6373863c8e531c9404240878a4e2bdc043472595ee149a331c6cb0cc51c8e02883a5080e0cda371c1a309bd127636586e2893312741c584988e3b0e341ca84968e330bfc596471585960b1e2d385c685430b1c12c82570542013c0c380c500551b7e07086bf8516096235cc06b0c4b189438186128d270e5c1c3840108f119ee11f86ac8cdb00ec333c085079a194631186870d69185e37986168c6f1c1436f46098a0e112a2abc2fb05260c5a285c11d053913e603f807d04ce098c0ac449f88a6054408f443984d60c5a1f8c0c1023d0c660e68084847f1c14349422f823e18e430d422d880211ca0e6c6230d0e1a6205bc0d704990086385867a803f007c05b80f5047e0f74594401f816e11a401080f5016e0e1c03f807d0046007c00788ab09561294236815b0ed21e4c0e680cd01d6110421f842912220cdc44586371189073603f807d02b61e4c455838f070e01ec0118017001e295406a80d90e5e20b414a843f085219b419b83471116063431a88f102620cac53e40ff84760c52010c0b708d2008405b8b87016e008423680f5003e003c07f8503039a03c4116831900fe01f407a80b708da129418a815b045e1fcc2ef84390f2d08b607a8021045a0c6616a87eb0bbe1fca116c28f062a0c4c0ed826b023507362c2828f05a2063412b40ff81ea008414780b708da0e1c011801f001e0cec07f85df0eea22dc47e81cd087e1e74195822d01e21624168825703aa0c52116cb8f045a29720e6c8b70ada1dd403f801f001e03ac39d8b8f050a035441c85930dee1824333824d05560acc18c885081ff11b41cb838f003e003c0e6814f07e2155c0758b8f0872142c213849f0ca213e4451887d01fe226a328c46d0ec61d5407f875c89f3295406a80d90e2910e600f800f01d601fc03e88af0eda1ccc25280d514650fc60118387001e0cec236807f00fa007c27b84f9115e23d43b6888f06560fc40758733094a03545398a5702a228d21f8c921029e0e5c1c784291192127c2428aa8839b01fc03e81cd09ee))) (q (q (ReplayFast.packedGroup 6 0x241258bc60703c52a0e0228a82962b01240a383ad01191cbe0a0872e915f015c4574b0b87660d4c503483188b220c2583c4e90a212c1632883d0914719444514b01877e0d1a378c6ab15fa1ab432c86f08cb7191432d4af781be00aa57ac37506ad1cee192873a95cf12a42234ae383e6150256fc033037e21d241cc3bf06ad0df61b684d506f90e9e26788cc86b70e9c1ad84cf06691a661d288388c331a4434c869515fa1864357809500da08641e74871875a21c226cc1bf00aa00cc26c434186a20d021d4c04d07fa0ea253dc36b0e45180e1de809289b301b41b7c61315fa185432c8602808f0dbc1ce804709b123f61d7808c91f329ec0a88aa291eb12044c348f18b1e039435f414d81c20532432c1a509bd007e07a801f11f2219447a88fc90cb03d4432828f05f60c5c07a823b10cb007c47c80f510ca17cc2f788f091eb17642eb88f191e2141c47a4add80ce072a569c57504992a361438a8b8b12095a541c1d3032d0a762ce829c95032bd40c04a73851216340c6825a86f30be418940f9851a0962061c0f901ee030c1bc8092829b01fc03d814c94e3171429f4a5785a60c5252ac14b1465291632886d08b87170c2b240c3818603dc08f4a3582860232468c3bd11a128ce02581f1011921d602b835310ea1b42517c39300551da60068768944b0efc1b1805d069128861db8055079e21d6436806c8eff0e0c43a467785de19e231ec1a309c312bc27044978776125a1bec39d0efd094e0cb801302de094c2b241218a3a0a6c1be86770c7a181c090800903c5286601f8b150d2e181c24e84bf02ce147458981e30a52091414c85b105c9282e01a8355065d23361b883fd1199146e257851b0eaa137a24bc69b15fa01641a080930816125a1abc39f06ad14b61d583950a5a11e2503c057068527be2d485d0932f134429d498980be1aee19186ba930f03f457943a987520cda4c2cab709462aca438c14310e10a5603a829502350afe2fe82be92eb1c042c9493f84d213a21e2c459078a1252188c23b062124f602b835100d524ee3e581c487e70f841f9492585f22412490c669049d24761da8ae68c4b01541db87050c4a22ba48cc5bf157506562578194922b017c1e38346922303f4306490d8476145a482c291062523b6214834691d3090428b48e586b60cd2470c3550799237611a831491b30eec1a048d5876e0f32468c1510e0923361d283349193122c18285d4918b0eb40a5808c917f09a445bc241062d22ce45988b712760ab449f48b791660abc1598986916724f44c282b91311229e07288a6915f0d5401a806a91570edc04a46b980aa1ae404a46f38c722bf41de86f28d6318f435841cd80760732453c58f04b5228e1db83ce913f00ec18c832e90a30ecc1e7472580aa01b2302c31b0c09127e57d849e8cc30c8c42586bb00be02ca32fc54b07a1125e0a7849688f701641a1447588ea0e0c23d40918406087c330865f0cb22bf404888508c631c94044434180b20d020f1c51d03c5150e02b834085fb19ec19740838076020a165c00d0032117c0a1812b0f82023423b82fd05961d121b3c36700f210bc1a3453b8a760e142a1462f80ce2d622d2c4871635156607d8277021e18bc3188b23166210442ac824c835f00ac0d7826e8b47168c2d2839a91370d3c1e6489786420e941cd48938ade164a447c2cf0625222e16e86de86f70dec35783ce9107152c368462b876e0f3c315809490fb153c43cc3a107bd1a7630f87850d2a2c5434e8330907b00e4042469f8d3e1b42411c1e701191c761f686e48d531c7424a83050ba105ae0b3816982d605a4261416382c6065a34ec0570c2a1a74035806d06860a0441146698dd219a2203c83d080d130e0e286a9098521a622c886890eb0e5429e487188be11ca354c6a90c991fae21b84728f5b117c095416382c6002a372c5430a7a168c3f546b58f5a1aaa315c62b0d6919260bf86490dc921b630c86b482ff059c0bf469f8d3e1aba434c3c9092d19463288084800f001c4284861803201e2231c46302c1063e2c6818e90bb0d4401a8b11097e1d7242cc03f097e0cca3e2c0590776024a116c459028e08b20c7c18f04ad0dce1b987c490ab080c428c51d03c11d460958751024d212e02e832306ce1aea423c47708e6161c2d185649087017c3eec3230fb90bfe2d682ff0ba120f617e812a90730ff41ad8336906b01341d483fd06e20cda418c4a508e120b61f6856490570cac43348278aaa145a35ec21712e91a9e0a084c7818a04aa1fdc45908e10ce619b8339098e0fea22bc1890055115622a845707e61af4353482383461e9e3d386e28c1b0f8420883f30c1a1b022cbc5830b2e095a410cb250c96072a40ec04312090fc61f880929033105c1f644d987fa0cda204c3ab0b7e102423c40c7818e1592028c4d900a1205602a806a839b0734041480d80760212301c20302ce2c02067c16702f6033c3014805875e07cc025808c8fff00ec37747f988160fbc224422f82a208ba3e2c3a70f89025e1de8151012d06160c2802a8fef03a42c780ea839b073419847f38a421fae28f85648fcf0304098849e8ddf1bbc04247b18f2e1594290839a818f031c1f64025804a065a079c3fd0669013e027825881db03cc00880ec8dcf0f4c3c486e689af0eac26b84cb0f611e0e2df85b90f2e) (ReplayFast.packedGroup 6 0x19409a800480cb01941dc8a4e821700ec042861f0d2a0cc425b85510d9a2bd2032c57700ae0674068806b02ce042a002ca4d02ce091c068817b000a019406d416b8aee021430f861702d6186a0b4c169016205a45a981cd068a2b920e6c345076e19b423d8aaf109626120b4c34513fa00645a9834500760c6c10a80550f120f4c44f861b0c3e185c34a806d06620a042bb816914c905ae3c480550e4a0a040b4c16b01a1042e0858168828303541974019828200645ad414196b607345b483410aa200ec1188b3d025e0504044861b14261bcc4fa44098782129c5b3434196b62da40e6803b0f120f4c30d861f113e185c34a834106610fce01d8725077612a21a0c5510aee1a6c57e80cd06820dd41ab83bf15610d0601d872505020eec1a080fb07e6102435b44a985020154381809303422022204c0550e06024c0d082f316490ec62518aa2818f0eac20484790b72031a0e6cb5b039a006601d8085113e187c1f78695066212dc1d881db0aa2010c1bb81190f4a145c00c801b01de165c0f48a828763227c1f7803b010a187c34a8331096e076c2a881ed0a76010c08c87a5003203bc16e80ea839b2d6c0e68b6884630dd41e084a910f907362a8803b06ea12ac59e887d025e0ec41df8089039a186c25b869b0d9a08c428884dd1486281c4f64b71948e0ed425188e096df0e5423c447b8076021430f869506621e14356861b0d362bf444f847b11a92db657e869b08f52d6e1a28aba901303dc179880896a70d145294b3d86ea1004508c4ab0f660d5a0abc4a702ad20e63bf871c8fb30da41a346cd8aa21f6234ec5c50a5911ee23d88d90f8a1f4426fc1a509be2cf447a460580ba1e921a2c345014a292c1a280b1156a00ec5ad4345868a02a434e43458d9a075434e8553068a00ec4f68605010a12dc30d869b06ea144426e847b10722842366c3450d9a280a1a2c69d01522d4c1a2869c96d7154c57a4ae78aa60ee61ba8838868b07542a9803b010a186c34d889f07de181425b83750a2213741a2855310710d161a2847b15610d1630f86170c361a6c10a803b1486015c1a2806b0772102c0848ae7148d2d4e3668a96877300ec1dc4843887e11d234ecab513fe210c01d8085042a1a74558484396d2210c55c854716a52da604080b4889f113c096493b850624ea370c4bf0dc12d4e1da8b5296cf116424b4b5b8a8e228a3c4c3d30f122052584c0850c42186c3038afd16110bf617e83ce9613001c04a499b8a3a1b8234ec03b13350ee61dc869c83f70ffc0fd4aa588be051423b43fb873e129c1fd4149829211d23a2c133154903b620080ec858b0bd4162874481a303440354675877219d2043c08715692ba6193816f0055021e0438a9c958b0214457c621093a2c22043c54d010d21462c284da810f214445780869417212c5a5485190a2212c043803b010a1e143568ab9076a128c1e8485190a20d3c558499b87661a72428c08710a222be04080bc84df0a1c1374851953a21444258087007622bc2a580850f0a1ab448ec3cf076a2ae2457c54d010e214442588af0c3b187435648af923a0f3a428c087115e2a6c562803b010a1e14356854710a122be043803b115e152c04287850d5a214455848af95c2021c2a6803b0ca31944428434380ae00d40368543068622bc07d8b66810f021c55a46e1866214a6370852889df13bc1a5477185f61752043cb5716b62ba40438a9c8eab1abc47044c78a3a1dc21bdc4170ac9021e0438abb06f62a5a043cabb13fe021c263854b079e0ed402f85b2898f27fc55d808700be131c1da85b38fba2ae2263c9ff1576021c356823f1416152c1d683ef0c6e0c6c48086a30b62113c23c855506ca022c4cd40878a96131c1e78a55010d131e52a8087006a1ab411f8331097212f450586ab0d3618dc2a58ab1154e131c43a8543140e149c1f086e30b661d525b3caf3167a1b8a364c6770d91146e2d88900898f015c28d40d181a217fa09ec13d098d146e1d980350d5a1aac357823f0d36185c5058331140e150c036857703460f8428d437b8a960dea574cb5701791b3e2bb8ae909be22ec367412188a604825b1c2d903311bee02283770df51e961bb881c827f04fc095437b8cba00fc25f869506f61e92324c649161128d61d68a348e6f147439b4b61894a0eb422c814b08e52d6e5ad8ab48cfb19f43004b5f82862d7622f812896b72d5c1aa89fe96af027c51446a788be1a9a22bc19108ad009600880248a5b0eac29d852d0a812c9e0f68b2696a700ec5a8c651079d27e61aa834f13f12d2e2518ab88f630eac3d84b49875614e41ca847096530dfc594467588a619d25a1c551132d2d061a78850967f0e0c1ca8540967715445934b37802a00a40c94b3587920272597c37f071a1502596c58d04ad2cae1fc847886330c64199433986e20ce2165c3ad059508be229822e963b07a458e434187760d02449c56b0b25223e143888e8f7307a43dc4301834a0c0223dc3bb08f5206613c889288c3118440c422d875a08b23d2c7a5066129561d68a54951b0b4454648a78516229a445c58911152ca61c6853e964f171429d4b2183da29c258fcafb024519ee33d83ce94e30eac538404f809e004a33dc67b06612c761d581db0aa201143dc84d1032e05b40b7838d06ee006c1b3c5110a2e0d9c2744b1985ee)) (q (ReplayFast.packedGroup 6 0x1c40c2445581320b3416782d1167e1a741d5843508ed10b6052831687db02e4037809c871f0e041c9854085130bbc285401f8eca007c01541b38f4206ae14181a10391026604c8314833b0be45ae418f86fe11520c3c465017505c62af817082f712cc1b284e882db0be40ae40c785ee06cc137409981322a340b6838e8133063c0bd80c70b2205cc0b68099042a23c40ea8289045206740d5818707d9063e0ea818f046a1da20c7cb190516063c063817302da026410a88f107d90a263a1875b051215b40ac893b03461d9a1f6c937128211ec49c42898e921d0c23d875a818f05ec0b68099018e23c4145844312a60a242bb8961031e2512144c16d0132031c221843f12ba10b44ac8289036a258c23f88f112a6033448282f9122224ca144c269120905ee145817b023506763ac876d0e8211ec3a3417b86ee031a0b6c0c700ee0a2c0bd4099848202620a6c16d032d04ce1c0839108e50266145828909ae2cb4264858d0f2e096409986bb0d4e037c06384d1096e0534097834d11e201dc21f842d06ea0d9423a847307da02d412b85b10702159422b85a101321264347819d0a8e0f3c35686370a5506760ce8a26851304bc06388f103aa0a2442144d7818e135c221850e89af031c0ac83750516031c03b811b087e08d409788f10f6611d40998a8b016a1da4492809c871f031c4788842829b031c21f8397070e23c40978472818f23c4063838f002e0e1c1cb814d047609042398441120a09a447684b088f7068423d82830ada1f2a063c241018d132e1c28b6e818f031c2c1858d1219095e3c98acc839b12144c34133846a2c52063c28b04ae075447886df0996284406382590e461aec3538235162a02d426b84750a2a10bc0998925120a171c43482e705f616640e686a91256252c2e6894c839b26640e68b4b0f25145647886df0516096406f82570a2e1454264879708e60e0432f81b700be12c2099c4751422245449289050b8e21a417382fb0b321c3438e89ad02662b442a38acc82671e4c09986348e3b18d40e68793026704cc4fc8a7c8e1b1aa44a4870d0b9a24c42f2892e8e1b253c2f289508b9b1c342e689868e1b255c2f289548b9b1b1c38685cc89af110421485170a2a245448284c9127d132e145811904b1031e145825901be1b7c12b88f103d20eac063877f08e610a438e40c789961e5c26b8429018d049617c81248de30fb42d78564836b0bec137415985ee06d41374125824a05620bdc0e1023504960bd8124836f06c40db81aa8d770bd448246a98d521aec4aa848512bd1aee241848112b51aa6497892d08fe24d232fc457165906ae0718af6834f06ac0d3440986a2102220dc45f140d0f161db86f10cbd084e1db86910d2a2bf434d86af0f8a236424083cc8317062c14441a7834e00aa0c1c5a90b9d057e25284590d510186252845908361aec10983c500c2057a0bec183000605f251bcad105362a12370c03f0dc115862ae856109b5284e0808a0b89160572503c323140d23e647c8a3e940f0efc1cd47e78fce2bec46849f5894e0f041ef435787860d5a354c32308360e6c29086a887ff0ffc418428985122a2a4f9c28d168927b617c816093d70f0c1ef49cb806606fc58744678bc6119a33ac31d0ce9119605189ca880f031420343eb8af60faa064c4650191211e1ca884691c3186c04146b5876e015435a88e0899b0d7c4c444c5898a13324e5c0a1010d21b61e7886d102914e61c6853887530dac1d44985873e12ac22f83fd08e20dac19a8585064201fc1ab85a316c9188e5b18196844f089c0d444678bae17844e543338076188c199413f88ce04fa068c03101a125d61018b0891fb07d446244038806225a451c05b1669226e07b867712e919a6125866903910fae13b80d7049d040e1f581030195208e02588228c070154301469f8d3e2c2a404c2fb05ea16ba3d2c05f078e0d2208fc63b023d1e2605280048e8b07a40ea84d100251cde052808686e3133c1b846f380e601c401546e595d6145235bc2030e6d0fce0b3803d07e51a661e580b4809b013434c468586aa0012336c3550cd9170e04381f511f914b61d586e50b7e14ea266c4cd0f610d16132826906250a7e1aa8344827f031414f813e819310640644455871611e20b5c4550d450326064816a882f0e3425284170d5111460ea81e909a215445a18b3b0026145c2df80f88823114420844d589aa23321b1c3ab06c50dc61b8851089530044230447b85060712231c7cd02f21f921f9c24703010ec609a8247150202221b1c5c515490d062de85c2857f29fc0988a5e839b0ec4566419d8e8a2a120bdc463025505ae1fc83ec82d310045a6410b80ba0d8c580401986620cbc25b83ef0a59001600280b1149600140b48019163a154401d80850c3e1a5419884b7164e2ad401d80850c3e1a5419884b70f0a1ab43108685113e0fbc23d88a311aa12845a485b1021604d454b8247057d042e550884b076100660028a4b003229e401d80850f0a1ab423d88d51416297a032c3b311350016002834500760c6c10a8065010a227c30f8695066205ac4ff4065800a05a45b48551003227cc01d80850c3e185c30d8afd0f120fcc1dc8a76800b00645b48a3713d6227c01d80850c3e1a5419884b702d21544593862d0c2e1884323861b068a0c6c10a810b03d2) (ReplayFast.packedGroup 6 0x2c3418b828f052608341ed801704ca12341ee844a84cb27bc10f4017802e003c03c873e843f0f740e6821e841b0bec120831704ca0e5c05e80b90ee2083445143d58af205e4334439785f6237416a82d30ee217444648397091e07321d1cb310dee20621cbc5a90b560bec120831709f21dc42498396873315541ed8512872f0e6c10f85350aa90dee17581a104f620820f0c44d088e16541bd4169820205b2001c39f02d1000610189750a3a000c00081e115f21baa1cac2770ce50e2e22e85a308f10e1e01c8383876e2c121b6c51d0e510d860988a868693153c1df836110f10cd626988cc80370e9422d845d09a60cd4202838b072a1e5c27284b500360d221b4c9e313ca17bc4e6435984ce098c0b0431981b20932163c2ab058e22ca09fc5c5027d0c3622d839707161312180c2950a7d0bbe2208078859f10f442b42cb9192218a14ac5bb0b821cea145c39d06690186252806105961f72137c05d06d201e2129c055076e00d41aa861884a31674144421f87820f541cd41dd85a60c4a0e8c15111a2114c58f41cf893e234208fc8d102a2114c060811f0c4d01961a786910d2a125c35784a100c9072601a875d0e49071e0f98b14833b153c1dc40f38742133c1b680f283231524324418f87da02f20c4c56d07c21b2a027c28d0b06013c2cb411381f6044a086c067021903e62c180f881c3038416785830d7d044607d83e101ae104c59c8110825315e40bc89210391046e1a88004820f059c25f851d0cba1b845898697056a2c5a081caff0c05031e1af87a481330c2410f407386a600bc328407189220c1408385d30ac61072037c2f301ee2c92015c02b018e026416782d1051611d4072811a8057031c0c7807101320b3416782c10516071c128819100ee01bc015807b011a02ac1c08383062e115c17c80730252040c222402b838e01c40c4819d031200ac05882410132031c0c782cd05a2288c2a389ad136217b44d9419d89a2289a0c4c09900e2031c25b82cf05a211d41fe83ef155a032e01d8318805701bc1458099038e09440638071059e0b04168831705f600ac23a807387d20674065402b83220624039802b06b107361c0847680e706440c4858d08ae01cc015818c838f01c41458119168d06362d7873a818f01c40638a73023201c4063828b031a07740e8828b018e0264038818d03ba0c3413741b589a215520d3c321070214fc26d413f899629c2063c18f01320b3416782d10516031c09f8241034e250a09fc947128a0c5c17d85d71291038e17b8229062d037e17b822b062d031e21a818f01320b3416082d105560a2c06380df136625ec4db89a5132215b41208317169e0be44dd896d0b3e06d206fc0c7031e026416680df01c626c409f8429135104fe0c78099059a0a2c160898f0b3a06dc155813f137225ac144867f0d860732071c0c701320b34160828b01c626342eb81b71325038e06f80c701320b3414580e312ee06dc2eb897c836f09045a740e38b3a15cc04c82ab01c606d6144867f0df206be141859281c70264166828b01c6175c0d740e381320b3414582fb01c60c5c1208968835f26d44b7813f85f222da06fc435031e026416682c112e6268c4c582830b3a037c2eb89a681bf10d404c82c1059a262c155828b036a10a4071819f1342259c177828901fa19f2063c435031e026416680c701be17ac4d140df8516026406380df05f610a418b821501c617ac06f81b5033e15cc0c7807101320b3416082ab051625e44c789a90b3a0f844b582890cfe1a0c32786870d4a1c2425685b70a4604fc5a3811b02e6018c0e3413f8b1a033412883f70652136a071c2fb09160a542e9816d027e046a06fc18f01320b342f585d91371031e0c78099059a0b444bd89b7018e177c4dd40c781320b4421a82cd134a063c4db856d05061fc43f7828b05f606d42148317033e26ac10a8b590b26018c37a811b087e22ec07180df036e267406389af0602260a0d3c9450bd6251a063c2f7018e06ba0b8c0bb02e202ca0c7c099059e0b4421d844108e90536022814c830b02f439b80b882e30e8c0464159876e21b2039c399145d00ae1cb8391005501c60c28119070e117c22c816d0722026416882cf00e210d45028185031e1104129843f00e6144c0ac817100b602720b8c28b01320b34038843f08820b441678435030a28141c3839104a601cc28b81cf095622fc137830d017101ce145807303b2069c379817104b50e1e0c2807101320b3c160828b070e04a42528294870f01c4252809905a201c421a82cf08f2061421f8441070e076c474438780e205b40c2809905a20b3c21a818f05160e1c18b805b05ee02721c3c39f01320b340c281cf01710a5617c842d13d9094e22f845b0195073e02088c4830b026403884550516046c21f8251088212ac0c288270516026403882d1059e10d421f811b01be094422084290d261294160818504aa132c18685130baa09bc0db84e707221bc20c2c1dd061a08f4577850c80e3026416782d1051611d4072811b01320b3c1688475114e0b340228071029b073c0a6407181320b3c1688475114e011407282cd07f206141cb839108be1174065807104a5061604c82cf05a211d407283f9036a229c16682c108ee0e142d7818502560a540124185808a026416680cb04a60e041c38071808a)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc0728671033e115c193832309d2124c0d281a30252125c181822681cb17bc26f879901ee09f415882ed09ce190c346830b042a03943e4820f08fa1452072c307003a0e24094809d0406292a066c5f50bde0054013812f057604ec066810f0996139c2e880e501d21cd412a827d109a03c426f879881e303dc12882650cfd039609785f5021e132c27385d1060e033415d85ef057e1e6407882ed01ca108c4198305119609cc569884d01fa199459885ad0e322c94320868b0fbe11f40aa830b040a04a2078c0cd057604bc00a802701e2095442682e9023a04da087c10f0876110422187231109043e066812f064e005419280270fee03ac2198437084214d42fe87270c1222f420784f104fa1ed407d884511b6068c08782e90f790c1606682bb025e0054013883301d209cc5698665004209443cc82bf860a284a0ffc30515e104ee32f86e10d7217bc09d8717106504ee26583070e1a0aec1398ad30cd618fc2f784cb025e139c2e8813b0646129420f81ff057e298c20688ca88f30e441c084788e47157c2fe88a109f61c7619588d68e1323cc19588ac8cbf04bc384865f0bde1c5e09784cb09ce17441c88381064e0c9423c858f081e2134543811d11921e62386c43509911c2609785f50e1a1c241068441104a0364450470d8bde0c1c265883301a60364264843511610836106881f01a61c82384c43303991be629a887b10ee176c431455990f620fc40b871b10be0acc069847f0ab11bce353887b0bca21ba341c015004e110434146f1888211ca370c12f0cbd1b262be84b28cbf0e441c0865f08ed17f636489170bfa239a364c5f30bea237a354c6a90ec51b0e16587808273047409c82888c6708e431946bb8b1e11e235cc381025e0e4423c4255864e0c941528255081d17461c880270256174409344e789ce17bc2f189268d4f1a9c2fe85e711d5064e01480150326066a22ac6b908aa237a35cc5fd0bf6244a354c6a911d6178c47146a98bf617a449146a7923617a446f46a591ae17ec47b46a19176138a16cc2d90fa5188e014801509f6141c311469d867e109c4604697864e0c842bf84da8d270c9c19084db0a062cda347c9131236175c48b46878bc2244a0e6c39103991a0e21980ea8d031f842fb87ec8cfb075459b46738ee219a61ba89f48cbf10cc23c464f8702005411a808c8c931fc431ac7ed0bd61fa2319c3dd0aa91866252815c8c07047454345d3864e0c941a045d189161c622e6c015004e03a421a80f088c7118c3d145c1919202722ddc8c5017916de2db85bb11d6175c47345bb8bc217b449345b7923e248c2ed88e28b570c9c1918aea8b5321dc22b886f09da17c44358863067e109c42f457990ae15e428084568b3f15e422b8501111915e627e84fb0921118623088948abf0c8455645358a6a249c2f488e68a6b17d42ee88ea8997132c48f85fb11cd14ae21888ac8a2b023c0aa450b850a224a27cc57d0e75139e49185dd123d137e26585ef0bba232449142cb90ee21cc2eb85ed059621ea26bcb1504b1134e14a8314896b134c25a87c289a71eec147886e899717bc2fa88e289931cd42f7871a896b17ac3df44b38b421cea256c891112a175c44c412982521fea24bc4970f85064e2818192893f201c40585eb101d124e249890a892f1ea42f787be8927241c2f7886a8923215c44885ef11291196232891b1226178c437402387260e04011448f87260e4414988090625115e22b8917122617bc437447b88f6238c47385eb11bd12363b9876b0bd61dba23dc47b122e17dc48f447b8be217b44894023864e008c1c4878288cb11942f385f9124511d623a85e70be6249a23ac91b0bba245a232c87b0bbe21ca230c0670e71115e22b88770bd621ca22bc5f90be6247a22ac5f911c5111e1dd8000888b0a3c112434387122bd2164c3910591081e01786b8835b06b427441c39056216a0a9c7d3055a1f3202cc1bd038600d4129832f066201641db854b11061a7c31586ab0d5e1b8c1038afd0d36185c1a186db02a61c12180c393070207b418044398ea620fc15b887684cf099c21c43f980ba1f621fbc3a507fa2392164c027024e0b2409643ed804e1d420fdc1fb08c108ce2d0823287d3035c10f425f851e08f45a7424f855e0ae44e04129901e17bc405410d84ee15e40bc824f025219ac12f86a102190af607b82ed164904564cf82bd022a24a414988dd05aa0b4c16182cd13be25344e289c301a6087c332802104a225c417c83ed062d089617b8225062d0af61f682ab062907fe13b80d30aea0af40ff411588820fa44e180e1005610ec08a8b8f08e90fa61f483f912fe09d41fb829308760c4c21789d50556275c2bd824d085b2d5433543e987f225fc13a844113b20bdc17c82f5137e25c44e281a1087610bc1f489d513ae1b2447a43f988822764149843b0a0613dc21789d513b627744eb83f9080b08ec18b43f985ee0be44df84df12e10fde21d89d501b225341f6831505a6267a1f6c235133d0fa607b80fd125210bc4eb418b85b6062a14ec45908ed04de09b829c87b709843638414872f019c1ea42658c66043a09bc6810c7e04da10fc27715a504e6340863f02720d8409b420d81b2035438b40178482237400b81f505a60b542aa807b05f61dc42e885ab0b52087a00bc77104820bec46e82d305aa) (ReplayFast.packedGroup 6 0x1bc18b82f90c061e62037c26305221cd40698ad30cca01bc0ae8b24842f09d415a82f70b56037c483829103461cd40698ad30cca0084592828902bb03ec3cc88cb09120572102c5d70fd9067e089801f01b2175c43985c902521a3c4848287038a175c4268391004e1dbc0958241062e0be40cf8798838b0a1c17a82c10625067e2cd82b70271036608985c902521a3c00f887701b2242423c8113003e21dc2e481290d1e09042e4801f10ee03642c78195050e0c5a0cac39307220bd40c640d98226247c00f88770b9204a4347883704f2036414784f5121613fc47d88930dea22ec4328225101d03663e18113106e007c43b80d90f8623ec0bc891f0ade09e444986f71662092c0ca87f081b3036445a8113123e20dc2b782790b9204a434785b709d613f448584ad0346107c2c988cf0dea0cfc35040d98226247c41b856f04f21724094868f0b6e157c0cf890b0b261bd445d81c50f86068c10284fd095a03641a884e2840b1f0c48f82790ade164c37b8b3111f6144c0bc843f07d61ce20e2c1130b9204a4347855f09fe142447d832b0959067e08985c902521a3c2af84eb11f60cac279889481b3044c48f856f035e1bdc59881a304f2007c43b8b59042a1fc406c824d032b0aac46e40d9803e21dc06c8a570ee504a62ef85d9123d044e2e4811302520654219819f0276071441b855f084e10f422088cf112a1ce4195827711f6140c27687c30352242a09dc433027507162ec8129032a10cc0cf855f105e109c21e8441118e2234398870904ee140c27687bb120606a6033833f0221067e45a85d9115906560ca85d90bb6237a0cac9170bca239a094c50509f604a447d85c90abe0e4400a801d07120c8c44a832b116a0654278850708761084473890b0f8601e423088cf092a11fc19f8a0e825313ec08985c90bb604a446b84330276110427d8829087a221c21988a5002a007401383230e5603bc06b84f10a0e23bc03c87b700ce1a744f841298a0a176c2e48391002a00741c48323025205540ca88a1087610843938507117a125427887b500f203ec46d806705020cfc0d1863d141e1b6c2e58678832b044c2e4843302761104219881f032a05e40cf41958866109c44e84fb032a067e28387ae832b1c840148015003a0c8c0dc8067033201e4500833f09e222a20aac885086621fa094c5db022617242af83ef06562214278850711121eac09d881b0252109c440412982f209d40d185710b360f84094860f0caa092c0e282ab042a0c5209dc3930722005401384410b061cec2d782f50582223c07580f8825312bc2ad41138b92007c2af88770df21764219886f10b603c627d843d10ce03961958856803f157c183801f0b92177437c84e708ea10f421984fb112a01de45a832b11f5007e00f892700ee132c183891f04fe039447d80f109221094467856b11921e6c17680fd0cde115c0668509092d03c648f855f065622d444986f50e022c8c464879b05fe213c078841f119d03c607e867701cf0c9c191819f09d2124c0d2833f0252105423e87c881cb0c1c03b801f08ae132c3f885310c6503360d181a1092616ac0944077803e249c193832500ee140c2bf84ed09f61f0c207890b0bfa245c13d821b0346213c213844105d2233c39c80fb164a192c0e5843d08c101de00f855f11f601dc2fe843d112a0cac21988b480ef007c49384f1121623ec2af8327064a141c28287c3112a0cac45a8581081e213c0d182e908761ce413e80670842233c07d87bd022501c62c080e4803f0c9c19185f5019a01dc00f80710ec214d42fe8aeb0fbe13ec46d855d0b5a235c28388450f6a0ac413d81a30a0a2214391843b0e4e019c1ea882501cb0a3407382590c46096a038c01f019a01dc2af843300e2039421e85ab021e109c18187df119217542cc85ad08fa1104283813b01e20bb40ca87af11521c840aa889c832b0cac3db88ef0e5623040aac27b034603ec19f83da82771eac43f88870e3e2204420888904f6068c2b980fb07c20ba40ca40e580e217cc2af870901c901c62f98307064e0c94281857f09da110427d8475115a1eec3988903084e103c13d81a3118e21241f080fb05d209843638413067e167a00fc0cd00ee157c00f80710866232423a843d09f6043e44c88ff065622e2038c5f5064614d42fe880100e222f428385fd0f6a09ec0d0821709e213ec28288db11ae2214391833f0876138439386db0caa2b7200fc0cd00ee17d400f85fd10021e3c28387b5042e17f428288850e4610ec39380f700ce0dea00fc0cd003e01dc2f98327064a11d4403879508660bac456810f11e6140c2bf87bb0882103c13d81a1042e1cc442482b1057a1a22087c5f30abe0cac072c43d1119007e06680770abe00a400a801d004e10f4072875709f6007c19584330eb503960668077087a00741c4809d01ca141c08740e581ca1f5a087c43d0abe0f74087823909f610cc09bc7e506561f6a087c015003a0bbc05d40f18f220cac3c340778bde0c1c00e83890ede115c26584e709be01dc42685ad0fbe02743f680e587ba08e404580b880ef137c18385ef01ca1324265830709ce115c193832301e22bac18187ed0446157c10781a907ba022c04380bd0a6201dc28940f189960c1c22b838907ba1fb411c808b031d039618385ef09ce137c3cc82ed04fa)) (q (ReplayFast.packedGroup 6 0x7d41ec80bc823b019c2af806307b2039e04380ba8137033408e402180e208a4066807100de03c417d8317050e20cc1488735062a0aac13380270c92295c161876f109a034c2ce821f0cca0084144879901360492033c0cd00e201bc00f83270646039c07882fb025a224409c8317051e0a4425a873500ce0444372880a82230334038806f01e20bec18b828710660a4439a801f051e12d413883150556244c10c81a1039619243268a57166204443b74139819a039c08ec11d00e104b603880cd01ce045408ec2350c6904562f5807100de033407882fb062a0c5c1558291050e1cc441788190c921bdc1698b31091a0446069821e81e3248c2f5891a81cf0334038806f0abe039c147823d04be13d411283171246243c40882f905ea06542b481a50f3e214c27f810f0b1e20ec13c889b0229039e03880e701e20a440db40f1802a007403c8241062a005c1ee85ba81cf039c066807100de248c3e38569050603c441d8111102208ac06f831505220aac39e85930dee1fd459882d3043e034c3bb411180de039c06684ad0f8e248c2b480710abe06840888291023a0c5c094c2370fe9047614182f905ea1e7c429842911a606bc07e86770e0104463e381a1002a007439e80790c5e08543fa83dd017a14c40c340f180e20e4c1c881c50b1a0632073c0cd00e201bc2af80e71246043c47f84ad0f8e15a407880df10220684088883b0b1e10d40ca873d062e0854317411182f2044408ac4350e7904462858067036503c647f89230f8e0a44143873d1076142c03381790dfa144c37485ab03562042073c0e7002a007403881b7052201e42af801707ba02f41c7818681cf090403840cd80e201bc2af8293019a10cc07384fb087a06dc08740e7819a10cc038829300de157c073848f06260bec39d857f087a043a073c0cd087a0334219807100de157c073813b022a043c45c883b0a0613b421384410f8e243c469873d04ea06a2073c0cd086601c4149855f05f62d3c18080f10c9e022c44781930d2e039a078c071070219cc03880cd05262d3c11d80f100e20a4c066801d0712038c2e080b481e3005400e82ee81cf1f6c3f2832b0fad0336038829300de033408e82fb039a077409440e58e3a2282066c07100de0e441c080cd01ca039c08a40e5852606da066c07105260d3406680e509f601c4037855f07260e44087883b0b0207140c640e5836e01c2066c34d00e20a4c27d806f0abe03341f7832b01e2043a066c34d00e20a4c27d806f0abe033421d810f169e08dc3ed40cd80e20a4c03780e5019a1cf45a782370e2503961a684fb0abe0c9c2ae8581021e078458d40cd80e20a4c06f84fb00de141c39d84f1091e0aac07280cd11fe03c65a782370fc903960db87c6819b09dc03383d50342068c401407180de007c2af8327064a21ec0388817019a039443185f110de13ec278813910ce21ac38d827701e20cac42d8581081e141c41f87a9056a068c1cb40f1803e033407283910702215c073c43708e10396066801f00e2205c167801f01ca109c42f843310b6157c19588670a0616a43d4844104ea1c6c033811081cb10cc42d80f10abd033600f806f10f60c9419180cd01ca217c20e826b0ba9039600f82cb01ce007c439806f10f601c440b857508ae09e42f68863019a1c6441f82b501ca12442af8781086a216c195886709d6124c19f860b0491039e00f806f10f601c440b857510e609e42f68863019a1c6441f82b501ca12442af871b0ff2039c42d411382a22a1a073c817064612ac23584010ea60b8c0698a6f069e2b32072c42510be10fc218871b10b6035c21680b6819b007c43985ed10c601c440b857500de21ec23e84870916217c3c080fd01ca20fc15a80cd0e36039c248812d15e6044a096c01f10e609e43608b31016e044e218885a81cf007c439827901ca20fc07386c70dfe2062073c01f10e603f4037887b01ce226a072c01f00de0bfc43d40cd803e01bc43d88730bda218c243885f09161e0407e847d00e2205c13c84350c22216a038c01f00e21b0c192832700de007c43d80e5081e01c443985690bda218c066814f0225039600f807110e615a42f68863019a0e441c086ba819b007c439806f10f611ac42d80cd0922109442f80e50aba07fc3c080fd087e1c6c142861108fa173a072c8730922109442f84570e7616642bc850909e6219c24b8493095e0a0c0c48176819b007c235885b003e01bc43d855f064e0c9419588670b1a103c41f80cd0e360b6436f40cd88ae13fc24b80cd003e21cc141889b0d8501c600f855f025a01c443785f110c610cc2138441087a216c42f871b10ae0cac1f080fb10ce140c27685a90f5221ac20981a30d8a1b5c27140718abe13ec282807101ca219a096c01f025a218c2f8886f0a0a215c00f855f07220e0427d88670656216c219847681cb039442d413989f6219c2af843b10b60cac2218856821b019c086412d886611e2094c7e10be21fa208ec91b0be223aa089c027072204b400f8781107e16743a984390271036617d82a880df007c2e481130b6e04a434780d90bae21cc0cf85d7048201bc18a82c30fd901be2eb88330b360e4400e8389004e21341788241062a0814169876f025601bc3df828f01be0c5c40582f90f32027408e8a89040628e2037c267056a09d410b880b0342) (ReplayFast.packedGroup 6 0x1d42be813701ae00a400a850709f606640ca82c7047207e20cac323159a0d3c55041938046061a0c7c76b0ea6179c3bb418780ea061c037801f05f60a4c2ab824106020c4a0c3c13700ea035c1938325004201bc00f82fb0526155c189823502520b9403b8581081d04de03a8021026e05c6037801f0277155c11a87f0826f01d41938015064a009c09b834101f20444075413780ea0e441c0843b0de104762a084fb0a7d037e0438381030a02ec51981f103b204da03ac075023a0c9c1908015003a0e24037858501be119409d823b088a0a3c18b831505f20b5c16a8295013a05c40ec84da8277047406f807508ca01bc191813b068a12c209dc585064e0c84014801505aa0b4414a88c2826f0b7459b40df80ea0474037858501be061c0da811d00de04dc236802700ea16140c384ff01be04ec36985a70f5a035c1c08323048208e4411867d02f2063c4fc8256831f005400e8079103a1afa0bcc7770ede178c3a9413b8ba601ba09bc0df00ea04740378585030e1aa412081b480eb01d409b811d07020e2409d83df08d201ba09dc07501bf04741ee86a904820474354806f064e0c9406f4075823a01d40ca86a880eb01d40c98179035604ea0bcc075032604dc08e846f002a055c12080bd0176170c18a415782f2248c0ab891a82d3090406fc341062901d608e81950d5206540c981370b0e0c9c19285650b4e04741c88381002a0e2401381a1084611bc03a8291092a04ac28b81690482037c0c781a9062906860ca8193064e0c9408e8391002a00741c4832300f2112c1a0831104d60be424d841c832b04dc23481928273065447581390f3d06560ca878f08fe1e2a0cac483090a22f209bc11d00de04dc08e810f032a035c2f185e10386039412083dd09a615520c9c11d00dd04ee28b813b0a1904de0ca80d7023a043c2ef8708823b04dc08e81930a2e007c0d082fb0809068600f828f0a2d064e0d08469032604dc08e80d70e1217e40ca41a18342064e2d0818d026e047406b81a7032620a4195881f08d206ba0c6c327064a06320d7c82f0bee20920d3c13702ee06520c9c5a1026e047406b81770e12070c17d85f701ca16941228449120a2c3415582d50476118c0fb4137835a047409b8193003e008448f81a711ba1fc20d3c02105f609141c983810556067c29f81af163607fc0d3879a835f0c842b08b3703ae075418b41a784f20e4c193847d090e233c07e81f70c2205cc45a858b034d067e01082fb046a295c16182670ee61744427860314161e6a0c9c11d08f504de0108837003e0a1c17d811d06260b34324411d823a04dc0d6801702ab00843f84137823a008400b87f1023a005c06b8177026d047606b815507ba007c2598177035a06540e1811d0fb608e40cf411d81ae06cc13f85670656064c2c986f7166204740d741b38b1206dc19581b3103d06de0c981b3857206be236875b06561d920aac155035a007a0aac1a101ae219c195815510b5068606b84cb096605dc2c286a5065622842fd88b082ab05dc00f40d782aa035c0d081af03631b2400f41af81ae055442b88850bf622420d0c857110a17a444c41558362055418a82d50fad0576046818481af0684446815d1122035c2ef889881af068444680d702ba22442fc885704760a3c5a7415d82ba226401086c91129057606b84f711120a5c0d0888d00422254220871f0a06109c2f388871102215c07d823b088a057418b87fd10360b9c0d2839510c9035e06b81558042225206bc1af11221eac0d0888d0942005401384410e3e10cc0aa86c91132179c42b829302ba038c40d80ef0ffa035c10c8a6d036308d43eb41af8342164428b81a1111a00842ef8895113206b62c284b283430f740d082390fad068601081a1112906ae1ee8381002a090418a80bd05ae06a616a808c83431f5c0cfc5330aa906564588891065623da0c9c5850b1220a20c6c5890ac9062643385e911fd061e19383210a5e136a0bdc45510c621cc2fb886e825b04b4353886282f305e42f285df11c505e634388de82ef161c259415d971e11b434141578bbe17dc475413b864e0c8c0d6401f803e008443b406f804201bc49341398902234a038c45b00e100f601e83b0825b128437941298afe1a4a092c035127904762bd8318816f09dc05b4115875e2b8a088c58f13e503c601d833081b306c40bd40cf873e055a010c5b10041033632280ce8137116c59540718ac6105a033c385108d008603380cd00421fb42f687e080cf01c4066802108f60e441c0823714ae11da010c02100e201bc04d806702521fd418a814f14ae0b0c16487770c06214a033c02100e2005c03880210482019c01083d709fa0e3c2aa409b804201c404d80d9048217440a2831481b3019c01080cd00e201bc491879f02520be418a831705560a3c14387c7107613f40fb817911fd026e010807100de026c3cf82f90252099c30c409b804201c404d824105f6099c52b8a0b0ef5026e038802101b209045a78315050e005c1724021819a01c403780f105f600842f5809b105e07144478849091a174430188c90f29026e01080670bd6026c21f873081370084033806f019a03c42f5807105f6044418982ab0746026a088c021019a0454038830f11ba192204dc3e90a55008603880cd00ce008424f809b062a0444031811d0c92))) (q (q (ReplayFast.packedGroup 6 0x2ac40398049002a014426a8a1a80a32ac40248835002b014c00a805080a70d4c1e580230ca2289c50f808710ea016450a405180a22aac548888314aa1ab454f8637098d014603183cb01cd012654e8049156206fc019854d10e901260248a9c809f015c1d98353063a1b4443a867b0d5a06e425b81628093013c558804900a600bc0188a1b00a2285a029cab1009e01242a683530ca2014c50d40498a46153401183b306a61a7c43a81bd0ca2012450f404f95621e74037854d009d01be01a80311522071c52e404f86a60ecc34f8875037a148c55680498cf61b3c17e40298a8e2d4200ac03307660d4c1e58015037e1854309861710ea08fc357854b079a2aac0438331065e2db45244027810e28f42a38035003b0d4c00e86d0804700bc01a8a1e804300cc1d98353153a292c58881bf04a6184c30b81c9065e2db43aa401f81b2143a005c055076e00cc5108159079e18ac0dd81c10d5a1aac31b865915fa024c07b82f30c02059c28e81e30a4e14942ce857109761b2c18f800b07ca1a8a00ec055076e1aac3578afd0c2e02540498725102a082c10480f70e21005e0a38b1500f6117c00180c5009204f4093840702c20d6408081050fee0a84074401586a6272a001c55f0006007c00180150046005c00e8154802f0084001801708f5008e001823502a900860018015004204ea00bc015002e008400187f0803b067c18a401580de000e00e800306ea01d2001c327064a000c0b483430039000e2e9802300ee08cc05b801d0b620e441c084ab025a0dd42a2850709f6035c03c8189065a000c00a80a3005211cc21d84210722009c0958389092a056c09c8acf016a15643a9402988de043a00ac1fd002a03bc1b68ad0800700741ba8391005203e402780df000500560148015033207f423180ef145501e600e802304660dd406b812d09f6141c3da80e511ae10ec088846f0e4e20943b080d3021901de00e838916d5007603b808b003a023403c40b78b4e13e2046c08d05ae03843a580b681c3023416b80fe816f023416b8315011a0b5c00e808b00ee0e441c08029002a0e24013823502ae15f4149842b086e14041bc84951072065c09c8a9302e604a45468462811b023400e808b00ee0e441c087eb02ad023603b8505004600740458381002a1aa4046824102b901e609685050d51007600e807700f20b6c218843f002a009c05b8b8d08da03aa05bc01d00ee10f403c818b01160a1c23284fd047214cc279839880f30074013846d00ee10fc00a843101d62e3c0458029087a119403c84fd0a12065a03cc589064e0c941a0825c803b11b403b843f0116007403c843d02f101e603b8027002a03a4218820d00f2169c00e808b087a04cc05b80b50b7a296a05bc873102e20fc38d856d04f20acc38780b680f3038400e808b00ee13e40bc846500f210fc21885cd0a1213f4106811d0a6608e4073411d85c20472099c8b91162178c42d411d805200540cc80ef08c629a2070c0e1064e0c941a082a681c30c9c192834107220fb200ec391004e0074162812a803b0234011801c811b0b5446e401d80ee0d341c08327002a00741c48323011a0614120823b04522cdc094846301c2027417c843d0a1e13a4136861881c304740c2408b80ee0d341c08029002a00741c485a1031a008c045813316060384236808d035a06140cd823b0452118c04e811d800a286a070c1331606022c2d0818d004e038415580ef054a11b43e040e182661684045818d023a04dc2e880e0826f11b4099411d8046168408e818d0b8e2b4456685850466151c4798913105e12fc0fb41338d92022c08e86810fd104a6193832110a1047604585a1031a01dc28484fd166e118c2e982a30e962a3c077c1530f9d038657682e08117008c2d0818d00ee00a400a808b0a1213f411c81990ba607e205ac0b50e9a0abc40940b585720ab43a7408b804601dc045823305be10dc21e8132811701dc1bb808b0046039a045c077004e16840c68177002a08d40bd843f01de1cec19383250682246423684a501161c641068aa7016a151c53040b5849e21ba045c76b0ede17e43a9407986ee01de03a802102e201dc09b8075064e005400e8389064615f406f808b0526038c16b831306f20c54134809d0476090403c80b509d2144401184d70251022e0c780e1026e022c237813681c304dc03a84fb0d92038206fc07505be237423780df0a6e13ec11980e188da04b206fc0750afa12cc045c46d021d01de03a80770116008c037801f046a155a045c07700ea0e4c1c08023023901de03a8137030e022c03b818f01bd01de03a843b0042035c193832501c21594094857d00ed063e0d8807481170c9c192808b030a08d400f857d0ac9061e03a843b004204dc06b855d01be12cc00f80770aae038411a812881bf01d4220843b026e01bc445810f09f604a406f88dd0259043e03780d7021e03942f285e90e12070c16b874a826f01d40c3857d064e0c942b285bd026d037e34b812903ca037a09bc075032604dc1938323031e0a4c18a824104762374189812904d22c1a0c7c0270722061c03a857d064e0c942b285a7025612cc0c9813701ae005400e8195025a063c220843301d208340d08697034e140c03c41a787020c8c073882304ae0d3c1aa89f08343035c0e187090bce043a0cac1870326) (ReplayFast.packedGroup 6 0x641b1869509421abc46a402783de056c005835506ca2ae40898964802f02640028003016a07ac0f38abb002e299c02a83ad006a0d5418d8095152e117c0a18027097e235425084770b62266a00bc00b06aa051c00b840101361ad431284a1021203b42cb8056816b001404c83ad162a299c05a804b104628d40978a870182073c55c40b58006001404c8b1514ce01541aa831b016a02dc54a8ab7004e128c46a40b782960d5450c8a96816b001458a8099000602d40088a87012a030455b8a3703a100461d6845f028628d400881270ea2053c23b84a10d6902561db803506aa2a1c04d86250e0a189c11f832f0cba035404a40b586aa299452d810714b1026e08988f9156e041c5494099800a0184005402d805a294a002c00306aa001451440978aa200f202bc3650899000e0018ac3106a013600183cb0179000e4ff8003009a20d402b404d80060134556409594b2047c549405387fa0e9419c84a90669006e1d583c7003501262778914803701f40af4003955a002c34c800300fa012455d4003874a0f1c03e835d0036245444b8519012a0fdc1fe8419096e0cd4001812f0676188424e8052812b0284514405780ae2b52045ca87025e0482034c04503b209ba024c01b06b60f1c201403d957200f455a403f81c60bdc3bc403d807e00f42a68215155a01a40248315154e0c24005809f13fe0d541b289c680d3153410a8049062a2a9c1848a4b042a083c10189bc807f00f42a683b509462ab41e886ad0f0a2034514403d807a2ab401f8a9c809301ec1d580690b8a052c0fa838d0136013c29d403f89460eac51480ab03de27fc58a8a67007e0284525403f86aa0c6c02a86b511aa044c013814310462a5a01ec03d155a2a741da84a3014a19b44ff403d810202e45568005069a1a140058a4b13fe2c740ed8a9701ea1814533803f154e20f401e8621150e191c0648049096e0fca024c5110a2e13942ca80490aca16e4045403f8b8a07b45908b27165214841fa841907f100f61238135107a187c316861b0c722bf43108647007e030406d80dd01860cac0be803d02ca2af2049c10307a5023630e83d081170dfc29c406186ca0182042c401029101864c4806080370d7400d407995d220b203bc36908ce27842ee89c880eb0c242a68220807300e4199818107de1df2039c663043901a60fa8a70806700cc0df86eb06de18a4066806880e3173c0c1845d004101be2a384a3070501b614c80bf089d01ae1e580ba80cb194c53540598d621d7a02bc33d001500b65288107149900761e48459075600841d5802d0039014622c83c9004100b62df83fe803b01c43f940198b8a07d447e814b005a006200ac01110c1002e558801d0ca6007426a801d002a002c4fb8039010a188424e80510a3a233425b80538a8e1492028c3a713f9000e001838a809f000c262404980061ec2014c0030b450086001839a802b002c00a89e90ca60076556801d004200ec1a786510a9a2a72010c34f0f12008200ec015145100261018008802b002c00a80ab13fd005654e8015079602ec329801c8047128c04c86b307a1002614d845302a2025c313863b0cb20024091401d9562008c3768afd0d5600745564023802a292a004c00903bd008600589fe803b15345a040158016027c4ff400b8016005400e8ab100660ecc1a980291451002e00a801d156200841a98a4b0a8e002a00acabb002a1544011801d1562015c1d98353063a28a41e986e70c3606e434d8b0b0a86137402483711559012601983d30c3e185c03580fb0d2a199c30d86e7113e0cc42608175094603443064023906a008c55d402780661ab435586af047e185c198832f00da05d40684023802a00740198ab107660d4c0108a4b00460f3400184a103de2c542a883ad00ae0ecc1a98aad14ce009c25b830d0fc60cc40e4812f02861a4410981b9150e2bf431c869b15720fc43e8854300ca053c100840b165212641088242804f14b429e80711695008e019805707660d4c35686ab0d5e08fc57e869b0c2e1f443e28b0b0a8601b40d282f301fa070433c86db155a1b8c19840218142005200fca55154d007600e84d5152d0076010801f1556151c010801d143e008c5228ab08043007400f802315622aec2a383b306a60c74368869f0cf60bf443a86ad0d561abc25784bd0dc61a8c34d86170daa1b641f18543024a1b2c36380fb0821007e54b801d002a0eac0f4802315620ecc1a98a290cce009c5a5401d803e005410a8ab10092079c58a80a100422aac52e8a410062151c00e4021802a01240f3804b146a2a1c00f8215156200842a38aba804300d402583b306a60c74368867b05fa013c01086ad097a12e4060816a8093007c00a8ab1152a2a442a38035042a0ecc1a986d10d3e19ec43a86af0346185c09282810f4d007e00a80490a8a2a5c52a804b03de2c5422881d50e8a13440cb80f9003d01261d7801503de148c10a8ab100de2c540108a9114ba012c40280a1146a04bc5208a870182073c55480278aa21ee40ea84d10a5a148428f802503f500861d983530cf60bf45a0869f10ea12bc2bb86af0346185c26182810249005655883b306a6012400a8a9b0042287401780288043012400a8ab1004e01441e580870041009e02480151562009c028c8351531009e54d83cb004d00562a68ab115be)) (q (ReplayFast.packedGroup 6 0x2b1454d400b80020e741be801f0a8a03cc53d836b005e0f0c0108a65156e2a5400583fd037e2a1c1b083370e0e0224006814f0c4201cc04e4021803e151400e84b7115e0f4a00fc00106d60d5a00ec36b07fa0a2a00dc077003617b42f085fb13a5006e00d85e90bea279a00dc9cf0bb6274200cc00301520002002c001014e27fc009801907de2aec00080cf025e0fec2d880a713fe00d41cf80050a3219a42a286311451006600084cd1452227c1a88ab0802b000405389fe8027028c000401180fa0002005c45f009a2612004c54f06ea12ac1d089eb0001001603e80508003292c00e80030016000403080048003000400940058016116403d83ad0782008428c8009002a0014565814b14aa2d8400880231581004e005845900f60eb41e080210a3202b40048015000a28240a58a5516c200440118a028003002400a8001000a217400f8a9680130054005822d0002001c1d480ad00122b24506806114aa015456a8013157d005600c8003000a002c22c83ad00f60f040108519004a2bd42a28061156210243ba400b80362ae2000c001004e28b4000801b146200540054027953a02bc0014025815a27fa00dc003003a02bc00d8027000a2a740168a968037000c00e80050a46012c54e84ab004a053c0898b5f10e2006c38a8a34804b001400e8a55154e0c240124027800600741d48aac80470fbc2d88022800f20d40034005804e2aec00e8003000a0ea425580af13fe2ab454e84d906a20d245584027804e000a002c003152e007455d84ab0009009e056801d800228a2002c1f30009004e18e83bb006500161ba802880030004040808f016600140008013002b0f045b54009801e29d2002c001008a0012000c0030162020404780b90002002455887ff153900260ce80370002002454e8a97023200ec034801c801300dc0008015097e2b1c00487ff15c2181451284f50771005600a800100762a740158aba802b06e400a401d8dde2ac200ac0370232010c000880d0196188430f83ef0c8e1a54078834d002a03ac09781670071000601f800106e62ab2000c001003a2b645618adb1096111c56a401d804e29ec5334001811e007423e8001007a29ec556403d804e29741b98a6480030ef40098001007a29ec561403d804e0192009cab913fe00dc0098092806f299c013c0411576000c01e835f077e00dc040808f00922bd425585450cc202cc55c810b144a08bc20c84e5004e2a1a024c03d15ce000a020c003033a00f65588041155a0eec18e83a7009e000c029855300922ae43f38a8706fa2a5c02a803715760f4c310861b0c0e2bf401e870480a7000c1be8a97009e01540198a9c80830eec027808f02360d4402082031539013e4ff8ab1009e194c54e87ff1559013e0588002809b0514255873280930e741b589f4801f0dac0074045811e02045994029874221f42a784d10fa9003e1cf83c107fa1e34418800f0052014a020c0370e06081c3138785047e0504041403f8ca6001a01ec14f02ce1c2c2ff806d03c500b62a486b68057059c0bf865b10a9009e001839f004e14640338729028a16d4553402780fe106a012c5490121008e25f852910b1005e114803e8027053c39781128023129c14e400380062ad2005c003144500260018ab2800f000c56b400593f6000e0048007000600140088a4b155a002c02d854d0fba16cc5a583b50119001e0038005149500260028003153a0294525400796ae000a002c0030012011404780070046085426881d906ee083c016807b100a07cc0a68769032e009400986fb02de045c445802b132e2cfc59781150a42009c28984e9109600145a58429002d00b61e58023042a023c05c402380122a740118002804f165421d842f00f1008e00381d303d213442a886cd150605bc00384d10ed2000c0a6804506ee0d9a00ec0810171002600485450006002c02e83cb000e00443ee803c8013002454b8003001601741c387dd169500261e58007002200242a2801d0079002600e80091452000c02083b7000e23f455c8a9d154e080c0114009803a001c1e58011012d001e55d800300120f2c39b8a4b0016001c00480030076017403785b28013004455640078092009c016801d0a8e28a452a8aa71572002410183c5000e2a1c25086dd0a36006e1d6801a804f009c54e402d805a01265148003013e292a016c0270a8e00445568a9d0d6e2a5a00dc45f0035009e00180ab14510076001884b0015006e0a18476800f2bf432b80071155004632980038006004200bc0171301000e0018019906a2ab200bc6bd13290046026800393fe00441e58003042a039a008c9ff00160044001821500d500461aa801d0036004400c86950d5e005c2a2891c802f052c0fa85c50a76005c09f401d86aa004400e8027009620140f98a35025e051c00d8aa714ce2ae454383b50536114c02c83ce804f000c1aa801b154e2d2c54b81bf00e900762a68002802f017c1e3807d009e0f9c02440118e5a000a002c34b09e60d1a001ca9d000a02840028003002e004403e801c802f000c55d829f145100160018099000a00461e58329012d001600180050132004400b81eb03ce0d540164017875a0c6c5248a47076a005c0258a55104628d40458a3e802f29241aa8a3b0cba1a543578b70802302640028003002e07bc1aa80270022) (q (ReplayFast.packedGroup 3 0x12ac00385b10b6a2a9c55c8025154a021428e8a8714ce008c558800d0002004c278801a800f0014005880d0c42127400389008017002c55640078a8a0092002c009000e28a2001c0030016001455640178012001c00f4015802a000a004c0090005004e00c801702da0072003c0130042001a012c00f15e900161188004804704c433a88e0803f018c00f4001818e0002008c01100e1006600c82668043000400c8086803f006405e401d813a0002007c3c30001003602f800080170064000804713fe002c0518a7b142e00c450e801d096e0df42678a1b144e06fc0c8400b801e0064079802f003a12dc00f85450016) (ReplayFast.packedGroup 0 0x15002e002455d80050016003c001839f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18802 : (runProg 6 (evenMask 217) (s18802,get4 s18802 0) p18802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h55 h72 h80 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6341 u16 16) u55 55) u80 80) u119 119)
  have u89 := (R (R (R (R Z6342 u16 16) u55 55) u80 80) u119 119)
  have u59 := (R (R (R (R Z6343 u16 16) u55 55) u80 80) u119 119)
  have u123 := (R (R (R (R Z6344 u16 16) u55 55) u80 80) u119 119)
  have u64 := (R (R (R (R (R Z7488 u16 16) u55 55) u80 80) u119 119) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4396,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z6797,Z1148,Z1148⟩,(R u110 (R u108 Z2156 108) 110),Z3319⟩,⟨⟨Z247,Z4560,Z247,Z247⟩,⟨(R u27 Z1402 27),(R (R Z7299 u16 16) u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2389,Z3595⟩,⟨⟨(R u91 Z544 91),Z4694,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1596 91),(R u116 Z2687 116),Z3864⟩,⟨⟨(R Z908 u22 22),(R Z5424 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u101 Z1890 101),(R u121 Z2975 121),Z4212⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4438,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z6937 u16 16) u80 80),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u108 Z2252 108),Z3378⟩,⟨⟨(R u72 Z382 72),Z4596,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7435 u16 16) u80 80),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2435,Z3658⟩,⟨⟨(R Z643 u5 5),Z4726,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2734 101),Z4088⟩,⟨⟨(R u27 Z941 27),(R Z5473 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1934 101),(R u121 Z3132 121),(R Z4254 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4476,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1247 72),(R (R Z7072 u16 16) u80 80),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u108 Z2268 108),Z3460⟩,⟨⟨(R u1 Z411 1),Z4628,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1527,(R (R Z7537 u55 55) u119 119),Z1527,Z1527⟩,Z2561,Z3718⟩,⟨⟨(R u110 Z704 110),(R Z5093 u22 22),(R u110 Z704 110),(R u110 Z704 110)⟩,Z1787,Z2804,Z4126⟩,⟨⟨Z1003,Z5594,Z1003,Z1003⟩,(R u101 Z1986 101),Z3202,Z4306⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4526,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7194 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u101 Z2313 101),Z3546⟩,⟨⟨Z497,Z4662,Z497,Z497⟩,⟨Z1547,(R (R Z7794 u55 55) u119 119),Z1547,Z1547⟩,(R (R Z2618 u52 52) u59 59),Z3813⟩,⟨⟨(R Z775 u80 80),Z5180,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u116 Z1850 116),(R u121 Z2939 121),Z4164⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5850,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R u57 Z2067 57),(R u64 Z3270 64),(R Z4344 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1160 21),(R (R Z6837 u55 55) u119 119),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u110 Z2162 110),Z3331⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4572,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1422 91),(R (R Z7341 u55 55) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2415,Z3614⟩,⟨⟨Z565,Z4702,Z565,Z565⟩,(R u64 Z1621 64),(R u116 Z2692 116),Z3879⟩,⟨⟨Z918,(R Z5443 u22 22),Z918,Z918⟩,(R u101 Z1894 101),(R u121 Z2979 121),Z4222⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4448,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u72 Z1235 72),(R (R (R (R Z6944 u16 16) u55 55) u80 80) u119 119),(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u108 Z2256 108),Z3385⟩,⟨⟨(R u72 Z389 72),Z4604,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7448 u16 16) u80 80),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u108 Z2466 108),Z3668⟩,⟨⟨Z668,Z5020,Z668,Z668⟩,Z1712,(R (R Z2778 u22 22) u38 38),Z4098⟩,⟨⟨(R u91 Z967 91),(R Z5485 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1938 101),(R u121 Z3142 121),Z4272⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1328 u25 25),(R (R Z7079 u16 16) u80 80),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u108 Z2273 108),Z3496⟩,⟨⟨(R u65 Z450 65),Z4638,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1534,(R (R Z7695 u55 55) u119 119),Z1534,Z1534⟩,(R u116 Z2571 116),Z3724⟩,⟨⟨(R u110 Z716 110),(R Z5101 u22 22),(R u110 Z716 110),(R u110 Z716 110)⟩,Z1814,(R u64 Z2874 64),Z4136⟩,⟨⟨(R Z1013 u52 52),Z5735,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u101 Z1999 101),Z3211,(R Z4314 u22 22)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4534,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1387 91),Z7204,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u110 Z2367 110),Z3568⟩,⟨⟨Z506,Z4670,Z506,Z506⟩,(R u27 Z1554 27),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5218 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u116 Z1854 116),(R u57 Z2947 57),Z4174⟩,⟨⟨Z1134,(R (R Z6716 u16 16) u80 80),Z1134,Z1134⟩,(R u121 Z2100 121),(R u64 Z3274 64),(R Z4356 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4420,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z6854 u55 55) u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R (R Z2193 u44 44) u59 59),Z3341⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4580,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1426 91),(R (R Z7401 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2427,Z3632⟩,⟨⟨(R Z589 u44 44),Z4710,(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1654 u128 128),(R u116 Z2696 116),(R Z4062 u22 22)⟩,⟨⟨Z929,(R Z5452 u22 22),Z929,Z929⟩,(R u101 Z1898 101),Z3052,Z4232⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z1239 72),(R (R Z7029 u55 55) u119 119),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u108 Z2260 108),Z3433⟩,⟨⟨(R u72 Z398 72),Z4612,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1504,(R (R (R (R Z7459 u16 16) u55 55) u80 80) u119 119),Z1504,Z1504⟩,(R u121 Z2516 121),Z3692⟩,⟨⟨Z676,Z5069,Z676,Z676⟩,(R Z1735 u38 38),Z2792,Z4108⟩,⟨⟨(R u91 Z977 91),(R Z5503 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,Z1958,Z3158,Z4282⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4510,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1350,(R (R Z7126 u55 55) u119 119),Z1350,Z1350⟩,(R u37 Z2290 37),Z3512⟩,⟨⟨Z463,Z4646,Z463,Z463⟩,⟨Z1539,(R (R Z7730 u55 55) u119 119),Z1539,Z1539⟩,(R u116 Z2580 116),Z3776⟩,⟨⟨Z739,Z5161,Z739,Z739⟩,Z1822,(R u116 Z2898 116),Z4146⟩,⟨⟨(R u116 Z1022 116),Z5751,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R (R Z2035 u8 8) u38 38),(R (R (R Z3259 u119 119) u123 123) u128 128),(R Z4326 u22 22)⟩⟩,⟨⟨⟨Z175,Z4542,Z175,Z175⟩,⟨Z1394,Z7243,Z1394,Z1394⟩,(R u110 Z2376 110),Z3574⟩,⟨⟨Z510,Z4678,Z510,Z510⟩,(R u27 Z1566 27),(R u116 Z2678 116),Z3841⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5276,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z2951 57),Z4182⟩,⟨⟨Z1138,Z6755,Z1138,Z1138⟩,(R (R Z2138 u44 44) u46 46),(R u64 Z3278 64),(R Z4364 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1208,(R (R Z6917 u16 16) u80 80),Z1208,Z1208⟩,(R u108 Z2198 108),Z3359⟩,⟨⟨(R u72 Z331 72),Z4588,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1447,(R (R Z7424 u16 16) u80 80),Z1447,Z1447⟩,Z2431,Z3641⟩,⟨⟨(R u108 Z606 108),Z4718,(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R Z1658 u80 80) u128 128),Z2700,Z4078⟩,⟨⟨Z933,(R Z5466 u22 22),Z933,Z933⟩,(R u101 Z1903 101),Z3105,Z4244⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z1243 72),(R (R Z7066 u55 55) u119 119),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u108 Z2264 108),Z3441⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4620,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1512,(R (R (R (R Z7481 u16 16) u55 55) u80 80) u119 119),Z1512,Z1512⟩,Z2547,Z3708⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5088 u22 22),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1761,Z2800,Z4116⟩,⟨⟨Z989,(R Z5507 u22 22),Z989,Z989⟩,(R u37 Z1969 37),(R u110 Z3192 110),Z4298⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4518,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1356 u89 89),(R (R Z7188 u16 16) u80 80),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u110 (R u101 Z2304 101) 110),Z3519⟩,⟨⟨Z478,Z4654,Z478,Z478⟩,⟨Z1543,(R (R Z7761 u55 55) u119 119),Z1543,Z1543⟩,Z2586,Z3791⟩,⟨⟨(R Z771 u80 80),Z5169,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1844 u44 44) u52 52),(R u57 Z2917 57),Z4154⟩,⟨⟨(R u116 Z1031 116),Z5773,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u72 Z2055 72),(R u64 Z3266 64),(R Z4334 u22 22)⟩⟩,⟨⟨⟨Z191,Z4550,Z191,Z191⟩,⟨(R u27 Z1398 27),(R (R Z7270 u55 55) u119 119),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u110 Z2380 110),Z3579⟩,⟨⟨(R u27 Z520 27),Z4686,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u91 Z1585 91),(R u116 Z2683 116),Z3860⟩,⟨⟨Z898,(R Z5324 u22 22),Z898,Z898⟩,(R u37 Z1879 37),(R u57 Z2955 57),Z4190⟩,⟨⟨(R Z1143 u85 85),(R (R Z6784 u16 16) u80 80),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u110 (R u108 Z2144 108) 110),(R u64 Z3282 64),Z4378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4404,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1151 21),(R (R Z6804 u55 55) u119 119),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2157 108),Z3321⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4562,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1403 27),(R (R Z7302 u16 16) u80 80),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2392,Z3596⟩,⟨⟨(R u91 Z554 91),Z4696,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1597 91),(R u116 Z2688 116),Z3866⟩,⟨⟨(R Z909 u22 22),(R Z5429 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,(R u101 Z1891 101),(R u121 Z2976 121),Z4214⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4442,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1231,(R (R Z6938 u16 16) u80 80),Z1231,Z1231⟩,(R u108 Z2253 108),Z3380⟩,⟨⟨(R u72 Z383 72),Z4598,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7439 u16 16) u80 80),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u64 Z2443 64),Z3661⟩,⟨⟨(R Z644 u5 5),Z4728,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2753,Z4090⟩,⟨⟨(R u27 Z945 27),(R Z5478 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1935 101),(R u121 Z3136 121),(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4486,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1249,(R (R Z7073 u16 16) u80 80),Z1249,Z1249⟩,(R u108 Z2269 108),Z3463⟩,⟨⟨(R u1 Z417 1),Z4630,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1528,(R (R Z7650 u55 55) u119 119),Z1528,Z1528⟩,(R Z2563 u52 52),Z3719⟩,⟨⟨(R u110 Z706 110),(R Z5098 u22 22),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1788,Z2805,Z4128⟩,⟨⟨Z1006,Z5616,Z1006,Z1006⟩,(R u101 Z1988 101),(R u110 Z3203 110),Z4308⟩⟩,⟨⟨⟨Z141,Z4528,Z141,Z141⟩,⟨(R u91 Z1379 91),(R (R Z7197 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2317 101),Z3550⟩,⟨⟨Z499,Z4664,Z499,Z499⟩,⟨Z1549,(R (R Z7810 u55 55) u119 119),Z1549,Z1549⟩,(R (R (R Z2619 u52 52) u55 55) u59 59),Z3816⟩,⟨⟨Z830,Z5191,Z830,Z830⟩,Z1851,(R u121 Z2940 121),Z4166⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5851,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R u57 Z2070 57),(R u64 Z3271 64),(R Z4346 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1162 21),Z6843,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2170,Z3335⟩,⟨⟨(R u72 Z287 72),Z4574,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1423 91),Z7348,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2418,Z3615⟩,⟨⟨Z579,Z4704,Z579,Z579⟩,(R Z1627 u16 16),(R u116 Z2693 116),Z3881⟩,⟨⟨Z920,(R Z5445 u22 22),Z920,Z920⟩,(R u101 Z1895 101),(R u121 Z2980 121),Z4224⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4450,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1236,Z6948,Z1236,Z1236⟩,(R u108 Z2257 108),Z3390⟩,⟨⟨(R u72 Z391 72),Z4606,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1500,(R (R Z7450 u16 16) u80 80),Z1500,Z1500⟩,(R u110 (R u108 Z2472 108) 110),Z3689⟩,⟨⟨Z669,Z5063,Z669,Z669⟩,Z1726,(R (R Z2779 u22 22) u38 38),Z4100⟩,⟨⟨(R u91 Z970 91),(R Z5486 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u110 (R u101 Z1939 101) 110),(R u121 Z3143 121),Z4276⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4502,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1329 u25 25),(R (R (R (R Z7080 u16 16) u55 55) u80 80) u119 119),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u108 Z2274 108),Z3508⟩,⟨⟨(R Z455 u89 89),Z4640,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1535,(R (R Z7703 u55 55) u119 119),Z1535,Z1535⟩,Z2574,Z3756⟩,⟨⟨(R u110 Z717 110),Z5148,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1817,Z2875,Z4138⟩,⟨⟨(R Z1014 u52 52),Z5736,(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2011,(R u64 Z3221 64),(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4536,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1388 91),Z7228,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u110 Z2368 110),Z3569⟩,⟨⟨Z507,Z4672,Z507,Z507⟩,(R u27 Z1558 27),(R u116 Z2674 116),Z3835⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5219 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u108 Z1855 108),(R u57 Z2948 57),Z4176⟩,⟨⟨Z1135,(R (R Z6733 u16 16) u80 80),Z1135,Z1135⟩,(R u121 Z2106 121),(R u64 Z3275 64),(R Z4358 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z6876 u55 55) u119 119),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R (R Z2194 u44 44) u59 59),Z3351⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4582,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),(R (R Z7406 u16 16) u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2428,Z3633⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4712,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R (R Z1655 u80 80) u128 128),(R u116 Z2697 116),(R Z4064 u22 22)⟩,⟨⟨Z930,(R Z5453 u22 22),Z930,Z930⟩,(R u101 Z1899 101),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4238⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4460,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1240,(R (R Z7038 u16 16) u80 80),Z1240,Z1240⟩,(R u108 Z2261 108),Z3434⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4614,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1506,(R (R Z7465 u16 16) u80 80),Z1506,Z1506⟩,(R u121 Z2529 121),Z3694⟩,⟨⟨Z679,Z5070,Z679,Z679⟩,(R Z1737 u38 38),Z2794,Z4110⟩,⟨⟨(R u91 Z979 91),(R Z5504 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1959 37),Z3167,Z4286⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1351,(R (R Z7170 u55 55) u119 119),Z1351,Z1351⟩,(R u37 Z2291 37),Z3514⟩,⟨⟨Z471,Z4648,Z471,Z471⟩,⟨Z1540,Z7736,Z1540,Z1540⟩,(R u116 Z2581 116),Z3784⟩,⟨⟨Z742,Z5162,Z742,Z742⟩,Z1825,(R u116 Z2904 116),Z4148⟩,⟨⟨Z1027,Z5752,Z1027,Z1027⟩,(R (R Z2037 u8 8) u38 38),(R (R Z3260 u123 123) u128 128),(R Z4328 u22 22)⟩⟩,⟨⟨⟨Z181,Z4544,Z181,Z181⟩,⟨(R u27 Z1395 27),Z7252,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u110 Z2377 110),Z3575⟩,⟨⟨Z511,Z4680,Z511,Z511⟩,(R u27 Z1570 27),(R u116 Z2679 116),Z3854⟩,⟨⟨Z883,(R Z5318 u22 22),Z883,Z883⟩,(R u116 Z1860 116),(R u57 Z2952 57),Z4184⟩,⟨⟨Z1140,(R (R Z6762 u55 55) u119 119),Z1140,Z1140⟩,(R (R Z2140 u44 44) u46 46),(R u64 Z3279 64),(R Z4366 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1219,(R (R Z6932 u16 16) u80 80),Z1219,Z1219⟩,(R u108 Z2201 108),Z3372⟩,⟨⟨(R u72 Z334 72),Z4590,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u21 Z1455 21),(R (R Z7431 u16 16) u80 80),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2432,Z3642⟩,⟨⟨(R Z612 u80 80),Z4720,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2708 37),Z4080⟩,⟨⟨Z934,(R Z5469 u22 22),Z934,Z934⟩,(R u101 Z1904 101),(R u57 Z3106 57),Z4248⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1244 72),(R (R Z7068 u16 16) u80 80),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u108 Z2265 108),Z3443⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4622,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1516,(R (R (R (R Z7486 u16 16) u55 55) u80 80) u119 119),Z1516,Z1516⟩,Z2548,Z3710⟩,⟨⟨(R (R Z697 u16 16) u46 46),(R Z5089 u22 22),(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,Z1763,Z2801,Z4118⟩,⟨⟨Z992,(R Z5508 u22 22),Z992,Z992⟩,(R u37 Z1971 37),Z3193,Z4300⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4520,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1357 u89 89),(R (R Z7191 u16 16) u80 80),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u110 (R u101 Z2307 101) 110),Z3521⟩,⟨⟨Z480,Z4656,Z480,Z480⟩,⟨Z1544,(R (R Z7766 u55 55) u119 119),Z1544,Z1544⟩,Z2592,Z3792⟩,⟨⟨(R Z772 u80 80),Z5171,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u108 Z1846 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4156⟩,⟨⟨(R u116 Z1034 116),Z5778,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u72 Z2056 72),(R u64 Z3267 64),(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4552,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1399 27),(R (R Z7296 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u110 Z2381 110),Z3589⟩,⟨⟨(R u27 Z522 27),Z4688,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1586 91),(R u116 Z2684 116),Z3861⟩,⟨⟨(R Z904 u22 22),(R Z5325 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u37 Z1880 37),(R u57 Z2956 57),(R Z4196 u22 22)⟩,⟨⟨(R Z1144 u85 85),(R (R Z6785 u16 16) u80 80),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u108 Z2145 108),(R u64 Z3283 64),Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4406,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1154,Z6819,Z1154,Z1154⟩,(R u110 Z2160 110),Z3322⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4564,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1404 27),(R (R Z7304 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2401,Z3603⟩,⟨⟨(R u91 Z555 91),Z4698,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1598 91),(R u116 Z2690 116),Z3868⟩,⟨⟨Z911,(R Z5431 u22 22),Z911,Z911⟩,(R u101 Z1892 101),(R u121 Z2977 121),Z4218⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4444,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1232,(R (R Z6941 u16 16) u80 80),Z1232,Z1232⟩,(R u108 Z2254 108),Z3382⟩,⟨⟨(R u72 Z385 72),Z4600,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1496 u89 89),(R (R Z7441 u16 16) u80 80),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u110 (R u108 Z2462 108) 110),Z3663⟩,⟨⟨Z665,Z4730,Z665,Z665⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2776 u22 22) u38 38),Z4094⟩,⟨⟨(R u27 Z954 27),(R Z5479 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u110 (R u101 Z1936 101) 110),(R u121 Z3137 121),Z4262⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R (R Z7074 u16 16) u80 80),Z1307,Z1307⟩,(R u108 Z2270 108),Z3491⟩,⟨⟨(R u65 Z437 65),Z4634,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,(R (R Z7658 u55 55) u119 119),Z1530,Z1530⟩,(R u116 Z2568 116),Z3721⟩,⟨⟨(R u110 Z707 110),(R Z5099 u22 22),(R u110 Z707 110),(R u110 Z707 110)⟩,Z1789,Z2859,(R Z4130 u22 22)⟩,⟨⟨(R Z1011 u52 52),Z5671,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1995 101),(R u110 Z3204 110),Z4310⟩⟩,⟨⟨⟨Z149,Z4530,Z149,Z149⟩,⟨(R u91 Z1380 91),(R (R Z7199 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2320 101),Z3563⟩,⟨⟨Z501,Z4666,Z501,Z501⟩,⟨Z1551,(R (R Z7815 u55 55) u119 119),Z1551,Z1551⟩,(R u116 Z2623 116),Z3817⟩,⟨⟨(R u1 Z833 1),(R Z5212 u22 22),(R u1 Z833 1),(R u1 Z833 1)⟩,(R u116 (R u108 Z1852 108) 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4168⟩,⟨⟨Z1132,Z5852,Z1132,Z1132⟩,(R u57 Z2083 57),(R u64 Z3272 64),(R Z4348 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4414,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z6846 u55 55) u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,Z2188,Z3337⟩,⟨⟨Z298,Z4576,Z298,Z298⟩,⟨(R u91 Z1424 91),(R (R Z7368 u55 55) u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2420,Z3616⟩,⟨⟨(R Z586 u16 16),Z4706,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1634,(R u116 Z2694 116),Z3885⟩,⟨⟨Z924,(R Z5450 u22 22),Z924,Z924⟩,(R u101 Z1896 101),(R u121 Z2981 121),Z4226⟩⟩,⟨⟨⟨Z35,Z4454,Z35,Z35⟩,⟨(R u72 Z1237 72),(R (R Z6980 u55 55) u119 119),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u108 Z2258 108),Z3415⟩,⟨⟨(R u72 Z392 72),Z4608,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1501,(R (R (R (R Z7451 u16 16) u55 55) u80 80) u119 119),Z1501,Z1501⟩,Z2488,Z3690⟩,⟨⟨Z670,Z5065,Z670,Z670⟩,Z1728,Z2781,Z4102⟩,⟨⟨(R u91 Z971 91),(R Z5490 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u110 (R u101 Z1940 101) 110),(R u121 Z3144 121),Z4278⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4504,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1330 u25 25),(R (R Z7093 u55 55) u119 119),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u108 Z2275 108),Z3509⟩,⟨⟨Z459,Z4642,Z459,Z459⟩,⟨Z1537,(R (R Z7710 u55 55) u119 119),Z1537,Z1537⟩,(R u116 Z2578 116),Z3763⟩,⟨⟨(R Z718 u80 80),Z5156,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1818,(R u64 Z2879 64),Z4140⟩,⟨⟨(R Z1015 u52 52),Z5737,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R (R Z2033 u8 8) u38 38),(R (R Z3237 u55 55) u59 59),(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4538,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1390 91),(R (R Z7236 u55 55) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u110 Z2371 110),Z3570⟩,⟨⟨Z508,Z4674,Z508,Z508⟩,(R u27 Z1559 27),(R u116 Z2675 116),Z3837⟩,⟨⟨(R u65 Z859 65),(R Z5220 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u116 Z1856 116),(R u57 Z2949 57),Z4178⟩,⟨⟨Z1136,(R (R Z6746 u55 55) u119 119),Z1136,Z1136⟩,Z2112,(R u64 Z3276 64),(R Z4360 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4426,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,(R (R Z6886 u16 16) u80 80),Z1201,Z1201⟩,(R (R Z2195 u44 44) u59 59),Z3352⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4584,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),(R (R Z7408 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2429,Z3635⟩,⟨⟨(R u108 Z595 108),Z4714,(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R Z1656 u80 80) u128 128),(R u116 Z2698 116),Z4070⟩,⟨⟨Z931,(R Z5457 u22 22),Z931,Z931⟩,(R u101 Z1901 101),(R u116 (R u108 Z3092 108) 116),Z4240⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u72 Z1241 72),Z7043,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u108 Z2262 108),Z3436⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4616,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1507,(R (R (R (R Z7466 u16 16) u55 55) u80 80) u119 119),Z1507,Z1507⟩,Z2537,Z3696⟩,⟨⟨Z688,Z5072,Z688,Z688⟩,Z1759,Z2795,Z4112⟩,⟨⟨(R u91 Z980 91),(R Z5505 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1960 37),(R u64 Z3173 64),Z4288⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4514,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1352,(R (R Z7173 u16 16) u80 80),Z1352,Z1352⟩,(R u37 Z2294 37),Z3515⟩,⟨⟨Z472,Z4650,Z472,Z472⟩,⟨Z1541,(R (R Z7739 u55 55) u119 119),Z1541,Z1541⟩,(R u116 Z2583 116),Z3786⟩,⟨⟨(R Z749 u16 16),Z5165,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1831,(R (R Z2909 u119 119) u128 128),Z4150⟩,⟨⟨(R u116 Z1028 116),Z5760,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u72 Z2053 72),(R (R (R Z3262 u119 119) u123 123) u128 128),(R Z4330 u22 22)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4546,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1396 27),(R (R Z7255 u55 55) u119 119),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u110 Z2378 110),Z3577⟩,⟨⟨Z512,Z4682,Z512,Z512⟩,(R u91 Z1580 91),(R u116 Z2680 116),Z3858⟩,⟨⟨Z887,(R Z5320 u22 22),Z887,Z887⟩,(R u116 (R u108 Z1861 108) 116),(R u57 Z2953 57),Z4186⟩,⟨⟨Z1141,(R (R Z6764 u16 16) u80 80),Z1141,Z1141⟩,(R Z2141 u44 44),(R u64 Z3280 64),(R Z4368 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6934 u16 16) u80 80),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R Z2222 u123 123),Z3373⟩,⟨⟨Z352,Z4592,Z352,Z352⟩,⟨(R Z1470 u25 25),(R (R (R (R Z7432 u16 16) u55 55) u80 80) u119 119),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2433,Z3644⟩,⟨⟨Z621,Z4722,Z621,Z621⟩,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z4082⟩,⟨⟨Z935,(R Z5471 u22 22),Z935,Z935⟩,(R u101 Z1932 101),(R u57 Z3112 57),Z4250⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1245,(R (R Z7070 u16 16) u80 80),Z1245,Z1245⟩,(R u108 Z2266 108),Z3446⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4624,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1519,(R (R Z7510 u55 55) u119 119),Z1519,Z1519⟩,Z2558,Z3713⟩,⟨⟨Z702,(R Z5090 u22 22),Z702,Z702⟩,Z1765,Z2802,Z4120⟩,⟨⟨Z995,Z5538,Z995,Z995⟩,(R u37 Z1973 37),(R u110 Z3194 110),Z4302⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4522,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1358 u89 89),(R (R Z7192 u16 16) u80 80),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u110 (R u101 Z2310 101) 110),Z3524⟩,⟨⟨Z484,Z4658,Z484,Z484⟩,⟨Z1545,(R (R Z7774 u55 55) u119 119),Z1545,Z1545⟩,Z2594,Z3810⟩,⟨⟨(R Z773 u80 80),Z5175,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u116 Z1847 116),(R u121 Z2931 121),Z4158⟩,⟨⟨Z1036,Z5782,Z1036,Z1036⟩,(R u72 Z2057 72),(R u64 Z3268 64),(R Z4338 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4554,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1400 27),(R (R Z7297 u16 16) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2382,Z3591⟩,⟨⟨(R u27 Z531 27),Z4690,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1591 91),(R u116 Z2685 116),Z3862⟩,⟨⟨(R Z905 u22 22),(R Z5326 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2973 121),Z4202⟩,⟨⟨(R Z1145 u85 85),(R (R Z6790 u16 16) u80 80),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u110 (R u108 Z2154 108) 110),(R u64 Z3284 64),Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4408,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1156,Z6826,Z1156,Z1156⟩,(R u110 Z2161 110),Z3326⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4568,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7305 u16 16) u55 55) u80 80) u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2414,Z3613⟩,⟨⟨(R u91 Z557 91),Z4700,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1606,(R u116 Z2691 116),Z3875⟩,⟨⟨Z914,(R Z5432 u22 22),Z914,Z914⟩,(R u101 Z1893 101),(R u121 Z2978 121),Z4220⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1234,(R (R Z6943 u16 16) u80 80),Z1234,Z1234⟩,(R u108 Z2255 108),Z3384⟩,⟨⟨(R u72 Z386 72),Z4602,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R (R (R Z7442 u16 16) u55 55) u80 80) u119 119),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u110 Z2463 110),Z3666⟩,⟨⟨Z666,Z4732,Z666,Z666⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2777 u22 22) u38 38),Z4096⟩,⟨⟨(R u91 Z964 91),(R Z5480 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1937 101),(R u121 Z3138 121),Z4270⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4498,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1324,(R (R Z7077 u16 16) u80 80),Z1324,Z1324⟩,(R u108 Z2271 108),Z3495⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1531,(R (R Z7685 u55 55) u119 119),Z1531,Z1531⟩,(R u116 Z2570 116),Z3722⟩,⟨⟨(R u110 Z715 110),(R Z5100 u22 22),(R u110 Z715 110),(R u110 Z715 110)⟩,Z1813,(R u64 Z2873 64),Z4134⟩,⟨⟨(R Z1012 u52 52),Z5713,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u101 Z1997 101),(R Z3206 u128 128),Z4312⟩⟩,⟨⟨⟨Z161,Z4532,Z161,Z161⟩,⟨(R u91 Z1381 91),(R (R (R (R Z7200 u16 16) u55 55) u80 80) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2322 101),Z3564⟩,⟨⟨Z504,Z4668,Z504,Z504⟩,⟨Z1553,(R (R Z7846 u55 55) u119 119),Z1553,Z1553⟩,(R u116 Z2624 116),Z3823⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5213 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u108 Z1853 108),Z2946,Z4172⟩,⟨⟨Z1133,Z5872,Z1133,Z1133⟩,(R u121 Z2093 121),(R u64 Z3273 64),(R Z4354 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6851,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R (R Z2191 u44 44) u59 59),Z3339⟩,⟨⟨Z300,Z4578,Z300,Z300⟩,⟨(R u91 Z1425 91),(R (R Z7400 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2424,Z3620⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4708,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1643,(R u116 Z2695 116),(R Z3915 u22 22)⟩,⟨⟨Z927,(R Z5451 u22 22),Z927,Z927⟩,(R u101 Z1897 101),(R u121 Z2982 121),Z4228⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1238,(R (R Z7007 u55 55) u119 119),Z1238,Z1238⟩,(R u108 Z2259 108),Z3432⟩,⟨⟨(R u72 Z395 72),Z4610,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1503,(R (R Z7458 u16 16) u80 80),Z1503,Z1503⟩,(R u57 Z2490 57),Z3691⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,(R Z1734 u38 38),Z2790,Z4106⟩,⟨⟨(R u91 Z973 91),(R Z5501 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1941 101),Z3155,Z4280⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1331 u25 25),Z7119,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2276,Z3510⟩,⟨⟨Z462,Z4644,Z462,Z462⟩,⟨Z1538,(R (R Z7725 u55 55) u119 119),Z1538,Z1538⟩,(R u116 Z2579 116),Z3775⟩,⟨⟨Z724,Z5158,Z724,Z724⟩,Z1819,(R u116 Z2897 116),Z4144⟩,⟨⟨Z1018,Z5750,Z1018,Z1018⟩,(R (R Z2034 u8 8) u38 38),(R (R (R Z3258 u119 119) u123 123) u128 128),(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4540,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7239,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u110 Z2374 110),Z3572⟩,⟨⟨Z509,Z4676,Z509,Z509⟩,(R u27 Z1565 27),(R u116 Z2676 116),Z3840⟩,⟨⟨(R u65 Z866 65),(R Z5221 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1857,(R u57 Z2950 57),Z4180⟩,⟨⟨Z1137,(R (R Z6749 u16 16) u80 80),Z1137,Z1137⟩,Z2117,(R u64 Z3277 64),(R Z4362 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4428,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1206,(R (R Z6902 u16 16) u80 80),Z1206,Z1206⟩,(R u108 Z2197 108),Z3353⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4586,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),(R (R (R (R Z7409 u16 16) u55 55) u80 80) u119 119),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2430,Z3639⟩,⟨⟨(R u108 Z600 108),Z4716,(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R Z1657 u80 80) u128 128),(R u116 Z2699 116),Z4072⟩,⟨⟨Z932,(R Z5462 u22 22),Z932,Z932⟩,(R u101 Z1902 101),(R u116 (R u108 Z3098 108) 116),Z4242⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1242,(R (R Z7051 u55 55) u119 119),Z1242,Z1242⟩,(R u108 Z2263 108),Z3437⟩,⟨⟨(R u72 Z402 72),Z4618,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1510,(R (R Z7480 u16 16) u80 80),Z1510,Z1510⟩,Z2541,Z3707⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5073 u22 22),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1760,Z2797,Z4114⟩,⟨⟨(R u91 Z982 91),(R Z5506 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z1962 37),(R Z3183 u46 46),Z4292⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4516,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1355 u89 89),Z7178,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u37 Z2296 37),Z3517⟩,⟨⟨Z475,Z4652,Z475,Z475⟩,⟨Z1542,(R (R Z7746 u55 55) u119 119),Z1542,Z1542⟩,Z2585,Z3789⟩,⟨⟨Z765,Z5168,Z765,Z765⟩,(R (R Z1843 u44 44) u52 52),(R u57 Z2916 57),Z4152⟩,⟨⟨(R u116 Z1030 116),Z5767,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2054,(R u64 Z3265 64),(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4548,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1397 27),(R (R Z7263 u55 55) u119 119),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u110 Z2379 110),Z3578⟩,⟨⟨(R u27 Z518 27),Z4684,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1584 91),(R u116 Z2682 116),Z3859⟩,⟨⟨Z897,(R Z5323 u22 22),Z897,Z897⟩,(R u116 (R u108 Z1864 108) 116),(R u57 Z2954 57),Z4188⟩,⟨⟨(R Z1142 u85 85),(R (R Z6779 u16 16) u80 80),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R Z2142 u46 46),(R u64 Z3281 64),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z6936 u16 16) u80 80),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u108 Z2250 108),Z3375⟩,⟨⟨(R u72 Z380 72),Z4594,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1483,(R (R Z7434 u16 16) u80 80),Z1483,Z1483⟩,Z2434,Z3645⟩,⟨⟨(R Z640 u5 5),Z4724,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z4084⟩,⟨⟨Z936,(R Z5472 u22 22),Z936,Z936⟩,(R u110 (R u101 Z1933 101) 110),(R u57 Z3118 57),Z4252⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u72 Z1246 72),(R (R Z7071 u16 16) u80 80),(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u108 Z2267 108),Z3456⟩,⟨⟨Z406,Z4626,Z406,Z406⟩,⟨(R Z1526 u22 22),(R (R Z7529 u55 55) u119 119),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2560,Z3716⟩,⟨⟨Z703,(R Z5091 u22 22),Z703,Z703⟩,Z1773,Z2803,Z4122⟩,⟨⟨Z1001,Z5550,Z1001,Z1001⟩,(R u101 Z1985 101),(R u110 Z3201 110),Z4304⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1374 27),(R (R Z7193 u16 16) u80 80),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u110 (R u101 Z2311 101) 110),Z3545⟩,⟨⟨Z488,Z4660,Z488,Z488⟩,⟨Z1546,(R (R Z7789 u55 55) u119 119),Z1546,Z1546⟩,(R (R (R Z2616 u52 52) u55 55) u59 59),Z3811⟩,⟨⟨(R Z774 u80 80),Z5177,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u108 Z1849 108),(R u121 Z2932 121),Z4162⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5788,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,Z2058,(R u64 Z3269 64),(R Z4342 u22 22)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4556,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1401 27),(R (R Z7298 u16 16) u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2388,Z3593⟩,⟨⟨(R u91 Z541 91),Z4692,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1592 91),(R u116 Z2686 116),Z3863⟩,⟨⟨(R Z906 u22 22),Z5381,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u101 Z1889 101),(R u121 Z2974 121),Z4210⟩,⟨⟨(R Z1146 u85 85),(R (R (R (R Z6791 u16 16) u55 55) u80 80) u119 119),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u110 (R u108 Z2155 108) 110),Z3317,Z4394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18802 ok18802)
