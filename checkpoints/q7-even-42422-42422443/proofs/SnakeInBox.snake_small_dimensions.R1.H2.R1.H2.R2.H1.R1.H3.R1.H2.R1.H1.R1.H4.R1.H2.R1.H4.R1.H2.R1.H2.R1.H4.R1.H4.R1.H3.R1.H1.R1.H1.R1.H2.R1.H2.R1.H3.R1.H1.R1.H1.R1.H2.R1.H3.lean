import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24162 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 139648178307096) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989263) (lf 16577429564) (lf 6375989263) (lf 6375989263)) (lf 16980549845)) (node (node (lf 46731190542357) (lf 1008898684836642856) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 84671790792716) (lf 16711950489) (lf 16711950489)) (lf 70926889590897)) (node (node (lf 8043618171440365453450) (lf 1026919680415924276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 9371909845535072895004) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676963) (lf 8707800032884510294036) (lf 15906676963) (lf 15906676963)) (lf 3309885)) (node (node (lf 53328528777241) (lf 1080980471888609364) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194305118384) (lf 936847138179645452) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114734827) (lf 129756331606096) (lf 17114734827) (lf 17114734827)) (lf 10470121500))) (node (node (node (lf 303117) (lf 963877533110681628) (lf 303117) (lf 303117)) (node (lf 130304812884133) (lf 92369580261406) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353741) (lf 14899634270) (lf 132506252353741) (lf 132506252353741)) (lf 1693419988264583224)) (node (node (lf 5838675991) (lf 102266125246522) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 123159530176596) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 103363488743436) (lf 14967070875) (lf 14967070875)) (lf 3195149)) (node (node (lf 103914654638235) (lf 1026927929907249210) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138605) (lf 954865387127341114) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892519) (lf 122056126218266) (lf 1892519) (lf 1892519)) (lf 3244369)) (node (node (lf 8265006124671624773784) (lf 1144031966183538774) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026937276964839618) (lf 16577052686) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 70926084186161) (lf 13422911560))) (node (node (node (lf 92369178402950) (lf 810734803673841694) (lf 92369178402950) (lf 92369178402950)) (node (lf 11745419407) (lf 123156577386536) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 8191020976244990836744) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 10330428900450345598984) (lf 136352529481848) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 139654083887216) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612319) (lf 90169483231246) (lf 140202699612319) (lf 140202699612319)) (lf 3277083)) (node (node (lf 52229017165851) (lf 1026926277485690944) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592303) (lf 9372026963314640552008) (lf 4362592303) (lf 4362592303)) (node (lf 15369576617) (lf 122056528871456) (lf 15369576617) (lf 15369576617)) (lf 3391845)) (node (node (lf 1026919682362613922) (lf 1117018065000661092) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1712329) (lf 846775146571595802) (lf 1712329) (lf 1712329)) (lf 811091) (lf 16912572540))) (node (node (node (lf 148439304486927) (lf 1134993976845107230) (lf 148439304486927) (lf 148439304486927)) (node (lf 132503030833321) (lf 98967723868206) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150857) (lf 103363220307976) (lf 14430150857) (lf 14430150857)) (lf 2089087)) (node (node (lf 12416458905) (lf 1080971124630487086) (lf 12416458905) (lf 12416458905)) (node (lf 12416524441) (lf 1008900885000749084) (lf 12416524441) (lf 12416524441)) (node (lf 123710025113761) (lf 87970862596116) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 122608365592731) (lf 1026930675532202056) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 806234502379896840) (lf 17114325151) (lf 17114325151)) (node (lf 1941613) (lf 114361021104176) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 26940786647049) (lf 1135043454868357240) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925339) (lf 882803944261713956) (lf 1925339) (lf 1925339)) (lf 2007157) (lf 864774700667502616)))) (node (node (node (node (lf 1204363) (lf 783712106397941788) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 95667980976156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1827023) (lf 13154803780) (lf 1827023) (lf 1827023)) (lf 16443416757)) (node (node (lf 99516071190675) (lf 1035920282600914984) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568007182266614972436) (lf 109964048269376) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117015867253227672) (lf 7231844329804901122060) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889525313)) (node (node (lf 18143888236557) (lf 1116991672963498036) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 9298167905236374257692) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 7231844337501482516506) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 10625756967207516225560) (lf 1144030862913814612) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 869298094524989600) (lf 16577036300) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 17114734767) (lf 15838740588) (lf 17114734767) (lf 17114734767)) (lf 11275427880))) (node (node (node (lf 565285) (lf 1026927927893983260) (lf 565285) (lf 565285)) (node (lf 1062952877965025444) (lf 102265185058846) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1080978823360118984) (lf 5460866824533992112136) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2056315)) (node (node (lf 10268893319) (lf 109964250415176) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 131955757547606) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 8707800028486463782924) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 88521223348365) (lf 1116994971498381370) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472877) (lf 1144030865128407124) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023721) (lf 7674584212968361459744) (lf 15504023721) (lf 15504023721)) (lf 3391829)) (node (node (lf 15235063971) (lf 1080987065200279648) (lf 15235063971) (lf 15235063971)) (node (lf 179227241136206) (lf 806232304161914900) (lf 179227241136206) (lf 179227241136206)) (lf 16175177937) (lf 14362435670))) (node (node (node (lf 109962438312073) (lf 878307491057238046) (lf 109962438312073) (lf 109962438312073)) (node (lf 35737416622121) (lf 11678351406) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287650685190164) (lf 6493974564656153624584) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 68727732019261)) (node (node (lf 10268893333) (lf 810743599766863918) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 9297861658262689251352) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 8707745986390446866446) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178785)) (node (node (lf 88521357615255) (lf 1080969473014235200) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 9298276029010826690656) (lf 8523341883) (lf 8523341883)) (node (lf 16711753897) (lf 7231970443788607258660) (lf 16711753897) (lf 16711753897)) (lf 3457383)) (node (node (lf 3154452519) (lf 1080990367493259366) (lf 3154452519) (lf 3154452519)) (node (lf 181426532859982) (lf 12013748250) (lf 181426532859982) (lf 181426532859982)) (lf 2007267) (lf 702645114081869848))) (node (node (node (lf 927828394254614662) (lf 107213927809064) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8855301943827497320616) (lf 131953073193006) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950551) (lf 936823497874341896) (lf 16711950551) (lf 16711950551)) (lf 17114587327)) (node (node (lf 32437673631771) (lf 1144021519413788718) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 8264979100320919928860) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 90169885884436) (lf 15504023779) (lf 15504023779)) (lf 3473717)) (node (node (lf 8191075032088930599054) (lf 1080973874818842696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862567473) (lf 9127223304) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127639725) (lf 107764756545596) (lf 139104127639725) (lf 139104127639725)) (lf 3506553)) (node (node (lf 97318121824421) (lf 1144052853146370172) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432133) (lf 12013830180) (lf 14027432133) (lf 14027432133)) (lf 8121131061) (lf 963853892469833752)))) (node (node (node (node (lf 1597587) (lf 837755301926486044) (lf 1597587) (lf 1597587)) (node (lf 19999309882) (lf 116558702215196) (lf 19999309882) (lf 19999309882)) (node (lf 62128917192777) (lf 1062957276212330564) (lf 62128917192777) (lf 62128917192777)) (lf 974935)) (node (node (lf 117110136316053) (lf 1116999921246863400) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 136352327729216) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 6493992581253686394892) (lf 1794139) (lf 1794139)) (lf 70926620958785)) (node (node (lf 33537051025421) (lf 1144021519816441908) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 9150666010240467468316) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443547813) (lf 7231862351899992031258) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 106113677910169) (lf 1026938375871692886) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 806232303759261710) (lf 1613893) (lf 1613893)) (lf 1144046262452797646) (lf 11678081070))) (node (node (node (lf 10134610055) (lf 1116978478823964700) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 136350046027806) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 76974940848136) (lf 1728595) (lf 1728595)) (lf 8523833403)) (node (node (lf 10671546503) (lf 123156846174304) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 125359358771296) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 9396289548) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 6936696433977169445004) (lf 900825487919087680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905971869) (lf 8855446067257749012544) (lf 139100905971869) (lf 139100905971869)) (node (lf 16711999689) (lf 96767761055776) (lf 16711999689) (lf 16711999689)) (lf 3424599)) (node (node (lf 99517413499043) (lf 1135030260728823904) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416009) (lf 9932529684) (lf 5436416009) (lf 5436416009)) (lf 16174948529) (lf 15301959780))) (node (node (node (lf 1155085) (lf 963857191004717086) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497448) (lf 14228488276) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295802005) (lf 8191075019440519381000) (lf 14295802005) (lf 14295802005)) (lf 139105067180221)) (node (node (lf 88520954912905) (lf 878307492130979886) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 129751902421006) (lf 1843297) (lf 1843297)) (lf 3375401)) (node (node (lf 88521357582479) (lf 1135012668542779456) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575599) (lf 630578718045208584) (lf 12953575599) (lf 12953575599)) (node (lf 1117019166727536808) (lf 122056797306916) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3309933)) (node (node (lf 15503532199) (lf 1144040758518464614) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 846775146974248992) (lf 1925325) (lf 1925325)) (lf 2023651) (lf 878294296514854936))) (node (node (node (lf 10134659219) (lf 878300894658461736) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863656) (lf 116560312827956) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711868569) (lf 999873892657643528) (lf 16711868569) (lf 16711868569)) (lf 70927023841377)) (node (node (lf 1270064576834273307) (lf 900818890849321012) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001528610971) (lf 8265006121918684200988) (lf 138001528610971) (lf 138001528610971)) (node (lf 1876069) (lf 7231970434992514236436) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 999897532694511624) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104127590573) (lf 114362363281476) (lf 139104127590573) (lf 139104127590573)) (lf 3375485)) (node (node (lf 11879653543) (lf 11543969816) (lf 11879653543) (lf 11879653543)) (node (lf 13758931085) (lf 882803945067020336) (lf 13758931085) (lf 13758931085)) (lf 7852564565) (lf 1035911486507892760)))) (node (node (node (node (lf 172041) (lf 900827138327379996) (lf 172041) (lf 172041)) (node (lf 103915728511117) (lf 131951865233436) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513271053890756686) (lf 13959618640) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023639)) (node (node (lf 954862087519248530) (lf 1144021519011135528) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002857885867424759956) (lf 131954818023496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586587) (lf 90169349013516) (lf 6107586587) (lf 6107586587)) (lf 3514795)) (node (node (lf 33537050976269) (lf 954870335869190202) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665325) (lf 9372062967922403770396) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074083391570215076) (lf 8191201130125690634266) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260747)) (node (node (lf 123708011454621) (lf 1117010368419266646) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167502018) (lf 936847138313863182) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144046262184165550) (lf 12483387450))) (node (node (node (lf 40134926082057) (lf 1144000076588236828) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 98967321215016) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 78074452492296) (lf 14698586323) (lf 14698586323)) (lf 16980598971)) (node (node (lf 1253401) (lf 126456924831846) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 139653010145376) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 84671925010446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490073)) (node (node (lf 846763051944411276) (lf 963875882702389312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401632412) (lf 9150666030031676768320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16175112393) (lf 107762877497376) (lf 16175112393) (lf 16175112393)) (lf 3375457)) (node (node (lf 125906229469349) (lf 1035953271707844708) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455598217) (lf 999897533499818004) (lf 114912455598217) (lf 114912455598217)) (lf 16174948529) (lf 16107266160))) (node (node (node (lf 112160656171146) (lf 1080950781316562974) (lf 112160656171146) (lf 112160656171146)) (node (lf 106114751783085) (lf 16107536496) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038163) (lf 7231916385199915925512) (lf 14967038163) (lf 14967038163)) (lf 139105000128700)) (node (node (lf 10268876937) (lf 1026927929101942830) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 9297870667660967264284) (lf 16711622837) (lf 16711622837)) (node (lf 70925010214945) (lf 84672327663636) (lf 70925010214945) (lf 70925010214945)) (lf 3195179)) (node (node (lf 122608365609119) (lf 954873085252239432) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 806225706286743560) (lf 12819325087) (lf 12819325087)) (node (lf 1941739) (lf 103365904662576) (lf 1941739) (lf 1941739)) (lf 3391859)) (node (node (lf 15503581351) (lf 1135039056821846128) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 1062947929088426016) (lf 1925327) (lf 1925327)) (lf 1859795) (lf 878297595049787416))) (node (node (node (lf 14161240211) (lf 900827139132686376) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 139650057355316) (lf 1482931) (lf 1482931)) (node (lf 16711852233) (lf 7231790286609372577804) (lf 16711852233) (lf 16711852233)) (lf 70927023808577)) (node (node (lf 120407194837147) (lf 963869285632622644) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126003273486450842) (lf 8412670146501176623132) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 59930162274341) (lf 8191237155624174780436) (lf 59930162274341) (lf 59930162274341)) (lf 3391803)) (node (node (lf 53328528793629) (lf 1008922877850550356) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557171361) (lf 738667312688955404) (lf 106115557171361) (lf 106115557171361)) (node (lf 8855504637150434525356) (lf 13154385988) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359103)) (node (node (lf 11879653541) (lf 123155503644696) (lf 11879653541) (lf 11879653541)) (node (lf 6376005711) (lf 11812134960) (lf 6376005711) (lf 6376005711)) (lf 16712114405) (lf 1116999920173121560))))) (node (node (node (node (node (lf 1204359) (lf 756690508633669660) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 86871887822876) (lf 12416589993) (lf 12416589993)) (node (lf 14966989007) (lf 1062952878165819452) (lf 14966989007) (lf 14966989007)) (lf 16980549813)) (node (node (lf 46732801155093) (lf 1008913530189774888) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711753881) (lf 8191048000041778364428) (lf 16711753881) (lf 16711753881)) (lf 70926889590881)) (node (node (lf 8043618172539877081226) (lf 1035935128759353396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 8412724189696705167388) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789637) (lf 122055723565076) (lf 15369789637) (lf 15369789637)) (lf 3350935)) (node (node (lf 53330676293661) (lf 1117009265149542484) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118368) (lf 9395658764) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 17114734823) (lf 13959692368) (lf 17114734823) (lf 17114734823)) (lf 13087506460))) (node (node (node (lf 565261) (lf 1008892087766876188) (lf 565261) (lf 565261)) (node (lf 130303739076749) (lf 11544018974) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 15839158380) (lf 132506252353737) (lf 132506252353737)) (lf 1693423836756623416)) (node (node (lf 5838725143) (lf 107214867365946) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 138552693194836) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 107761535320076) (lf 14698569883) (lf 14698569883)) (lf 3244301)) (node (node (lf 86322065875085) (lf 1035930178205564986) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557138589) (lf 1080969475228827712) (lf 106115557138589) (lf 106115557138589)) (node (lf 16175128805) (lf 129752707727386) (lf 16175128805) (lf 16175128805)) (lf 3293521)) (node (node (lf 1008911880453079192) (lf 1026943873429831776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6912925769) (lf 1062947927880466446) (lf 6912925769) (lf 6912925769)) (lf 62129722499121) (lf 13423370312))) (node (node (node (lf 109961364447366) (lf 878300893987373086) (lf 109961364447366) (lf 109961364447366)) (node (lf 12819226767) (lf 136350717116456) (lf 12819226767) (lf 12819226767)) (node (lf 1531287650685304900) (lf 5903651732698609958920) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16846119099)) (node (node (lf 10330428900450345582600) (lf 138550008963196) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825639449) (lf 138555109113976) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 96766553096206) (lf 140202699579551) (lf 140202699579551)) (lf 3490077)) (node (node (lf 52229017165839) (lf 1026927930309902400) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 9150666047623862812768) (lf 4362592287) (lf 4362592287)) (node (lf 16712081609) (lf 129753110380576) (lf 16712081609) (lf 16712081609)) (lf 3539301)) (node (node (lf 1026919682631049378) (lf 1135032463510175844) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027399305) (lf 882803943590625306) (lf 14027399305) (lf 14027399305)) (lf 111830139851395718072385586) (lf 16913031292))) (node (node (node (lf 148439304617999) (lf 1144001176099864606) (lf 148439304617999) (lf 148439304617999)) (node (lf 132504104607917) (lf 102266258800686) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868629) (lf 107761266884616) (lf 16711868629) (lf 16711868629)) (lf 115457138711704186634616894)) (node (node (lf 12416393353) (lf 1116988374428614702) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 1116987276057837596) (lf 16711622825) (lf 16711622825)) (node (lf 15101206689) (lf 6936714443421567451156) (lf 15101206689) (lf 15101206689)) (lf 3375413)) (node (node (lf 122606218043535) (lf 1026930679290298440) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 846775145363636232) (lf 1581121) (lf 1581121)) (node (lf 1639371844329750628) (lf 122057602613296) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3424633)) (node (node (lf 10920724719606218145828) (lf 1135043458626453624) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794187) (lf 936847139790258212) (lf 1794187) (lf 1794187)) (lf 8389599349) (lf 900827138058944536)))) (node (node (node (node (lf 1335435) (lf 878297595318222876) (lf 1335435) (lf 1335435)) (node (lf 19998916654) (lf 102265050841116) (lf 19998916654) (lf 19998916654)) (node (lf 14966972559) (lf 13154312260) (lf 14966972559) (lf 14966972559)) (lf 991351)) (node (node (lf 117108525670547) (lf 1035935127954047016) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 123158187999296) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117010369560772760) (lf 7674566187574735667212) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889394241)) (node (node (lf 33537319477275) (lf 1116999922052169780) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 9371954881531346681884) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 7674566195271317061658) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 10625756967207516209176) (lf 1144030866671910996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1614019) (lf 1112511163147206668) (lf 1614019) (lf 1614019)) (lf 17114685615) (lf 13087604776))) (node (node (node (lf 9597689991) (lf 1035913685531148316) (lf 9597689991) (lf 9597689991)) (node (lf 1062946280693858444) (lf 117658348077086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670284) (lf 6493884492663606050824) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523849851)) (node (node (lf 14429659287) (lf 116559776407636) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 136353804124246) (lf 1564851) (lf 1564851)) (node (lf 53332690034775) (lf 936825696897597452) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 103914654638229) (lf 1135009370007896122) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 1144050656337707128) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712081639) (lf 90170691190816) (lf 16712081639) (lf 16712081639)) (lf 3490133)) (node (node (lf 1017911383462019235) (lf 1080987068958376032) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 806234503185203220) (lf 1646665) (lf 1646665)) (lf 16175177905) (lf 14362894422))) (node (node (node (lf 1155211) (lf 900806796221415454) (lf 1155211) (lf 1155211)) (node (lf 62125695688745) (lf 12483657786) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916741) (lf 6936696422425988169736) (lf 14295916741) (lf 14295916741)) (lf 70926889492541)) (node (node (lf 88520954929289) (lf 878300895061114926) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120705081) (lf 9150666008041444212760) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 882783600880680974) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211553)) (node (node (lf 88521357615247) (lf 1080971125838446656) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228243487) (lf 9372063005305799114848) (lf 4228243487) (lf 4228243487)) (node (lf 1117024664420122824) (lf 103365099356196) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3539303)) (node (node (lf 6912548903) (lf 1117019164512288870) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 10335739930) (lf 1695949) (lf 1695949)) (lf 2007251) (lf 878287699444989976))) (node (node (node (lf 927837190347636870) (lf 783718703467708456) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026328744) (lf 136351119769646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101255833) (lf 122054918258696) (lf 15101255833) (lf 15101255833)) (lf 1148555360443547838)) (node (node (lf 50031738724379) (lf 837768496066019380) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124059) (lf 8412553052910864777244) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 8191093040436098662420) (lf 15369789603) (lf 15369789603)) (lf 3506485)) (node (node (lf 8191210140627843104918) (lf 1117002668079775816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862567457) (lf 12013600776) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104396091621) (lf 114361826410556) (lf 139104396091621) (lf 139104396091621)) (lf 3539321)) (node (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906513101) (lf 11006828580) (lf 15906513101) (lf 15906513101)) (lf 8389566565) (lf 1008913529116033048)))) (node (node (node (node (lf 1597603) (lf 878304192388087836) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 117658213859356) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716473473078771784) (lf 107764153057348) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2040055)) (node (node (lf 810733705035423890) (lf 1134999474403246120) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702859460773) (lf 138551351017536) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087635) (lf 6936714439023520940044) (lf 6376087635) (lf 6376087635)) (lf 70926084087873)) (node (node (lf 18143888187405) (lf 864793392365174842) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187757) (lf 9298239962830412316700) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369543845) (lf 90170288537626) (lf 15369543845) (lf 15369543845)) (lf 3227975)) (node (node (lf 123708011454623) (lf 1080981567642140758) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 806234502782550030) (lf 55531042054213) (lf 55531042054213)) (lf 1144046262452797614) (lf 13087653934))) (node (node (node (lf 11208351879) (lf 1116999920441557020) (lf 11208351879) (lf 11208351879)) (node (lf 3288719375) (lf 138549069316126) (lf 3288719375) (lf 3288719375)) (node (lf 5839167571) (lf 5460875831733246869512) (lf 5839167571) (lf 5839167571)) (lf 17114833147)) (node (node (lf 14429708439) (lf 123158389948512) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 131956428636256) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 7231790287708884205582) (lf 69825498701855) (lf 69825498701855)) (lf 3227925)) (node (node (lf 720662262378037388) (lf 900827140743299136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 139100905906333) (lf 9150593972437638709312) (lf 139100905906333) (lf 139100905906333)) (node (lf 16711999657) (lf 7231970441589584003104) (lf 16711999657) (lf 16711999657)) (lf 3490135)) (node (node (lf 125906229436579) (lf 1135030264486920288) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 12013699092) (lf 44535120437257) (lf 44535120437257)) (lf 16175177937) (lf 15302418532))) (node (node (node (lf 17985404941) (lf 1008913529518686238) (lf 17985404941) (lf 17985404941)) (node (lf 1369155863667154990) (lf 14362706006) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1098995421161226388) (lf 8707583853505326350344) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664527037)) (node (node (lf 101715631349909) (lf 900827139535339566) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 8264852999531353325596) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 5903651739295679725588) (lf 70925010329681) (lf 70925010329681)) (lf 3457321)) (node (node (lf 122606352326807) (lf 1135014321366990912) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 806221308240166920) (lf 12953575583) (lf 12953575583)) (node (lf 1117024664419893416) (lf 129753378816036) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3285391)) (node (node (lf 11745419427) (lf 1144040762276560998) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 882803943993278496) (lf 1679499) (lf 1679499)) (lf 2056419) (lf 94568201674776))) (node (node (node (lf 10403094675) (lf 837761898996252712) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 7231763265011608305676) (lf 15101239497) (lf 15101239497)) (lf 70927023841345)) (node (node (lf 1270064576834289691) (lf 900827139937992756) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 855787295844221082) (lf 8855301932278463594524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 59930162520133) (lf 103364025614356) (lf 59930162520133) (lf 59930162520133)) (lf 3424567)) (node (node (lf 1318945) (lf 1144024265844047944) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 1062947927477813256) (lf 106115691421857) (lf 106115691421857)) (node (lf 139104127393965) (lf 8707800059272789360708) (lf 139104127393965) (lf 139104127393965)) (lf 3391869)) (node (node (lf 11342766217) (lf 98966247473176) (lf 11342766217) (lf 11342766217)) (node (lf 15906480269) (lf 936847140595564592) (lf 15906480269) (lf 15906480269)) (lf 7852564533) (lf 1080947482781679640)))) (node (node (node (node (lf 303113) (lf 954848892238331932) (lf 303113) (lf 303113)) (node (lf 130304812916909) (lf 136349911810076) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271053890756680) (lf 16577593424) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2039929)) (node (node (lf 954862087519273109) (lf 107214062059566) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9002839869819446395028) (lf 136352864600136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8255135771) (lf 7674638245168773726220) (lf 8255135771) (lf 8255135771)) (lf 3547567)) (node (node (lf 10478020867438799962132) (lf 963872584167505978) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139100906021045) (lf 9372080982320913285148) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 107762474844186) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 123708011454617) (lf 1135024763170685014) (lf 123708011454617) (lf 123708011454617)) (node (lf 954875284611965122) (lf 9529876494) (lf 954875284611965122) (lf 954875284611965122)) (lf 1144042963649282222) (lf 13087752250))) (node (node (node (lf 92919001325703) (lf 756691608145297438) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015240155279) (lf 102265856147496) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (lf 17114816747)) (node (node (lf 18143619751945) (lf 131952939196528) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361316282518) (lf 131956831289446) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862875) (lf 7231844330904412749838) (lf 140202833862875) (lf 140202833862875)) (lf 3522841)) (node (node (lf 846764701413179532) (lf 963877535526600768) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9298010295745849426076) (lf 9372026958916594040896) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16175112361) (lf 8191237162221244547104) (lf 16175112361) (lf 16175112361)) (lf 3440993)) (node (node (lf 125906229502117) (lf 1080989264223535204) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 1062947928283119636) (lf 1646789) (lf 1646789)) (lf 958563) (lf 16107724912))) (node (node (node (lf 112161729912970) (lf 1080971123556745246) (lf 112161729912970) (lf 112161729912970)) (node (lf 106114751783081) (lf 16644407416) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 7674638242969750470664) (lf 14967038103) (lf 14967038103)) (lf 139105000063164)) (node (node (lf 12416393365) (lf 1035923581135798318) (lf 12416393365) (lf 12416393365)) (node (lf 12953526441) (lf 9371657643955939688476) (lf 12953526441) (lf 12953526441)) (node (lf 1585337444088922144) (lf 693635715065659412) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3260715)) (node (node (lf 87421577519247) (lf 963880284506996808) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 806229004821676040) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 7674728336952530599984) (lf 15906726115) (lf 15906726115)) (lf 3539315)) (node (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 1112518861070893088) (lf 1695883) (lf 1695883)) (lf 1859763) (lf 810731505138958360))) (node (node (node (lf 7748434236364146507923) (lf 954855489308098600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 105565599039546) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 81373255860236) (lf 16711852185) (lf 16711852185)) (lf 70927023743073)) (node (node (lf 6862900449933387776138) (lf 963877534721294388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 9150539909450900865052) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426180) (lf 882786899415564308) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440955)) (node (node (lf 35736342749209) (lf 1026937272601968724) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557105825) (lf 806241099718197260) (lf 106115557105825) (lf 106115557105825)) (node (lf 9298240007368015970476) (lf 999906878006476868) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3383707)) (node (node (lf 101716168319113) (lf 131951596797976) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465167) (lf 16577331248) (lf 5436465167) (lf 5436465167)) (lf 16712114389) (lf 1143997877564981272))))) (node (node (node (node (node (lf 1335431) (lf 94568470110236) (lf 1335431) (lf 1335431)) (node (lf 11879653513) (lf 92369446043676) (lf 11879653513) (lf 11879653513)) (node (lf 1712335) (lf 936856486645727300) (lf 1712335) (lf 1712335)) (lf 16443547861)) (node (node (lf 46732801187861) (lf 1026913083346157608) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 136351925076026) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253227720) (lf 6051252709085342334988) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889590849)) (node (node (lf 1286173) (lf 1080962875944468532) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8855446047466539712540) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 129752305074196) (lf 15369789605) (lf 15369789605)) (lf 3375425)) (node (node (lf 10625756950164884652056) (lf 1117009268907638868) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 869299194305052832) (lf 12013633548) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16175128751) (lf 129757271130206) (lf 16175128751) (lf 16175128751)) (lf 10604339230))) (node (node (node (lf 303125) (lf 1008913529384468508) (lf 303125) (lf 303125)) (node (lf 130304812884109) (lf 95668115193886) (lf 130304812884109) (lf 130304812884109)) (node (lf 8855446076609906966728) (lf 16577822828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2040053)) (node (node (lf 10268893331) (lf 105564660129856) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 139652204838996) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 8191237151226128269324) (lf 16846119067) (lf 16846119067)) (lf 3293453)) (node (node (lf 103914386186389) (lf 1080966174479351866) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472885) (lf 963886880033259604) (lf 139101174472885) (lf 139101174472885)) (node (lf 16711999717) (lf 10335813658) (lf 16711999717) (lf 16711999717)) (lf 3342673)) (node (node (lf 1008911880453062808) (lf 1035951068926492768) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 179226167328840) (lf 98415821193230) (lf 179226167328840) (lf 179226167328840)) (lf 70926083956785) (lf 14228217940))) (node (node (node (lf 109962438189190) (lf 837756401438113822) (lf 109962438189190) (lf 109962438189190)) (node (lf 855780697969049742) (lf 138549740404776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1531287650685304852) (lf 7674539163777948139528) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 9372081034554964132026)) (node (node (lf 88520954929301) (lf 139649520590974) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639541) (lf 139654620758136) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 103363622961166) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408159)) (node (node (lf 52228882915343) (lf 1035933476740448320) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 9298240000213807661152) (lf 4228341807) (lf 4228341807)) (node (lf 16712081577) (lf 10738466848) (lf 16712081577) (lf 16712081577)) (lf 3359079)) (node (node (lf 1026919682631073957) (lf 1144039659006836836) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027399305) (lf 882790197346467866) (lf 14027399305) (lf 14027399305)) (lf 2023669) (lf 17046790270))) (node (node (node (lf 1216014783430770703) (lf 1144021518340046878) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132504104607913) (lf 105564793733166) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150809) (lf 882780302345797640) (lf 14430150809) (lf 14430150809)) (lf 17114816735)) (node (node (lf 6789122479188201341064) (lf 1116999921649516590) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 1135001674567352348) (lf 16711622809) (lf 16711622809)) (node (lf 123709957996704) (lf 7231862348601457147924) (lf 123709957996704) (lf 123709957996704)) (lf 3391797)) (node (node (lf 122608365592719) (lf 1035937878545055816) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862583857) (lf 882803942382665736) (lf 70922862583857) (lf 70922862583857)) (node (lf 1639378441600868458) (lf 129754184122416) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3449251)) (node (node (lf 10920724715757726105608) (lf 1144050654123114616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925259) (lf 1112503468176310308) (lf 1925259) (lf 1925259)) (lf 8121131109) (lf 954846693215076376)))) (node (node (node (node (lf 1597579) (lf 810733704162213916) (lf 1597579) (lf 1597579)) (node (lf 19999309870) (lf 105563585773596) (lf 19999309870) (lf 19999309870)) (node (lf 1695887) (lf 16577495108) (lf 1695887) (lf 1695887)) (lf 1040503)) (node (node (lf 99516339658901) (lf 1080956278874701864) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 125357211287616) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867253129368) (lf 87970325725196) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926621089889)) (node (node (lf 15944730714125) (lf 1135006071473012788) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 9150611967044938924060) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676901) (lf 87971265249306) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 88521357631641) (lf 1008923973604081750) (lf 88521357631641) (lf 88521357631641)) (node (lf 1728707) (lf 98415686975500) (lf 1728707) (lf 1728707)) (lf 17114652847) (lf 1409163))) (node (node (node (lf 10134560903) (lf 1080949681804935196) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877965025420) (lf 123155906297886) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1080987069898670280) (lf 7231754255613330292744) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389615707)) (node (node (lf 10671546515) (lf 116561320181844) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 138552827412566) (lf 1466535) (lf 1466535)) (node (lf 53332690034719) (lf 122055186694156) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 103914654638221) (lf 1144016569262653498) (lf 103914654638221) (lf 103914654638221)) (node (lf 103915996946589) (lf 8855337980866691924032) (lf 103915996946589) (lf 103915996946589)) (node (lf 16175128777) (lf 8707601881097975398432) (lf 16175128777) (lf 16175128777)) (lf 3359063)) (node (node (lf 1351717) (lf 1117015862219309152) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 882803943187972116) (lf 5436416069) (lf 5436416069)) (lf 1974481) (lf 15033524320))) (node (node (node (lf 1171595) (lf 954849991749959710) (lf 1171595) (lf 1171595)) (node (lf 62126769446959) (lf 12886310976) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 7674566185375712411656) (lf 14295916693) (lf 14295916693)) (lf 14020102025499227619388)) (node (node (lf 10805780631) (lf 837765197531136046) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 9298239960631389061144) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 114358739402766) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3277089)) (node (node (lf 105014166282395) (lf 1116998270033264704) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 9372063014101892137072) (lf 8523341855) (lf 8523341855)) (node (lf 1117024664420122792) (lf 107763145932836) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3178861)) (node (node (lf 6912598055) (lf 1135033559263707238) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 806234503990509600) (lf 1679555) (lf 1679555)) (lf 2007219) (lf 711652313336627224))) (node (node (node (lf 927837191354310794) (lf 878297596123529256) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1080969475564880044) (lf 102266661453876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711868617) (lf 129751499767816) (lf 16711868617) (lf 16711868617)) (lf 70927023841401)) (node (node (lf 1270064574955225115) (lf 864790093830291508) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 7231916391796985692180) (lf 15504007331) (lf 15504007331)) (lf 3522869)) (node (node (lf 8191210140627843104910) (lf 1117002671837872200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862469153) (lf 9127780360) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507057823917) (lf 122058407919676) (lf 132507057823917) (lf 132507057823917)) (lf 3187075)) (node (node (lf 11342766245) (lf 85772107743256) (lf 11342766245) (lf 11342766245)) (node (lf 14027432077) (lf 16577232932) (lf 14027432077) (lf 14027432077)) (lf 8389566549) (lf 1026904287253135384)))) (node (node (node (node (lf 873787397950750854) (lf 864776899690758172) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 97318390243469) (lf 123155772080156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791076936) (lf 13959299123) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2089207)) (node (node (lf 954848893111279762) (lf 1135014319756378152) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 6936804533563976614036) (lf 139650862661696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8255168603) (lf 7231862344203410636812) (lf 8255168603) (lf 8255168603)) (lf 3416479)) (node (node (lf 33537319477269) (lf 878307492936286266) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187741) (lf 9372026939125384740892) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497435301) (lf 96767358402586) (lf 130307497435301) (lf 130307497435301)) (lf 3162443)) (node (node (lf 106113677893785) (lf 1080981571400237142) (lf 106113677893785) (lf 106113677893785)) (node (lf 1459221260487163973) (lf 846775145766289422) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 1080992568866095278) (lf 12080734260))) (node (node (node (lf 747680011046158471) (lf 1134992877333479452) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3154436111) (lf 139648580960286) (lf 3154436111) (lf 3154436111)) (node (lf 6107619411) (lf 5903597689503081414664) (lf 6107619411) (lf 6107619411)) (lf 16980599019)) (node (node (lf 14429642887) (lf 125355869429860) (lf 14429642887) (lf 14429642887)) (node (lf 2023615) (lf 136354475212896) (lf 2023615) (lf 2023615)) (node (lf 52232909938719) (lf 81373390077966) (lf 52232909938719) (lf 52232909938719)) (lf 3375385)) (node (node (lf 846764701413228692) (lf 954868683447631936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7084401006900703232156) (lf 9298167925027583557696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15503794345) (lf 103364830920736) (lf 15503794345) (lf 15503794345)) (lf 3162463)) (node (node (lf 99517413531813) (lf 1144037459983581280) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 9933086740) (lf 14027399365) (lf 14027399365)) (lf 16175177905) (lf 15436177510))) (node (node (node (lf 112711552966797) (lf 1026907585788018718) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369155863667154984) (lf 15033794656) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1761367) (lf 720650715760164872) (lf 1761367) (lf 1761367)) (lf 139105000128748)) (node (node (lf 10805780629) (lf 954870335063883822) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 8412426952121298173980) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 7231817312605183361044) (lf 53332689952801) (lf 53332689952801)) (lf 3522857)) (node (node (lf 105014166282383) (lf 1144019867797536832) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 630578722608611336) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664285675688) (lf 11006902308) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3482023)) (node (node (lf 15503515811) (lf 1117024658312331376) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 12013797408) (lf 1695939) (lf 1695939)) (lf 2056403) (lf 107213927677976))) (node (node (node (lf 14161191059) (lf 864783496760524840) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 131953475846196) (lf 434227) (lf 434227)) (node (lf 16711950549) (lf 78074720927756) (lf 16711950549) (lf 16711950549)) (lf 70927023808625)) (node (node (lf 87421711769747) (lf 954862086377865268) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004373065261234) (lf 9298059818845317169180) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162520101) (lf 8191201126827155750932) (lf 59930162520101) (lf 59930162520101)) (lf 3506487)) (node (node (lf 18144022470681) (lf 1144024269602144328) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691323553) (lf 806222408020246540) (lf 106115691323553) (lf 106115691323553)) (node (lf 9298240007368016167116) (lf 122058944790596) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3416479)) (node (node (lf 101716705222821) (lf 105563317338136) (lf 101716705222821) (lf 101716705222821)) (node (lf 1062963875027648652) (lf 11811577904) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7852433461) (lf 1080971123154092056)))) (node (node (node (node (lf 565257) (lf 954870333855924252) (lf 565257) (lf 565257)) (node (lf 130304007577741) (lf 138548935098396) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 1062963873282097232) (lf 123709085556937) (lf 123709085556937)) (lf 1693423836756623476)) (node (node (lf 1237015) (lf 98967590363188) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 138551887888456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070931) (lf 96766418878476) (lf 14967070931) (lf 14967070931)) (lf 3383707)) (node (node (lf 88521223397525) (lf 1008913531397734458) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399599773) (lf 954857689606422558) (lf 103916399599773) (lf 103916399599773)) (node (lf 1612353544697692198) (lf 8191237158922709663770) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3178833)) (node (node (lf 864779649745649816) (lf 1135024766928781398) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026932878649893058) (lf 12013649934) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1974385) (lf 12886040640))) (node (node (node (lf 110511187370119) (lf 94568604327966) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243183) (lf 105564391079976) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 5903624711100845686792) (lf 14430134419) (lf 14430134419)) (lf 17114816731)) (node (node (lf 10330428900450345598996) (lf 131954482970736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 7674566188674247294990) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 1302559) (lf 1008911878976176192) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9372062987713613070400) (lf 1564735) (lf 1564735)) (node (lf 16711983305) (lf 882793496485330976) (lf 16711983305) (lf 16711983305)) (lf 3514795)) (node (node (lf 810742502202319010) (lf 1080989267981631588) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13490495625) (lf 1112518860265586708) (lf 13490495625) (lf 13490495625)) (lf 958547) (lf 16644137080))) (node (node (node (lf 918828892453707914) (lf 1116979578335592478) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607919) (lf 16912842876) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 96766150443016) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1139548161054703804)) (node (node (lf 101715631349897) (lf 1035935128356700206) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 774711505353768988) (lf 12953526425) (lf 12953526425)) (node (lf 15101321425) (lf 6051252713483388846100) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 105014032031887) (lf 1008916277022687304) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 720650710592782344) (lf 12819226783) (lf 12819226783)) (node (lf 1925347) (lf 107763951239216) (lf 1925347) (lf 1925347)) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 1144046256076603504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 98417029152800) (lf 1794243) (lf 1794243)) (lf 1728691) (lf 878300893584719896))) (node (node (node (lf 1220629) (lf 954870334661230632) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 109963645616186) (lf 1466531) (lf 1466531)) (node (lf 16711950537) (lf 7231817308207136849932) (lf 16711950537) (lf 16711950537)) (lf 70927023743041)) (node (node (lf 8043492070650799079562) (lf 1008905281906409524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 8265105201110486532124) (lf 1548349) (lf 1548349)) (node (lf 13134568224772871192612) (lf 114359142055956) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522875)) (node (node (lf 53330676293663) (lf 1035944475614822484) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288670369) (lf 882803942651101196) (lf 106115288670369) (lf 106115288670369)) (node (lf 9298226494919463764140) (lf 1062957272789778500) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 10201686040)) (node (node (lf 12416524453) (lf 136349643374616) (lf 12416524453) (lf 12416524453)) (node (lf 778319) (lf 882808893070671932) (lf 778319) (lf 778319)) (lf 16712114357) (lf 1144021517937393688))))) (node (node (node (node (node (lf 1597575) (lf 107213927710748) (lf 1597575) (lf 1597575)) (node (lf 12416524425) (lf 11544002588) (lf 12416524425) (lf 12416524425)) (node (lf 14027448463) (lf 13153894451) (lf 14027448463) (lf 14027448463)) (lf 16443547829)) (node (node (lf 10182981059645553180693) (lf 1026927928699289640) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 93091568025198314593337364) (lf 138550948364346) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008923978503880856) (lf 6936696424625011425292) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889525345)) (node (node (lf 18143888236565) (lf 1080971125033140276) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860061) (lf 9150593952646429409308) (lf 68723570860061) (lf 68723570860061)) (node (lf 125909316706469) (lf 9933160468) (lf 125909316706469) (lf 125909316706469)) (lf 3440961)) (node (node (lf 10625756967207516225564) (lf 1135023667417153620) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 869299194036617376) (lf 9396215820) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114734799) (lf 14899216478) (lf 17114734799) (lf 17114734799)) (lf 13087522846))) (node (node (node (lf 565269) (lf 1026906486276390940) (lf 565269) (lf 565269)) (node (lf 846773498580074636) (lf 98966650126366) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229322191048) (lf 1466496) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2039993)) (node (node (lf 10671562903) (lf 107215270019136) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 123159664394326) (lf 1515671) (lf 1515671)) (node (lf 1126021967331868826) (lf 114358605185036) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162383)) (node (node (lf 103914386186381) (lf 1080971125435793466) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 1117009267364134996) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023753) (lf 6493992592248802672672) (lf 15504023753) (lf 15504023753)) (lf 3375445)) (node (node (lf 11208532131) (lf 1035951072684589152) (lf 11208532131) (lf 11208532131)) (node (lf 179227241070664) (lf 806229005626982420) (lf 179227241070664) (lf 179227241070664)) (lf 1974509) (lf 14228676692))) (node (node (node (lf 900812294652502150) (lf 864777999202385950) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1450033) (lf 139649252048936) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 84671522357256) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2072701)) (node (node (lf 84122774184073) (lf 139651064365182) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 139654889193596) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 107761669537806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440927)) (node (node (lf 86441664369572614550798358) (lf 1035935129564659776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 9372026976508780085344) (lf 4228341791) (lf 4228341791)) (node (lf 16174882985) (lf 96768029491236) (lf 16174882985) (lf 16174882985)) (lf 3408231)) (node (node (lf 1368103) (lf 1144039662764933220) (lf 1368103) (lf 1368103)) (node (lf 1646729) (lf 10335182874) (lf 1646729) (lf 1646729)) (lf 2056437) (lf 17047249022))) (node (node (node (lf 1216014783430770703) (lf 94569275416616) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 864788446912544936) (lf 123156980039726) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101255881) (lf 114358336749576) (lf 15101255881) (lf 15101255881)) (lf 17114816703)) (node (node (lf 1269787) (lf 1135014320159031342) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 7379508363183486566428) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6913040483) (lf 7674584206371291693076) (lf 6913040483) (lf 6913040483)) (lf 3424565)) (node (node (lf 7010483411371519295630) (lf 1080973871060746312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221944865) (lf 936847137911209992) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441399517284) (lf 11812208688) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473785)) (node (node (lf 10920724719606218145800) (lf 1144050657881211000) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8634058124478226382986) (lf 11006271524) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8121131093) (lf 954870333587488792)))) (node (node (node (node (lf 1335443) (lf 878300893853155356) (lf 1335443) (lf 1335443)) (node (lf 163834346553390) (lf 109961632350236) (lf 163834346553390) (lf 163834346553390)) (node (lf 1712209) (lf 999906881429028932) (lf 1712209) (lf 1712209)) (lf 974951)) (node (node (lf 117108525703317) (lf 1080971124227833896) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 131954281152576) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867118911640) (lf 720652914783420428) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926621089857)) (node (node (lf 33537051025429) (lf 1144013270727770164) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696767516) (lf 9371972895929856196636) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16443547845) (lf 6936714446720102334490) (lf 16443547845) (lf 16443547845)) (lf 3162439)) (node (node (lf 106113677910173) (lf 1008923977362178134) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 806225706689396750) (lf 1859779) (lf 1859779)) (lf 17114456239) (lf 1597612))) (node (node (node (lf 11208302727) (lf 1080971123422527516) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 131951999451166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080987069898653896) (lf 7674476113383164837896) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8389615675)) (node (node (lf 14429642899) (lf 117660831809622) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 139652339056726) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 129751768203276) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 103914386137229) (lf 1144021520219095098) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905971885) (lf 9150485886046581620800) (lf 139100905971885) (lf 139100905971885)) (node (lf 16175128745) (lf 738678308409212960) (lf 16175128745) (lf 16175128745)) (lf 3408215)) (node (node (lf 55528894308389) (lf 1117015865977405536) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899512329) (lf 1112496870032703508) (lf 4899512329) (lf 4899512329)) (lf 1974449) (lf 15033983072))) (node (node (node (lf 1269899) (lf 954870333990141982) (lf 1269899) (lf 1269899)) (node (lf 62126769446953) (lf 13423181896) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416773) (lf 87970057289736) (lf 16443416773) (lf 16443416773)) (lf 14020088513050675347516)) (node (node (lf 10268893321) (lf 864786795295408174) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 7084261378811794538524) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 122055320911886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326241)) (node (node (lf 122606352326811) (lf 1116999922857476160) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 98415686901772) (lf 12953575611) (lf 12953575611)) (node (lf 1080990369708572840) (lf 114360215797796) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3195245)) (node (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 792721498770374688) (lf 1794253) (lf 1794253)) (lf 2056439) (lf 756688309610414104))) (node (node (node (lf 7600842271574514024582) (lf 810740301231980584) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080969475564880040) (lf 105565196386356) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430052505) (lf 9127854088) (lf 14430052505) (lf 14430052505)) (lf 70927023841393)) (node (node (lf 10404369013426501156891) (lf 878307492533633076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001394393243) (lf 9371783744745506291740) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 96766955749396) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 1135017066589290568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96716463925156082222497824) (lf 16577003528) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104396091565) (lf 12617515068) (lf 139104396091565) (lf 139104396091565)) (lf 3219847)) (node (node (lf 97318121824393) (lf 92369177608216) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906480325) (lf 1062947929356861476) (lf 15906480325) (lf 15906480325)) (lf 8389566517) (lf 1026927927625547800)))) (node (node (node (node (lf 106505) (lf 900805696709787676) (lf 106505) (lf 106505)) (node (lf 130304007577765) (lf 125354795368476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271052884099144) (lf 13960110160) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2023655)) (node (node (lf 954862087250813074) (lf 1144006673658003496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424759972) (lf 123158724870216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 7674584201973245181964) (lf 6376087579) (lf 6376087579)) (lf 3449251)) (node (node (lf 33537319477261) (lf 900827140340645946) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472891) (lf 9298275991627431346204) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705543946405) (lf 103364428267546) (lf 134705543946405) (lf 134705543946405)) (lf 3195211)) (node (node (lf 123705863938201) (lf 1117010364661170262) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377247941) (lf 882803942785318926) (lf 125908377247941) (lf 125908377247941)) (lf 1144046262452601006) (lf 13087703092))) (node (node (node (lf 1122313) (lf 1135014318951071772) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 11544100904) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 7231763262812585050120) (lf 14430150867) (lf 14430150867)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 125357413204068) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1368215) (lf 138553498501216) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 666610818766503950) (lf 69825364418591) (lf 69825364418591)) (lf 3408153)) (node (node (lf 846764701413228684) (lf 954870336271843392) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808194401697948) (lf 9371954901322555981888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16712081637) (lf 8191201133424225517600) (lf 16712081637) (lf 16712081637)) (lf 3318163)) (node (node (lf 125905692598437) (lf 1144037463741677664) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 16577101844) (lf 14027399365) (lf 14027399365)) (lf 132507057660081) (lf 15436636262))) (node (node (node (lf 94568470126730) (lf 1035914785042776094) (lf 94568470126730) (lf 94568470126730)) (node (lf 97318524526761) (lf 15302230116) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 90169080578056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1139548161054703804)) (node (node (lf 101715094446217) (lf 1008913530592428078) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 9150296715071022415900) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329633) (lf 7674539170375017906196) (lf 70925010329633) (lf 70925010329633)) (lf 3162411)) (node (node (lf 122606352326799) (lf 1144021520621748288) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 806222407751811080) (lf 12819325103) (lf 12819325103)) (node (lf 893035) (lf 7231970450385677025328) (lf 893035) (lf 893035)) (lf 3359091)) (node (node (lf 11745419399) (lf 1117024662070427760) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 16577200160) (lf 1794255) (lf 1794255)) (lf 2056371) (lf 783709907374686232))) (node (node (node (lf 10403111059) (lf 878307491728326696) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 138550545711156) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 6493920523659648335884) (lf 15101239449) (lf 15101239449)) (lf 70927023808609)) (node (node (lf 102815008792731) (lf 954870335466537012) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029082) (lf 8265096193911231774748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328745918533) (lf 107762072190996) (lf 64328745918533) (lf 64328745918533)) (lf 3522871)) (node (node (lf 35736342749213) (lf 963886881576763476) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171377) (lf 738667308125552652) (lf 106115557171377) (lf 106115557171377)) (node (lf 9298240007368016167084) (lf 129755526299716) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3441021)) (node (node (lf 97318121808009) (lf 116558433779736) (lf 97318121808009) (lf 97318121808009)) (node (lf 663631) (lf 12013928496) (lf 663631) (lf 663631)) (lf 16980582645) (lf 1116976279800709144)))) (node (node (node (node (lf 172045) (lf 963856091493089308) (lf 172045) (lf 172045)) (node (lf 103915460010125) (lf 139648446742556) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178579145) (lf 114361222824016) (lf 132505178579145) (lf 132505178579145)) (lf 13872528070710259515448)) (node (node (lf 2080579607) (lf 107214464712756) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 139651399532616) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 7231970430594467725324) (lf 16846151899) (lf 16846151899)) (lf 3178765)) (node (node (lf 88521223397517) (lf 1026922978950807610) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100906021037) (lf 954857690277511208) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 114359544709146) (lf 1892579) (lf 1892579)) (lf 3211601)) (node (node (lf 1008894837821505688) (lf 1144031962425442390) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026937276696404162) (lf 9530433550) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 70926084186193) (lf 13087801408))) (node (node (node (lf 110512261243017) (lf 107213927727134) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702671) (lf 117659019165736) (lf 11879702671) (lf 11879702671)) (node (lf 8043744303020015894674) (lf 81372987424776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816699)) (node (node (lf 10330428896601853558792) (lf 136350985707640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 138554572243056) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 87970459942926) (lf 140202833862815) (lf 140202833862815)) (lf 3195163)) (node (node (lf 18144022454287) (lf 1008913531800387648) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592315) (lf 9150666034429723279432) (lf 4362592315) (lf 4362592315)) (node (lf 16711983273) (lf 114359947362336) (lf 16711983273) (lf 16711983273)) (lf 3375461)) (node (node (lf 1026915284316102818) (lf 1117018061242564708) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490495625) (lf 806234503587856410) (lf 13490495625) (lf 13490495625)) (lf 1007699) (lf 16644595832))) (node (node (node (lf 1171471) (lf 1116999920575774750) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 17047060606) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 7231970428395444469768) (lf 15101255893) (lf 15101255893)) (lf 139104597409980)) (node (node (lf 10805780617) (lf 1080959577409585198) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 9297915703657241051164) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 7231844334202947633172) (lf 15101321377) (lf 15101321377)) (lf 3211569)) (node (node (lf 122606218076303) (lf 1008916280780783688) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 806232303356608520) (lf 17114325167) (lf 17114325167)) (node (lf 2056427) (lf 8707746005082144538672) (lf 2056427) (lf 2056427)) (lf 3375481)) (node (node (lf 1384489) (lf 1144046259834699888) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 846775147242684452) (lf 1925315) (lf 1925315)) (lf 9224480056518695862450) (lf 837753102903230488))) (node (node (node (lf 29139004497941) (lf 963877533915988008) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 117660227125306) (lf 1466515) (lf 1466515)) (node (lf 15101141145) (lf 7674539165976971395084) (lf 15101141145) (lf 15101141145)) (lf 70927023611969)) (node (node (lf 8043618172539944263818) (lf 1008913530995081268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026805) (lf 9150548916650155622428) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418382180388) (lf 8191291198819703324692) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3178813)) (node (node (lf 35736342732825) (lf 1080980468130512980) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 1112496869495832588) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9298240007367613317292) (lf 122059750096976) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 13087473688)) (node (node (lf 11342749833) (lf 138548666662936) (lf 11342749833) (lf 11342749833)) (node (lf 647183) (lf 12617932860) (lf 647183) (lf 647183)) (lf 16980549861) (lf 711654512359882780))))))
set_option maxRecDepth 524288 in
private def p24162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9e416982988d6f15bc116418185fa013c02688ed114a25543f0881504ea17a418f807f0302244c1438cd30dca03a434a88470d6e0d840b3809d01793886192832f1c3f229434888b091032204341889291fb23f4341890c9c3b18841428e1b9bd21d8270cce1913621a1449e4e198d061a444a848c391621a0c461416d86a6059a0b4c169056605b2302c6150c09385e027804b026620c40428dfc9bf70d846fd4e158c061962709c6330cb137f6027804b1bf9383e027804b191a33840868d0c9c0f0d541c34e03869e0bca6ffc609064a19626fdc04f009a02cc6fd4df385a6182413c800b064a0a5c32f856b0ade06fa3a4c7550e9137be6f780bc8eaf1a743ab85c29bdf1adc6f4c7750dc9316615382a3009e01340b384df02e130ee31f866a98531a74377829e934b1dec3a247918016000433585890b06116c6ff4437886e1e22302c3550c66029433544378f2210dc3de860513492d9e349867b12a926963ce867d0f89181630284810f8a19ec3d64605934a013c025877d0f8a19ec33787ad0f8211d423e87a1007218140cc898d865604da302c7a50efa00243c080951852020426f819318661e1221bc7910b3a0f941e98c5906aa30ec21b86050f7a1eb431386250a7a1a1c1c087c1065218cc2bc86548c0b10dc4c68c3b18b21e443de83550b3a0f941f1800d0016002431386250a6214f423c846d09de10fc3d6868716ce0e0c302861507c60f6c027804d1c06131c0b382af0cca177a5b3c3e507a60dec5b382590af2197c3e04b6787ca0f6c2ca49e18bae0aea21bc98d187631647038791086e1eb434389e10c661f024f0c6870c4e26941aa86150cd6278470783e507b616742ca8b671bde08e415d845b1bd137be1c087c11bdb0ca43c64b679be62d9a4f0c00d0c2a0d5433586250c4e26941e985250a3e1634290839d13c237b46f78e0f180a38461d787a09c1f10443d04def87a600341ce8b6516ce0eb43d04ded801200042ef82bb08b2054c05b49e18d0e16741c383830c0b09ac19487c0886f269430a859d135a12343fb848f0aa615544b586870c0a10dc2748411007227845b386330bbd26960008dec931b316461d83550c2a1e443de8471014a19ac31987ad0d0e1f024aec98d134a0e8c4ae40a587c60f6c027804d001a002c00084c7014a06440b34c3b9bde30ea706c52105753106303829a987700046f68c590f7a30ec1aa80090c4e11d423e8383188202543be8df10f4a30a43c04c41809e012c0048323012e04ca61dc4df032606643de800908ea11f404a877d0f421e943c287810072020461947058e0a0dba619c04f009a30cc6208145187537de30a835f0cd6175c11c82ba9bdf12043de4c5b878e037c0234c598f22383462d8e070f22167462c8def0c4a09c43ce86891bed380e1af86150cd6175c7014df79c161f026f7c7910b3a253434489e10b1a15342ff8e0b04e1316e70387910b3a09bc7068c598f7a0f4c006848108ea37dc23e879d07361e841278def18b60eb462c4e0d8f3a1a4c3d64e0b8c66195410d86589c13253434989ac9c0f1e442ce83db07a638161e084289c07013c026800900020d7c0b682391c0302dc15d4c29810230a26ffc1dd057537f666c8c7b187b04246704c29809e012c61d8c3d021230a26f1c3c10b7210a23c8cde30f2137ee26181709b2709ec6c94df984f6185431f85de916b22d40d7889c9bd709e414b429b84f20a6a3c8cdeb0f221ee26fbc001186d37d631986549be71e846f7c0390ef9379e06c80469b2718fc6c94ddd84560c840e047919bba1e4261bc3c700891e466f38def07a60134006800100821e443de87b50a6e150c1ce87b10f420e8c3d484630f4a0e4c61b823318b1379e3de87890a56150c3da87a100721df42388de69bd7378c3dc85a70b0a37ac3c48def0f7a1df42a18df180721e826f7c7b51bde1ef42388de70f4137be2a187bc9bd737ac3de4ded878e011a6f5c5370a8637ac3c487b10f6a183c0e58d8b0e8a1a743688ded059a1df26f6c04b03ca06b4115878c9bd711c46f4c7a10f6a379e1d187a89bcb1d143bd86b49bc716bc3dc4de18cfe25226efc5570ac9377629587bc9bb71dec3964dd9985e0eb46164dd78112024400a83d3074137560d381dc829b05340a4810104f60bd42e782ba852b09e414a465f8cbe171c32d4dd384f618e417c438984f60bca1c2c38905460e125a3cb37168e1a3c5a54dd186aa19aa6e7c12900b137360478059809601626e5c04b04460fcc02d470d8eba1c326e4c2b10701371e02583f100b537164f289ad0cfe25326e1c21500b5029605380a5098e0f8c00a4dc1809a01aa36bc76d0dad36fe16983829b7b15641f34dbb81a2024a36cc76f0db136e60318d9b9b361b626dbc407085136d625083e69b6710142d684289b6308140224daf85ba0e1a387c76d0e1d36b62ab85628dc70a7c371877b0ddd36ae0fb80449b531b5c3b6869e9b4f07fc0224da587d616a46d1c405085136861b086331b29367e34f86a78eda1a9a065c0cb05751af63b686bc9b3b1afc6cdc76f0d5110be203806a885b10b41e5842e9b3317b43264d978866115a6cac615097e19aa0e8c61703a20aea6c9c35b05f50bde1ad863f05ed3646206806e9b1f0fc41ce40ab88ba02ac2474d8d840607c415d4d8b89ce147230ec60b0c39) (q (ReplayFast.packedGroup 6 0x117c71d86210b7a1f6c4ee89930f9e21623edc6750f891f5e4b9867512cd1f2635c86990ed21ad434e872d05a2182c3e486210326066430580090b7a17842f487d3012a23d41928cd28fa7117c6f98e3b108223e43e7c4b708ad1f264c487c91be617a448747c98c161e3635c86990ed2188232dc0810106196a3b1c79d067e10dc33c87c48eab01f4305847308be25cc4cf8039014202fc35c86990ed218842f289c50746148c4e845c1809e012c0048095012e0cc409b451d8096013c09986790ff620e40bf8e0e867f10dc0c08755067e013c025851d09be1a5c2e087cf10ea0d543a28e2b070604dc16988031be221ba3a2c7cf00120cac1928707900621bc0498df08b8310dc0c08755067e147426f84bf095212f434b85c106de1f8439987071c551cce027804b026638f440a47078e0e23b419788a48e0f00241408093066622922e0c63300121c1c71d85c08e0f18cc1aa804f00961c1c7158383026e196416987c90c021f6c6fe80850fc91c1e19487d28b8317043008dff0cb20cac19480930f2a37c440245c186aa243416780090e660cac19280950dea1c1c13a85e91be216342e0882a8e670d54319860b009e012c7158383026e196416985e10c421d7c34e872d0dea37c440d8d97103d1c1e025804f02660c9440886f591ea30cc40646978d1e1ee228ec6330c2a3744335833d06b60d841af836f0d2e14743f0868f0fe51a5e43a868f1119147604f82d10a3a17fc32a8571114a1a3c45d465b902a0cc4476451d8c16196c3478913119e14744a0465b8c16249446f89bb0a3b09dc0e485e51c710dbe423868f10b10cfe31986150016002419f817309be3744335833d06b60d841af858311560dbc450851d0c0617fc41d8847108a2134420809710aa070417f8083035e20f4671833303390dbe30587cf0fc21f5c3f287f1059e072412485e70c421d7c3b1869d0d2e1d143838d8b06de1fb417e856b0cbd147645581730c160024168809f1142180c2ff80970cb621ac43d8889110a21bc04181cd09ce02f46f2851c8cb7002c30185ff0382178416887df0dea196c0ce83330f191bd613a85ff0c061784027804b0ade194c45a81390dea01fc674433f8c66013c00089e90e660cfc2f085e50bce17a432c86550ad6250444288550fda25ec480817b08e60cc418d804712c2209c48f803901d2310a37ac2cf0c1620240e48e38867f186c19f8345856618cc30a866909ca108c2d486550b96180422e848a867f1ccc4f486330c2a182c486866b0b06162425484bd0dea0b4471d833f068a09d413b87df122623344228603049205ec32a85ab179d0cfe027804b10ea21cc435883b111209dc19f817b039a0a7c37786f30d3a1a5c35a86c7017a051c03e80e902661e02399c9e90b3a18cc323873310ce18546e884bd0b120d5448684a90b061bd471d82d1068a09cc13a892b05a61f7a1a2c60b0b82236c49181c9068a38e22e0c60b039618843af869d0dde1cb43a2829f0a3a170422b891b068e21423efc60b119223ac0e4834504ee38e23e6c77b0ebd1cce2f085e50bd2196432a83250ad6240237ac60b0f9e1f343eb87df0fd20b3c0e4834504ee028c14f86ef0dea1a7434c875f0e6618842de84568eab224c3aa49d993b21a14340894893b327643478950939b072c2c189cc9c030b3c3058e248eab10dc3e086850f391b4e3aa86d29127224c3c64c33810237f24f4c04f009a12fc0b4492b8c2a0024000866b0f2238cc25f8e00921b013c17dc27b0c7e0bea449c77d11260c84193831305fa060421b82d1186624ac13b890d0bd238fc03f82870dca1a543b087b913d21e2271fc8350d0220b2486c90d0d022412619c00906420c9c049831306aa1624131878918660e1c62c88111082203471ec1751c1d2046168860b04ea17a46f8880910221ffc0e48345013e38e614f86ef0d3a1d7c3104df180fe37f2619c00901260d5430a800106f2137c0c9866b0082175c71982bb0f021e543c280b700fe30cc2338df0912710dc1aa8e3905a60e0413188929c77028404f88509c73224c2b6c04b04c615b411649e9859e182c340890d113b17a431048938f821a043dc456d8096002c131856d0382089a0c0c7ad086e1a3434186770302219c44e8e2713d2231419486b690cf224c433888d0652387e2b7865e913b10dc34187c1030210dc346804f0096002c319889d11760ca4687865f1c56196409c89250ae2180c41681c11376241418181af1a95227631984370c36227424488ab8c0222862d38654913b060431984371bf6228444e86011bda1962450c3550c2a09e41698790913b002404b8e2d009e387c18b832911562014450883d113a388604281a181d233620c0c4370d2219dc346861b00123864452894910ea25542b782cf0c66196c32a83331c4218040498489030237ec0d04e3792aa1a444da4e358eca1d8a4d8c9e9136a19b44d849e98d0619dc4f44e33801600042c1858903b938c671889a90d062762718c6810d1a26c2495c92b0d022492717c8230cee20e2716c5a70cbd38ae00486330cb2180430180969c5326a433a89b49c4f1a3433b89dd04c6231270fc32b0666387a14ec2790539380e33b86791279343e027827b1c05324e027804b19c6343c0868c929c4b079c3108e238da61d543b346b78096277435b88c499a7) (ReplayFast.packedGroup 6 0x10de16d83e307b6013c4d68929121220c44f283030cf62754132838106a6217426584b301d23462060c0a50012024c23d80d5135a27941c2867b04ca275205fc6010182029432c865f0c6602fc346867713ba099435b40bf936a19d405f433f8b2a14a42bc40c19c261a5a05fc9a90ade22c2052c437014a1a6c34e40a5886e1a7433b868d0ada029405f82dd018227741aa8383065222ea060c4370d3a15b405280c1017e0cfc33b86ed06522312302c60b0bce365c31087cd0e590cfe16e860506aa18cc6fd8387067e16ac32a46ed85ba0e141c183551c4d15b62b6869d81821eb22b6c4370ada1a6e348879c8d2f380c71b456d814a37b42b645dd921e02144c4456d817e06440ca80e1014a030421b856d104638bc34683550c6620b419f86588adb02fc05280c1086e15b430287ad0cee1f122b6cd0f017e064405280d50d6a030421b84650cbe17742b687ad0d1a1ee22eec04f10f621bc41d8e2110e515b6027804b001615ac2b781c1116a324c674810f02323202052c0c1017e10dc3058e19110238c44d882dd059e18541aa86970d36029434e86ed01aa064419f8745057609e42ee88fd08a617a431087610d2a1b94377856d11851d1606084371c6238cc4d846ef84ea0bf414380850f491bb605f84370182386471889b106aa0b741c3826311851a7606680c9030102961aa861505ba1a7406686ed014a19ac2eb8e3305751bb61e9800d08ca11bc1cd469d86aa243416e83d3001a002c0008383070e098c19d81810122375c29c839a8d37208c3418834830306046fe4697886e030470c80bf009e012c0ca8137064e230a19fc61507c60f6c2e385cd0cd61e4426340c1817e10dc027804b0182065c19f81328b7b0d6c486433f832e11dc03e808d067e179c2f488f4867f0cfc3ca82750c16013c02586210ec21a54372828705fa04da1b7c69b0dd90cfe16782c510dd05de13a8286818310dc05f84770182206c2f3846b103e10cc19f8803059e182c3c640c1817e11ac23f84370182066c0bb87a90f3a1e8433c87c50b060e8c3da41778d2e1e72060c33f017e11ac23f8477086e002406085bd1bfa02641b781770c060f4c1ed84290d3a16cc32f832f0f3a19e4462469d8c66369432a417782ee1ea41e9800d07361e943d0860b009e01342f38433088a1c9c34e872d0e8a1d5468483ad1a1505de0bb879c86df02fc21b847708fe11ac6fe80d907a600341cd836f09ba1e243c284bf0f321bbc49c8679133d1e664c4867912691e2641d8875097e19e444b46ef8f0a12fc37789730cf224c2377c2cf0866179c305804f009618843b086950e52111c1d783ad1bb231140848c4c86df013c026816910962144423836f0cf2218c2c183a310ad16f619f8dfd0182002405f847701320b74192838306a20d4c1aa838508d60f8c1ed84cf07ca197c27285b70b2d030619f80bf08ee1e9421b80bf1bfa1e2416780d908d611fc30585e7018216f43428799127116f64ec85e7059e182c4b7899b12a210cc33c86210f821d7c3b089e9139a1a7434a88610dde1ca405181770686111c14f83af16b9030621b80bf1bfa1e2423585bd01821f062f382cf0c16267c3ccc4330f1b188422287610ec71dd439445bd817e11dc06c83d3001a11fc1cd8355121a27a402787850f3203a42de8c46867f02fc19f87808eab028c0a28d968e8b32f41d68cba8e0f32241d68c8a867f060423b83d3001a11fc1cd804b01be0cfc2de810d1c22328a2dec04f1c22346a19fc04f009630c40868c46830301f4707804f00961f2205fc33f0f8a10dc05f80c18cda1f0205fc77d03021d8c06184370c160b4406086b5017e05cc0c987950bd21e043c2816d80fe027c3c680bc817f06043b180c30f02030435a80bf1be21bd205fc76301821ad405f8181018611042398707007223c46f88816818306043b180c30012030404940c383321d12060c0bf0ec60cfc0c08437001203040cc809508e637cc3eb80390f11030605f8763067e060421b80090e8a025422084731be61c1c01c87d6817f10dc1688763030200242de80c30e8a030403e8093012a02fc19282d308be0e0c1a98e3a818306043b1843705a216f40618745009e013435a80c1017e027404f8dfd02da1ffa060c1810ec610dc16885bd01861d14027804d00961d5462c835302ce0e0c04e8329018220143e4c113020e32023aac2d10f0201fc420809f02ea0302061c1730332064c06180c100fa027c35a87ff00fe21022dec43705a2182c35c86990ed216f42f386208b7b1d8c3e485bd0e8a002404a881b0d6a37c447a46b584f20c941698603053116f63e487070d721a643b4843705a21d8c19f81810c36182c30084730b7a167433a86210bd215544878279064a0b4c14b850d0cbd16f63a282d10b7a20e44ee87551be637c448745bd8e8a117c35a85bc8e8b013c025898c8d6b37cc35c86990ed20b443058745113a20322dec6b90d321da435a869d0e5a0b44305804f009a264c31080a10b7a115c25484b702d221623a2c45f0d721a643b486b50d3a1cb4168860b009e01340048df3012637c447c80a10c4216f43e98457095205a2383c763067e10dc027804b0012225c43d8675111a1d146f981370e0d1f260c0876303260cfc21b87c90f9e262433a897e8f9f1ae434c87690d6a1a7439682d10c16))) (q (ReplayFast.packedGroup 6 0x514076419785660e1a0c0c199070905fe2d6842482db1c4c3ae86aa81870ffc0298d9f00c1029606c8042813b1d94373400d8c16188a000c0010f4202942a3800c8003029400685450f7a029400682610002002404e82d105960b140b6879d018609941c2832501320604406416d8f3a066c3be409d8c1609840068001014a00240cb846b057e02740618265012a1ad40bf817303261e943ca87850f02179c0b6417f870a06041948804813b00040cb846b0c320984052800d0a8a013c025809d0b82060409988150a3a18cc25e83450cd5027615f819704c2003400080a502e6137c0bf89350bce1864305853b12820e4c31087610ed21a5434c87290e821ae4297894509ce13ec2b0865f0cb602f4223809d086211720bfc00109be065c00680a5067e0f8c2a283e507b60134297817f0dde166a1f1c6790566186422e85cb0baa19542b788c4867f137c30c86330cd60acc22e85cb11410afe000819708d61df20cbc0a5032e0032130c0a5001a0004239845f0f42065e3d483a30a5e1ed20bfc26504c223144528679117d003600687b88183002406a8094801b000405283e507b60f4c02680c1001a11d4300819702fd0a1e1a88744832f18cc1aa86590caa1d14194833e801b029406082db0002030c004800d0c2a18cc1aa8dd109be0e0c192809903021e02006c0a5001a14fc0bfc7db0f79003605280c105b6000406183d3001a00241d0817f0cea20e44c489c5032e11fc0cd87d707260a1c04c82790c060c9414b81f907090a1e027804b0d6a177412bccdf18f2042466a41979312179c41c860b009e002404a87fb0d6a0b44040890f0c4209d43b086950dca0a1c17e83031ba624b20bfc3e507b605fc2c8800d07a60e84061804f009a00242998535130626fc418896b0726065c04a87f7057e020467c8cd5028a32ca0cbc9e5027a0f8c1ed804f009611ac0cd8997099e12dc68e8ca5021234ea0bfc04f009a05fc299885d03260d4c0b48167014e0afa0bfc3e507b61642060c17f000202941f283db032e211c6d089550cea03044a6419782fe00040528197129a15242998469126225141d18938832f05fc00080a507ca0f4c305867512aa18cc12b860108ee196432a87e105fa0b4421b84df032e14a44a085790bca0cbc199862111da20543b0807f0d2a1b940bb443788ee1f8430086550cb20f941e980090e6615b421b8579065e024a2b6c5711149095e319861507ca0f8c1e9800d001224d42de8939087e028c12b84a90c0a0b1447686030cb21954197857904f2140628085de84af24d42de89390866003400483e3087e179c30581970ada14a429a8603128224c44768393058a188412b87608b7b179c31986150c16119c23584bd12621f84335819705a20acc294862108ba25043b084310726095e34a8729088505fe00080a50d1e05fc12b42bf809e012c26f85c1057d10de1f283d3009e012c09b8655066615e20bfc63302fe17fc29f86550ae222fa15fc181057d05fe319804f009605fc23e847308fe14d44c187f7032e137c34b85c10266180c70b86f4832f18cc30a83e507b61bb20bfc3e507c60f6c1e9804d001a002c00484370a6625ac2de892904ee26fc1e9800d073a18cc0bf85cb0bc21804301898312120e4c17f81970e57185425e866b056611720cbc983132e122c21981970dd61a643958442857f04cc4184197857e013c0258287117e02144188197066604da0bfc9bf0c660f941e9875508ee117c3fb86590caa265c16480a105fa15e41978333121220c42f9817f00fe1e266f781768eab26fc319861507c60034004898307261a5c335856d06be10fc471846b049a260c1f283d30012196432a8579065e086c1998097121233b404288308d2f0f941e9800909be196432a8579065e0ccc04c8181106115b631986150cd60aac28f85de886f18cc2a585f708ea11a421f856d0ca9095e33e868f014a0f941ed89e5018314cc2c840018182000421b83db014a030400086970a660f94026859506be073c12282570f7222c434988a48e8b073c12d8244800337b4000472d81be010a34ec2750bd21a72377c1cf048903060008ded014a1514060469d8c160b1470e469b81aa024a000c0a50002151434d4001814a000413c82d50c060a5c0dc81b507ca0f4c2bc865e800302941f283e307b60f4c026800d00160024000869b0a8a1a742fb86130a66151431986570ada10fc22c86ed8cd61ade1af85948d371ef40528e2d0d2e0b6c37683550702097c34d46978d2e26a44ea869112911a5e70486970d1a24f234dce2d117e22c434688ba8d2f1a3c34889a881831ef434d87ac817f0b6c1aa826507010006052804f0096002c0008601017e196432f81390c66023c35b80c10d2e0b6c376856b0ade09940e18381056208242a380428ddb38a4346867713b91ade05285450d3910de35b893d086e26d235bcb671bc2277234ec7ad0f8a19ec3dc40c1935a279433d89d50ade22fa05fc601009e374c05f8e13018115b630a85450a6614fc27785790bbe0aac156859504ae0912060c0a507c60f6c00480c11b8a11e423d8463012613142a285330d3a15b449e84378cfa26a2060c0a507c60f6c060843708f211ec23184c50a8a14cc34e856d12b91a764cf8973074627422b6c67b0fe6264c482882d124a01fc257830319e9) (q (ReplayFast.packedGroup 6 0x90c15d495182c6059415d423786ba08da4a6c073020125261f381010c820bd237ec39b073a140c41341b3836600521a2c3450dfa170a4a2c2a302d503b60a0849701d925062068068927b00c401982ba8a2b0fbc28a4939879e129425185078a0e0e82406c15d10191cbe2198457088a1d8c397493587de2232498c5fd0c4e37aa496c451073524ae06b8822925300140e041e798521b440f349258b2e148c2cd492381b6032415d491f8aae08446d480528d9b246c0c286ad8d9a1ab248dc40102860182489c459087d22962ac886b809e21aa28ac5151149243e1f9822300b923161f788c4921b10040a280649213024c3048094920b0d441c0476982ae102c3b44901881a01ac35c8768903f103440f455b8ab6177a47ec093012a18246f548f9874e08c428d859491eb0e2c1f783e691db0fbc47648cf8802233a478c00f037d23b628a839c91d70e9c0b6884091c7052c03748df8946177a0a8c78d047e01ac0aa81510d7236341be826e91b70d5c384479188721e42452c559042e2292467c14500c123362068754919300ac1df872c918b142c1ce4795842e1e52461c6a90d42014a45fc50b077620e23c8c6370f2122ee28a83a08a03142428048b18a1622c245ac06900620aea458c451074122ae1dd839c914b16ac2bc48a18ab2169c2bc489d8816132a413c44b089e177a3cac5ab03ee09ac413827104721e54065c0dd0195225e1d5872c912716d42868578911b114443348898c021962442c21500ad22060ff8040887710ec03d487b857621d605680b1002921ce033886f9b360832435c4091b69219e1de839a90c708cc43086a900c521862ab8714841f08cc6dc820e90bb037c024485989f208343be856290af0fc402c45058352141242ac7370e8d214626f84c6909b08c4037463f8a42165228bc11d0c7d141e28385170bbd212e1df8048908f01cc07e482d86ea20b240fc23f1b811fa66c6826e8f2b20b402040c5818a034c15d45058a0a13be28f84ee8f1b08fc3bac40d0f5118fe0398094841f155c119820e86b718fc1ad82f48ee707bc10082ba8edf08cc420476d8466018a0a6c04f029901b6206806c81571864055476587ee207a3aec4090f291a6630786988eb7043461e47598096370a3a0c60f1b15115e30884568e7b18446cb461f8c16187a310c60b0c41198e3068662850b09d4142428984ea0a22384c27b0f191c0e20587e88dfb1c2437e46d58e121b5235dc7090d750a7e3b2829e8d631c0c35847158ede1c52361c73d0d851cde3ba87588e6b1dd43b947198eea1d0237cc7750df11c0639b87008e271d7438946f38eda1bca38bc76d0e69170e3ad85c287931c641e447158e2e0f22379c71507910a7e379829e8de31bc414f4845823e01641e780fc90830ffc031469787161a5a266c04b099920f630a8dd081ff013c07f40fb809e03ea080c04f0201040e0278102907701346c8406f809a01ba17cc27b05f103f602780fc887f0e3421f405d8096017202bc04b00ad0e6e1c5839a80f709fc03d429984f20a62277c38f09dd0e661c5839887430e2c1d0439f87160e7a0d5c27d035501a60268068885f0134217405b8096016a22ec61908b901ae206806a90730e2c6c7428f851e024a11bc237057520d6281850f0bbd20c6206823f0b2920b61be882290570f1c40d4823805a208a413c375047a09ba411c02f0575207e1d884169037037c408c205009107f60fe82ba80d70134019824100d520360ad82ba90131b240c34805840e0aea3e0c805022e1f02402cc8b0222342a37bc29f0e121bda35fc76f0d7d1f263e48d3e900738d430e47ff8bee195a3fdc1ff03891fde1c583e907351fa602684a102be1fa23f9cca11a6a042468b46a18ede1a823f8c4dd08490e761c5839c8fdb32d40878cb88e8b013c3a242f784f60bda3f4c0fd000601a23f2ccad022234823f0c63d05e51f7e04b81388fb700ac02047d78fae045c0858c808faf32340888d0c8fa70fb421547cf952a2a2c33b8a9080db01b42c484ca8f9b144c0e047598eb2170a3e4c10b1a3d1f1600281be8f83042c63f474f8e9e1dbc38f46b38eba1aca39dce350e751cc63b2873085eb09ec17a47bd805637023dcc02b00891b3e38186ce8f6b157c2ae85de8f53013403647a586ce061a36dc6db0d8203ba3d0c38b077a0e723cec1c1051e0aea3ccc01107cd1e5633484ca8f2318042ef478d8c720bd23c2c38f0bbd1e0611982528efb1b5c3a6477b81a2010a3a9c11100a51b363a986cc8eab012c3aa477987160fc4289839c8ed301343aac02b00d11d4608b80528e8b01cc25080fc8e670f3c1e587298c321854262471b87a60f2c03446c18ea61b0237ac0d50ddf114404a46ed879a0f4c373c27f04fa0052370c7370dc11b9610380d7008d1ae60a8815505751a660e58d8a8b0f1cdc3a844cd87e20172264c4cd07ae13222c0c5870b020f9a335c61506b630ea179c6150cd50a5e13d831905320a5c17981b100e6005234bc3bd073d1a5613c808d05ae0a622eec27b0bb9196e29081dc8c471c6c1e445dd86b20bca2e0c2df06aa0e022dec3c1084d15b619583848a3b1f343bc44478d5210de3b7874e8863151424643e588d6133a1f1c35505be0e1a1edc1ff03790bb613b80e905d90d1613b82ec867f0a9c1518166857f1dec3bc4261892e) (ReplayFast.packedGroup 6 0x1be43784eb580e6048c04a4eb380e604940494e9389423a4a3dec02b0f793ac60918e5a84db013401586e6847708ec3d4835304d91d6e3ad8eb102263432758c75b19b13abe09d8e93026d058e01881629d5b185430c8157099d08de01982369d5708ec3d44ea99a6a046467047db81a21f6a745c3cb1d153a9e1fc84970de53a962da8dee81df125c0a080ee9d4709fc13d81009d43135426c8d869d3f0eb46c54e9d875a105a74dc00300d107ee0fd804091430fac45048df894a237a3bdc02b0ef5338e26a8ce29d33102c0ab87a89d2f004c0de4e95881601ba749c073020522d63038dea8d731ae445a4e918c3202cc15d49bf8c2e26fa747c2d31c5d0f2620383c507913a3614881c48c47100431146fd87761bf2036c04d00d917a616285e89c8b1a047224e7b8bca1882621c2d31885224e10b88929c830fcc73d48db86a6236a318c3ff074d0d261a48630988b0b146224155881a0552489c49d122530f61928e408abb180c61e45058aba1412745c3d90af53a265628a950d0a2b1a743c3511b713a161b682529d0707fc0244e8181b22042146c0db05191ade35b85909cff0fc43ac4e7d87ee0ec41d3414f829e128409080fc9cf7089402d4e79825e01622dbc3eb0b6e10a273bc961008d1cb6015872c9b630efc6d84e75826a215a739c2291b8d39c638e86a70ed939be1e083c89cdb218438f4e6b81120052731c3f91cc51e161c6878482ff10140bf40ed820e03b2734c3bb0ef132f665e87649ccf16c46d14e6589c62d721ccc50b073122ee1f788ba9cc7135420a4e61880610aa72fc4e308590ee62d883b907d2368a4b5c02b103d1b360a186cc91b706446dc4599863e236a2c9c59907b2164a2f4c5e91c3625aa72ec3f300b9396e03980fa8b1f116c263458b8b16163c1f3464d8c5e193272cc5f302ed1fce027804b0faf1f5c3f94e5789621cf272ac60901222572729c1cd0e8139462f282cf0c3d393e167800c9007200c3bb4e4d9c6a187a725cddb0ee13926271842a9c8f11ec0494e458bc6187a721c5ef02ed17a62f482849c830b4c71fc6031bd504c604681308017002c0fb81be9c7b0cbc32f4e3b86ae165a71cc6d7041538de30f864d0e6b1cd43b04e3386be2d9a318c6310cc538c616a860703720a6a717c3530705211616c829880c70ffc031474f8e9e15923d6c7af0f5a005238dc14b023e211402c80030e35334e0228cd3100938b617082ba9c570c9c1c249a980ca26a41294e298086151c0204e2782460162712c76d13520942710c3ed1b9d387610f805a9c330f7c2cd4e17843e0172709c4e3084d0a5616b8294936b26d42094e1181b20122133c06b04cd383e229848e9c1304b410c80569c0701dc0a480fc9bff04b402b4dfd852206f23a2c1250e89338e1fc841893a30f3c4e846f784ee0d1c37b48f98652197a3ccc04f094a0bbc3cc46c187fe338a1e4c5b307d610a2031c6a70e1e23e403140f18aae0bac1e486c101e137ee1f9822500b909561b382549be70fb43ac4db589ba36d2433c3f110cd37c62d18557083232f63a785628f7b1ef44bd8cbc99c71c3c35383a500c2115467149dd93ba1d026f7c50d0aed37b603c843e9bcb0ddc0fa8270817b0b0c05e473d81461cf2224c5ed089137861f8839a9bb31dac3104dd782220982055c0ab090937460fc81c49b8b078c6e1ce230c4110962dc8424888b10cc222472f81461cba6dcc2dd07051e0637087808f331e640804db58806109a6d4c00f03812ac61ff83a495430fec20a4a17941e28441c98a16952f2a5c55083931561367e2f3861e9b3b180432a429f8c160b4404f829e882329542088a4e9b2f0fec0314d9184f209fc04c46bd803a006c5f042618d7a09826c7c6a10e3e105a057c0af00291ce615f873880cf0ffc033496b8bd225aa6c5c3f7082d34ee1f083d71a3b185c30a85909a33168c6194d0f821e35aa685cd9d04c133e6411804699eb168c20c4ce3827a131a66fc3ed00b13356084805299a702c40538042997b010c02281cf12c1034e069837d034932ee1f98058851b0a340494ca58aae08424b3c3f312cd324e20687bc98ff14dc0df457f8bca18722bbc57707a215fa63cc0391c01316631984bd107918de25080fe83a7005437381d3057518d631a863707cd055612181550f5131361d68414988b17a43104c4383320c8c1c14c3d86621a5205ec083017930ee2d1876498670fec20b86b100c52f3e2ac857a96cf18cc1794b5d8b660fac2124623828a125c311806093d326c43b249e5842a01724eec1cd0419276642a869893ab1b4c374435986b2211a0a8c5af02a127461f08578939b048c42349c581c2033415d40eb8db21a842ab871500a603ac10849bf8c2615322adc57f0af218d42ad49bb8816055c03446b18d621c924dac6f30e3926c63898720935b055c3c6489d82ae2272133c78d047e1ae41be81f504cd26a635386dc933f000c023499b894205ba4cbc5590b2d188e35886228e8b057c3a2497f8c0e25fa0b1c16300d1264e1f8892c931b127c1f3498987fe01824c1c3c7009125fe0dd8dea918b0efc462492d877624b24bdc75506ba1ef24b9c557041925be0ff81c092d70b1430f435986b204024b3c21d00b513b60ea84ed035520160f9880492c3038c06782ba846f01a411b8dc092bb0b5c14c49558482)))) (q (q (ReplayFast.packedGroup 6 0x30dc32e8bff060a28ca7b0c2151ec124d67b98b85003e24d24cdc2ab055e09ec13f80fb13363a8a73ac2171e3d24d673a8a8316d6302449a8bb29ee7259c5fb4f6d84f609fc09e813f02862f0c7b68c0e9843246c09e827b04fe2f247b68c208f9b09f413c87cc9e3f07dc78f49f993f22f5273ac01717092ee61d683b116c927e64fc8bf71ee62e12541c023170927e64fc8bf704f63de45dc8f771766259c61b8bff18462a0c1758bc89507176c2e6827b1496085428c8c0915062fa25dccf7913f22ee45fb8dc704320fc44968e74977309ec74d8f5517713de67bc8bf694db0a0c1758a6c9ef325ac00c8b6a950713e45414f779d3630824fccbf705560abc25489f902d61e327bac23f081a15642d5859493f32fdc4b58f73170a27e45d9812300b20f3c75149f996d61354254840f05420abc03e80bb01ca13944fc4f7392d63dc600b8b6a9d37128474d4f6f80563d4a7b6c4a102053dae0118c6296f301cc1778b78872b13c41ca4f698a263d9e2288f6587760e7a7b1c1091a3537f610981f9052237f2458c3ef116137f604c800f1bf93d860fc8f1e88bf132c22f84ce9ebf38d43634f5d8a363d6e1dd854e8ab70fbc28585b50732112c2ad439987de0eec1cc4f418c963d027acc96b189d3d5e16781e29eab048c42b4f5387161b9a052c3bd01493d4626c84189db3227c0d788b6986f086476c4bbd840a30da5ddcbbd17760aea7a7c21904d5058e20581629e9b17440d54f4b840a260a7a4c0a711f9186630c84889e8f33cc0888cd89e8b22d471f85768823104452c4f098c26185c2e285d11e113d0e0d7869c93c3173c4f04d379a6e35aa50cca19141a19f450f4f4186d60c3a4aec99b02010c6e4ae81bc83eb0714478831a83d307d40f482ba989b0fdc62641d383a6075c15d4f3f949e098c5444f3d80e60474080414d829a03f269bcd6f09b2134c69b455b843615dc329855a9e770f046d24f398782100c26e8b5c9e6f3c742ca4f359a3a3ca2799c4d91b113cc61488dfd001e03640494f2f8a1a1f14776492b808a24ac0244f2d86aa165a795c2051c230f1c7084f2985763c742cb826f0cd2199c41e4f1d84723c7239cc27f0e713c9e1e184289e4b04944234f2386e2208a790c6170c26154a78fc27904fa06f2740c3c51d013c7611e82ba9e2f00c41a98f169e3736341354f17937e3c5a702c5b9080e38123cecedf000a00c43ce4f1986ee09ba78ac3c11e293c5e77581c09e2b13742164eeb84f23baa789c0331d6d3c461758ca48bd319b42f4441b8b3e106a787c6610f9e19e433f8ab49e1b0eb47864dc5859e3712209c4d308253c361d78c689e17084c1344f098a3215424aec60712b93c1e2ea86549e0b18542c9431b86360402781c3d7079e10a2780c4e108593bfe2dc8e5f8782397a408c0d110213bf6662811919693bee1098e8c9def0dec77b4ef991be040a77bc21304e13bd61ea83cd08553ace1488eb29de7146c2a84ef187c210fc3da4eef87a2165a06ec02b01ba2402776c0d9110106a61c781a900293a1616886208e7309e404b46638b423a12173c6630e72136a145c28b05cd050601181409dd70b4c15d4ee9878e369a20dc4d908353b7606a812901253b562c4858d0a993afe2cf8d669bff087c6ff4e6d8c321854264491380d60554206827905a61ae23dec805019601220fdce6d082d037606e81fa8e2b037c1e38049040e2402379c1f3078e201474886cb8c2612320a0c7bd0de61c52077c10b02821b2c35f80ee8e2b0074633444d889a244a379c7bd1d7e1bcc00e871518b93b2622c85de81df0bac077491380ea244a12ac5a304a93b160ef81c08e2b007438a4e518b4a362242ac43510a91c5638a8ca98052315a38acc6d0b46362c63683f7004e1c7c36c84370b46155c65285650e2a0ba43238491187e3b1463082eb129a311a615c5050bbd2f960e0800f01312536091894c8de71ef4379801d18552d567288b518e921d9a379c7bd195e3afc00e85a316aa2d441fb8e9d0aae1c7c38e86f3086e1b643878ec91b591ef63de8ca91daa00a45f24ca98f7a3afc6548bfa9da70f3c2624ca9984a324c11883f70b462dde20b8ed30e3d1ef65bb8ebf19523ba42068ed5078e00ac1c8804d0f7a17342ed86e71dba2f8a147c0d7051d3ba65bb8ca69dcf0cb40e04ca996ee32a460e8ed69dcb0d4c193837e9dc707fc3dc4ee1861617a203bc077002906261b684d903113b7e13c827d03813b7628c84f912c53b6e10f8ed89daf0f1c75c4b779d7e2ddc1e3840d1dad3b6609780569daf00ac02687bd0f461b9a5bbcb77195d031e0638071012932462d28e8496ef2ddc76a802919213b2e1e38de696ef3afc76a8b7696f304940804b7787ee168c74e871f00521c743878b7716f23b2a76ac1ff005630da769c6d912e53b460e08ecf89e236b2766c0a7057539de1e38e76828305047614ecb8db210dc2ab8dad0e2a3b262b2862d09e613dc1d283a7086a21544ee4ec78e6e1d1c4ee83a6872b11041ca4ec382161e9275fcebf075a306a74dc40b02be3a6c0814ebf9d7e0eb460b4ebf875a3afc7614ec5843e0a44097833a9d870ebc6334ebf87563ae475f48598aae2162760c36d09ae061a75fc3ad194d3af60f985210aa507f60f681fc9d7701dc0814eb9881a1ef275bc5211ba903c608580f08de3) (q (ReplayFast.packedGroup 6 0x16a42154a6580563a52375c13f13111b0e04f86f71bb1046e0bb811b0d861baa531c6851dc1275614289d503c9298616180830511276630784e713b128ee58a8b110cee2c1221dc43b14762ccc33e8b4a947719ec3498b3c88771a3c3468675166d02a605380a900d103d63368a92815b3c3c55c408b815a03d4045843a947337041ae806893d324a4023496f87da398249ac407085523b605d8c04915727a473e47fb86aa1d561a786448e9307e43e6469d87e2373a13ec27d0d3a3022374c27904fe1a6a0e2c21703f214340e246df84f209fc76e46dd803a009c5ac469d98462a0c05d83f31b96390412acdcf00b2047c5f48bc917fe09545d9458792d60502136c27b04f208641364573950229cc1828ab68ad30fc4285c11f00b10cd600f8053175604146dd4303877623b213ecc2307de142c455426d86f60cd212ac27b04f229b205dc30304da02ec49a8247081e0504608841916e6005c12a426d926a091c181840f0176050413e82790b4615a42b9841917c209b4352858703fe3b42136c0bb0ae624d41238303081e050420c826d07ba2f4c12a805319aa04147518bc28ae724d412a82470606103c05d814104f209fc2b9871f0d42014c00f8017020a2d645b28451013119763a486e88ae724d461d8b6a8ad3008412a4419809a3dba05dcb9d126a08cc05d41838e3a1a9c6cb40bb926a0c0c34e856903061b7c3508935048e0ab4155824505420e1c53280bb0831060e36e86a71b2e2e4205dc0bb126a0db40c18053171915a649a8247055a0aac1228a6904a609440ef84190ad224d4123830301760ab41558245149208ac13e827917ba1a4453585370381106649a857306da10645c84573926a2e9420cc3fb1ce21062181cbd50ae60c0c350871f07ee106426c8c268ae724d42d28c26807700ec00a430384aa0c0c49a824700a600840828be9044219722b4cc91184d0ece1f7850b0ae90c0e49a8bd517fe0d9c05d82470766089c15582a106fe09f413c83030eaa3642181c93517aa2ffc1b380bb048e0ecc11382ab05420dfc13d82790f3e36445378a7b0ad215bc2b98a8f12de0c0c17589350b4a02ec5c680530d421c7c3fd496f875623b45dc47fb97aa398c00b8b5b10d62dc23aac57112dd0ece49a8bd50766091c15582a106fe27e452643b3926a2f5412382ab05420dfc1b38a4c84ab02ec5c24127844214343fd40bb824e02ec49a8247081e0ecc3aa8255179a2f4c5c883f70ede1a9c51c871d17b2168c74e4255876609545f48a3984fa09e4111850d038509562078935048e02ec09383b30eaa28e41ed83f704aa30445fe8b970b460d9c1198f6d1351095613e827907ee28ec5d18b950b463a7438f8723086e1b846d6825509e23b1251dc3f70ede1a9c38e869d1d3928e65f08bef17260eb451343db84fa09e410f83da8eab012c150827b04f200ac37686e700b2016c1ea879b0f2e1d54772879f05fe28e40a08be11c3a2ff251ccdcb1c822f7a35ec3c70f45176e1b3879e876702ec0148c08824f02ec49a8247081e049c1d985db044a1af45b08b6516e605042d18b570466216235ec0bb024e1af22edcb6b05420ab449a8247024e08242ed8be8944f168c512c2331865176e0f08a36876724d405d81270bb6091c15582a106fe0ab410483b317a22f7c0f08a3d13f30db46b743b3926a02ec09385db05420ab4123820904f609e41d98367179a078451c82ff14750ece49a80bb024e176c12382ab05420dfc1568209076628f22edc24705560a841bf82ad0412176c2e6827916be2d845b18367149a289c6c88a8d0ae2146232ec2ab054209ec13c838706690ece0f08be8824f24d412382ab0542049c1bf80bb0bae17346e583b317a619745fe43b39b9624d4123840f055a0aac0a08245126a091c6e5840f02820aac150812706fe27e41d98b5f16c62d5c1b38f7293f324d4123840f02820aac150837f13f209ec13c8a6114c6299417f8c031a322e524fcc24705560a841bf85d70b9a08cc5c8865d1729049e13c827d043e06f40e189350a1a14fc29d82fd035a09e4093869d8b46308a093cabd0d3a29d205dc27d04f23d4c05d821f0a26070a05dc935048e3d4c1f88f1f055a0aac15780bb0056091409381671cf227e45e68b93177e08cc09f8a2493f33d4c78f80bb0056049c7bc8225126a3ddc4fc8025171e2e9c2ab83f7046604fc43949f9855a0aac15082af004a2eea093c127133525ce6cd897281772f5449a82471ea627e47bd82a1055a08245b58935055e0a847a989f901ca07844f780bb17653dee5d5801916c127e609789f89ef32fa47a984cd025e00945d94f77804a2ea27a9cf5317fd3dce1198a649ea722fc49a8bd5048e0aac150837f0bae173432ec3670cba364613d827914de29ec1828a92944f28f40d78a6e93f311446c8493597ee27e45ea8935144d3c7e0258f52944f289c5ce4bc188a23782513cbc1144e0424610c13f01852f065e08f71144d2f065138c210d3e2f044cd810500a52f060108bbf1e3e084c3a88bc098431a9c6108988944f2e145138bc91336048c7b98f7694ef020c53b4f779766009c6044f739cfe2ecc0128be8986f086409a4a27970a0aac15780e702ce289c083807d027e039c00c8b6b140604d410c8dc71e3e30240148be8944f04fc2eb85cd04f609e45148a271766) (ReplayFast.packedGroup 6 0x6b4397861b048e2822397c7c1026a06ec0bc8e5505ae120c57d872f0be22c344bf8ae28e5f04d40dd8179090611fc583846f15fe27946008b19095e395457d807d15b60d4c3978ad695b703546dc49e581aa27161588db88f8304d40dd82471caa0b5c13c8295053206b42e285e10bfa27940728375138a07a40e387c115c6371456e49e5878e05e209ac1d5032a023409a41d59292075404688db1cb507560bc82d703aa2b6a3e0c1ad048e096450441d585ae0a6430385fd0b8e171435a8295037605e44a4827903360dd40c8819503d218dc1798aa708de098c5688a3b1b0d06ee0dd810502f225243e081d50a72236c02b89e5154f396c07d88f1052927964a481d50b6a06ec3eb855301a2197c55389e519412a9e32f89e5154d2b4e0d381be83ab1f0408282d703aa22d42898ad3110a2e240118c0c95a70b5c3e081d50c0e0a6445a8089037604144a482d704f209ac1a88eeb01aa39e23e0c1bb020a252416b827903f20a546f585c500ae2bbc6c641d582f20754241854c83ab1f040ddc1050376075444280d5052907564a4825904c606ec1ba819103aa03542a94aa7802e31820eac10501fe18dc1eb83e10fc2165a0ddc10502f2252472a82d715a60f3c0ea810101120a5407288850376085c1e1869707e9075656983d1079a0f2c131825f154e041416b82790fae221414a88b5126226fc2a681d51e512b4e0828ad300b21f5a569c17905ae2b4c56dc3c701c92b4e082894905ae09e4044805915de2b4c5898eea954f013c02587d701aa013c025855395b633cc68b810d1941044668f8d6b0222329a0bcc2d7154e0a6406a89490aa6098c12e82d7154e37ac34a8885035a0a6413282471caa0d8c2dc88db1b72396c1aa8a4908e2120429b84c9073e281c52a8a2302f23cfa524ca371492296c69b8a50941328145088a09143634de0e48f57059e179c6e14d098c26185c2a84aa78aa6181c5538263011a015c4a488db1cb603543eb8a069627396c08081911cc6059a553c26504c6252472a82d7052a2a9c46d839f110a23c407d8a0715b635a40118ca093cb29741838a4a8aa727943038e550aa60a541cf808d0bfa180c2e2894904f2155412f8d8d0aee015c1aa8aef142e2c4a3b9c7731255154e4f285fd0aa52a9e0ca80e503ee36ac3e282150275279616b829901aa27922a9c1f90aaa154c0dd87c195fa09aa383cab9154e12dc516417982f21c1c69b87c102220eb468449e585ae0a6406c89e49d2314342aa49e59d2236e41a882d71bd627942aa81bb04d52c4e32f8d7916263a966b4864b1aed2c4e5898b170cea2c6a51dca3b1d4a1a1c3378b0a9d4b2c5c3468b0893cb252434a8db905ae0a641aa835113ca2bbc46d80891caa11c42408ad109923a941e5839b18d600746ba4ea586a20d5415a82791de2165a4f2c2d70d2a37ac4f28e9587963bba748c2d703f237aa73cc8850fae04040ed8e6387ae08da0b3c35302cd300630a83551dd52c063418d8695fb0d4430b81d91dd5059e0ed816695df0d4c1ba8e5b0fad2bb62e280d505312b6e56d8c7b021e320256dc1191e8d01ee14c85cb00f525765748aed0cee2bba0edc95d01f507560ea81db1cd525261a789491b712b4e5c48c01022e2f5a4a4c191032a398c1a78949108e0e224a4c3d707ba2522568cad115a62bf425b8b0a95a712cc2588b0095a32b4c56884af15b5398e16b834f0532171c17a4e61859e18120d9c1b31169212e06f884a9307037c4c14e4589c635aa716c04b1805387646282289a930fc46a44949879e2522475c3ff11d5384e1fd8e7119e93796206802b00d6010c0228a39015238b26ecc989156212c420a4dbd836a2f7242ec1ff1c2120b6026840d1b791b2e5af83e6876f0fb47024201876e0fa46d941ef81be217410081ef105a05640a98e910d961dca416c0df1cda068c41680429b9b0cac32f4db58db23c42033c0671b36082a688c3ed1a2135266e68de09a2310146f1477d9a920bac68844eb89d606aa2b3c5570ace1df41084d97825e37ea4a4c38905ea01cc25289489a330ac41518208983b0fb41e08db48d6326243588c4c98230fa41da8db498072d7c1f8840913192ffe1f0806294d30fac5344bef809201140178960931b0e2c4c686fc96bf0f445af4be9894a128c41a4bdf8b121322531c1af14c52f7616a8e3e8c3f028c0a38f5f0c3d2f661a9819302dd2f4e0da893087b30f5c1ec864497a3398c358891a979b246c3588ce29793044c6794bbf87da3c9a534c40514d12eee0f68f12975707b475b4ba784263792136c12d04d92e961f68e6686b301cc1ac4a618bea29825d1c40b1d592e5610b8ea497270b3c7224b9184fa30724a4c04f12912e3e31d83e6884b100c26e84248a2f03542288516971b12c46b648eb8b2e1644118851b11d525be270896e82ab01ac0aa86b896f304f40a284cb1ad92dce05c888096e3037c1e38e8296d70efc3bc4b639b96161a5afc55f0df92d6e094888496b339c420b4b57903e00c411f85af04763c6a5a5c3c51b652cf62c886b70fc12cde1e08db2962b0f0c6d24a7587d229d20bfc3b702fd05b60b68ab096233b9c0df4b0580060112546c005008929ee1f9850a8fef0ed43fb4a75876a384a3fbc4510fed29ce2528b78891311742444a6f9d5e18da536c2311c7129ae26f86c094d3))) (q (ReplayFast.packedGroup 6 0x18820f6c089007a0c84188832505fa296c52b8a5d0367295434188170e6a15fa0b3c1f70e75022601f803d06420c8c18882d70c2617f4044816701ca0a6c0c88373073e3bac0f688f101f6293c52b8a4b140e2944511839301d2346a0b3c03d064a00fc238834d06420c4403e8291073e293c5298a5714ba292c5288611086617ac13b862f072611246a68d770e4e13d43ab4089807e17f401e832105ae03643d8829a807f120c01f846f08fe0f1c01e837b05ae0394044832106460dc4188832505fa09e415f82b9162606cc0b3816b081608da3b8c59f11550ac61588386807f00f417e832506220c8423f846f007e0afe6008a5314ba292c52a8819102e297c3b884af057d00fe16b82b1007e0e1a2f0ca5d14b6205c2f588028367294c52e8a4b14b6294452a8a230c5e1a0c6cc8e4b1cad00fe01e8323064211fc237819101be035416b82b1107600fc20481b2807f0b5c01e8323064211fc23783250562064406a883b01be05cc15c81b309521324263863d093a09e401f8293185500fe14d85e114ba296c52a8683007d06ce15882d711c606cc17985c7053607b42908ed50f8a3752471cc6b002e32b241dcdff10ae017414d83cb079e171c26382f3036635d4414c0291aa12066341867116550b9e52e8a5b14be288c52a866d05cd205e52e8a4b14b6178c32647e586a61f945ec47ed9a320e1a0f5c1eb15a51f964b583868f6307fc39dc7c51b4d0f961f284e4846f0ae411b472f9ec634e2086ccb1021a341a30eca870d062a022beca2d0d0628ca2bbca150abb1a0c50d4507879a0f7c2be434d807a0c9419085a70aed0b9e31584b3069a0b9a176c34705d9136e726877687430c1c326403f8c3a1cec26d403d807a00fc16b8dc8869320a43d88014867b205c40c801482f30f5470c41319c6a393a01fc03d007e1f9435a41199422179c50d40e7805620ea01fc03f0aba04c408c817906a630044a48e5505ae238c4bf89390fda0cf45758ad5161e2be45868b0309660d24073433d8fda24e401f855d026204640bc83531802252472a83a1067a2574283861b0e5e2c1a19ece55023200fc2ae81310fda0cf41d0c5e50be22bea19ece55129230040bc8353023200fc2ae813112721fb419e8a0b0742286c0738a1e867b2bdc2f883a10679141e58d85071612039c58b47ed85ae00f43f64939807a0dfa073c67701cd238e08c803f0aba04c450347ed8bfa0a643f2c0d507090d262f385ed162d0afe15f83488263065409847c19c46187e16781c903c917261678d9e8abb0b5c2e4855d1c7e243c32f45c9823205e41a98c01007a0e140ca819b05ae035414c85fd00b2075c50a8a1d0b92186e3418671163117261d08d868a3b35ac1d88c5e8a0f2c2456c84b3163500fe0bc8353007a252401f83e10a0d00fe0bc8353007a252401f83cf0a0f141c07f403f807a00fc283c195070900fe01e837f02f20d4c08c8c01007e0e8650a8a030966287a01fc03f129205e41a980ff01f60b5c72d82990c0e17f472a8079094a0ad413c82950a0e1ad431b8119142e286c50a8a1d0d0635ea19ecb0715d22c2c073c61d0a3a0d2201fc94902f20d4c16b8e5b0532181c2fe85e1052a1ad40738119180200f4237803f0afa06d41c28353067a05cc0cd8ad1143628545098a03143a281434182cf0c3d00fe4a4817906a611bc16b8e5b053217f435a8119180200f401f83a101c900fe16b8e5b0532181c01f8059045a2a9a1d0c3530336016450a8a1d045a279208cc03d02320dfe0cd8384823300f408c8384834f35a469c810b1a350466082817906a60ad40d38c01007a252472a82d704f2035414a82990c0e0e8407d80ff127218dc00183d7079e238c02c837f0b92109c23781b31ada32b408c8d028b93186c67e8d03196a1724683461b8f823bf408c861a8f8332b46588ca3194e06cc269846f152d186e6b78d6d1ad61726269823314cd0e8608282950aa6243c66f805907961ea40eb83a10b921f0430d87ed19891f066878d1e8c37075c30d8d231a423494383c4d31c25186e0eb83cf0796043c6b78d6d16f2134c51645c999b233f46818cb51a0a125c1fd886287433564677810f1a290dfe6ac8cef023232720ebc3cb079e132a0d9c707036628d42578a2a83ab1f946b641b3896212cc557417985ae00f40bc41a7807a0b5c1a8817986fe2bb4775407b9282091201ec2d702f207541d083d3079a01ec241803d0366075c2e482b1034e2b6c14a41a78b920e840ea807b007a0f341e981a7002917261d08179007a120c1e683d3048e395430d826304ca17240d68a488b930b5c14a8deb1cd617240d5461b98023a541d041d784ba096c57e854c8377064409ac35302d500f61d083d1079600f412e8d1d03ad00f60bc8135007a06b430d84830376091c72a8a08807b0a5406a89c505ae37ac2e281d702f200f41d083cb11b61ea401a41d786a2075c775461b82f20e8409a82d704ca097c02b81f91e8a0eec1e083f480f70b5c044807a82cf06440b343a18742098c30d8c3d12621f0409a81bb02f211fc46d846f01aa36e41aa8ae515c227962648ad116022b8a45ac67716351cbe3368b0a87431f0472a82d70c3622d41d08c3d126204d40dd817911b611fc23780d501b236e41aa8a3b15a21324638801d1af5186e0fc87c101aa3a1c72a81bb026a) (q (ReplayFast.packedGroup 6 0xa9c151816e82ef02140bb4657825e385a329c3df079a0894326c57b0c0f19443298784852b180c14c408d811a0a520f7c3bd09be07ba0b3c1f702ce2a3402481bd0c0e1a522f2c4090e162ffc2f2426d87d216e413646378a263d9230ecd0b119d17961d6870b0e1a1b0439084d1189901e603c8ef882d728e40b545e1878a17761f68db28b9310345ab45bf9b8e30dc42b457d847e2eec20685af03f2207c3d4826f000a3c5a2bbc3550fc1149e1c18e2f069e03fa27ac29117c9136e1ae887a89630d747664457837e24c2223c49f098910d61988e14819b0c8c747400d801a0b740668e06882317f442242d981ee177205ac5fd05b20a6a057c0b5015d0f6e19283808773025404b8291026d032e065802f005a1ef2065c043008a07cc06543a184fe30241c8c39117ee34445414391982e2a0c05d834d0dbe1b721a6c34d10562fda1a6cbf701760d3460b83c3174a2e121a6c27f0046302213fcbf704fe0d2e1dc82e790560b9a19ac4030fe109fe5fb82550e9209fa173c0bb182d09fe00b802116c109b61da8db684ab09545c28d11182d095605d8b8507e209b47b0825484e707dc4254253832601a20f8c4650735076e1b48252831b09e413f8dba828f36b4223876c82631f1c08cc6790f7d04362c38419180902460968856811316742d785a70b5a0224086813101222fdc08c8391177228945ce41198b3a169c2d68089021a04c4048814717720ab41578118828f16bc0488bf7055a0abc0a38119172d051e2ce8a24823300d478f40918176169c2d68b910b5e16740a0871b0122051c42b8dc71cd204620a3cc1317862ee460783f70aae134c24b89b4812302ec20685ad0b4e16bc0a082ab0542055c74c85890122137c0eb805b00b204b41c08229034639a4238846f18262ee47878a9e8123175c2e68655099e2f7c1e7805b00b204b40c082291cd20242098c5ad182d04365c88c1704e63dc45a78b5307ee0ec445587650aae1c7c38e8cbd086e1b64430870f13ba139c6ef862d074a1d1c2f584350e6d02262d385ad172216bc2ce808903fe1f3476f8539021a04c42c3872d11d904c60ff8edf09e21f34098814704662dd40118b96828f051c5c080231809051e1fb814700463a747388b74828f2e5c42084471b5904c65bd802317e104360ff85d70b9a0f6c32b82a105560e044c180bb17e6307c0868d6a8123304c5f8810d17f902262d685a70b5e022404885870056233420c88ed0dda38a40c68058823304b4114409181222fda086c3691b2102465c880fb173902262d385ad172216bc2ce809117e6022420c80fb17310246086822b01220134015878f0dcd0246048869f0d4e2e743b78bf6821b2e445bd810d01f62dd2086c58708322df207dc23312e61dba048c0bb04f209fc010833481132e445f98be3180a050442c8233173100fe261836101660bcc2ea845c807b0d2c04f8c28801b00f4190832301120b5c00680e5012204c42088311064a29445038a5d1496296c08c85e710060e82006c03d06420c8c02b803d032204c4208803f01aa0034232832506420c4419183731c620bf407d810d023329741a68a5a821b05cc0868d250c6e03fc3f082e681f703ec2bb8a1c801b00fc06a8e31007a06440b9813108220c841918311064a0bf4503800d15022a1453f8a290c3a12c40868d250c6e361a006c00d144228c4519857d059e115a006c0e9068e04640a3800d156d0466556800d8c5e03a417686fb1c6a003455a8ab714820b3c2f18620801b0d1c0a38a3f15562ab416786830019022606f808881f728445028a1d0232286c505864d0e6a1722044c4f5007a07c414884db007e0c84191831100ae02241a9835506a2076c00180fa83b7015c0228527088603fc1eb83e10b35022616b8089007a0c8c19081f100ae13d414883110886076c0018ee88aff0e341c5845289eb00f41908323140d02264b58089070d07c601f82d701b231020e8c6450f0904c601f81311c62036401f813105ae06e40cd87ed03e20b5c0988279007a00fc0dc819b0fda0dc40e8825b0a7630042c9446b8cda291a07dc0fb088504c601e8321064604c450341bb86a209741c34131807a0c841928a5d0262104401e832114b504c601e83210622292c098803d064228dc31785ed007a0bf40dd82ed0df638d40f6c2cf0c4106ee01e832105fa06ec0f68a5e837700f419082d70376288a098c477082200f41908311163e2c9c59082cf0c5e11ac594866d026111ae23b803d06220c84590827708222c9c30582fd05ae300423581bb038e2c9458e834705da028c378413188ee00f418883211642104459385e3074204c43bb41bb86aa066c25f87e505e606ec53980e489b700fc06c8e3088af178c26d864c88931cbc65140e781ce328a221c75b190231ec0838c8c8823120401f84830a6e00f41908325085a297452a8a5908221a1c6c141b38b42167c6b0403f807e11ec0d94147814612c40a386c70d8a1cc437c84570b7e0bb20d9c03d0642296c52b832514ba00fc18882fd08ee06ca1a6c68314a90afe6578ca309f232620f6c5ed0c5e0b3c3368e3681cf33dc0898d3881130d4c1a880e6807f07b4044803f007a0c84188832505fa0b5c0cd8a5b149e295c52e8a510bca0e4c2f0866d0d02297c52c846b1c0e294c1328433146e110c16787630ec2) (ReplayFast.packedGroup 6 0x15bc46042ff93be15bc46340cd819a279213dc3df079a151429f8574844f35741198cc6819b09ec04688e700f603341e6805b11ce02341c5856f044e1e7c1b48d5c844f0e2c6ab879f011a0e2c1b68d330f76023434985a5049a391446b40cd87ba0e2c0088227140624e445388c117ba1a4433c88b3118e0d6c6d088a3020603343be8021193d09ee03d82ff0a1a02341ef83cd0a3a0d6c13d808d00261c2431c82b50f0a38542fb81c30ade275217fc07b11ce02342a0850d07be0f342a385791b7a0bfa2d9c3d50a6a265c6d08b5c85ff0e2c3cf87bb0f261e6c3cb824d05fe355a2a3c56f0f1d150628683df079a14762ba8545129101ee473808d07be0f741e6838b071a1e2c16d8541127201ec1c08385056a0aac1aa834f0c8a14042ba85b30a8e15144a08a0703fe06d428e87c30f360c143cb4a07879a001c1138d1900b2065402149e587be0f341ea85a70b2a14a42ba407b93ca1e2c2a0893906260b6c473808d07be0f741e6838d00f60e1c15583550c8a14042d3857480f70f7c1e6800707aa0dcc2d385750a7e14a442285950326073c03d49e587aa185c30a85ba92730f7c1e6857b0a76141a2a0c78b05b6239c04689e507020ca42d38a030ac20f7c1e6838b07aa15e42a089390c0e10a44e24a0387be0f342a2853f0af127961ea835106aa169c4cb49d58f761efc33a87c6938b09f460249b58c2a260e319878492ff0f7c1ea87cd05b606ec2cd495d810633924a4c7c30f7e1a143cf494192da25c433689748f131e2446841bd8a7e06f249ec93312da1a144b849398c2a200a473c5b507be0f5468e838b12720234473821d1945239e12383a107be0f342da857b071a15e4280863307aa16ec29288e692730f7c1e6889300420e2c6a648e787be0f341c68579100618cc28048e39ae2136469c47fb87be0f7416f87fb07051ab635689db13ae1a144a548978cae1eea42cc83b071621646314845908a26bc4d98681135521ee41b882f0d0220ca42cc38b076235c2422c84513b61a344f148458d0e1a0c4eb483b92be25c434389688ca7194c41748198dee277c33c89d69007231c45e867511811bde37b867d0d1e279a3ffc7ff0cfa1a244f547ff93be19cc4ed476b8b6a1eea37bc9570cea253a368c67d0f8d1ab635689530d02253a356c68f0d12278a32bc7bf0d021f0a329c6530d021a244198199129d194e41b89e303321a3c4a945db9b6a1aa22dec013000e00443d6408d811a008c3ff459987ba1ab2046c08d196105f600e8c6e811b02340be8d8286170f3402d805912ce38aa16cc3cd00b505f616c817d0b7a0f3402d80591c561e7a0bec30b02fa0f342cc8d6f0cae31bc00c8d068b331ffc2de8df31ace0d9c0be8c55075e0f043d1430b8d7a1ffa16cc3cd07aa378a0bec3d50b5a2efa046c5db1ace259c2ed8d67079a1d6404640cd914e0bfc44f408d8bb6359c2de83cd00b6016410c8d6f011a0b64401879b0f3e0334368408d8bb6359c32983cd00b608646b7830b0f2601643c3817d0f3616643cf826304be1eec3c581c9011a1b463cb83050da10236498808d187a1efc3bf87c30c160b3c5c986f70ed516660bd82ff103105f62de85db1ace194c1e6805b043235bc185840f06b616640be879e90331dfc04687968b330f3402d821906b60f7c1ea82630b2d05f63c383dd0026001c1ea801102fa05ec3d683e50efd0c2e1e6805b0432016412c879f10061e1c0bd877f011a1e5c17f830b0f3616643e14803879a016416c879b06021b4632f87c28ca716f41c58d3d0bb6359c1e680290eb234ba2edc5bd1a8a1ffc2ed83ad0da235bc4018653102f0f3402d832700b1200e2ed83ad0da235bc1e6805b00b21e8c199832d0a72151c2a187c30f2e1ecc3c58a630f7d1b4612385bd05fa0d9c1c28653926614e42a3852d0a86250c43b8947129e2d5434c45db8f7616f43688d450b7a091c05d864d0ca60e142ed8d6e8da3168c6c4464d87be0f5468e403d839200f436881e284370f7c1e6821b0c991af60148d548b7b16f46c18803102e1af46374817803a1ffa401c5bd0716200c78683b118c9200e00388968b7b0f341ea84e30b791ffe1c58d78832f0a9c0cb47a581f63272356c01101fa0c74081406187fa050c03084138d5a1e920a4c1491d750fe61fc84128f63007c67b475b8f621d6c08b811518f5100e201842d085611b476944b185c212c23f8c6330ffd1fb6041870c8fcb18cc19588888f9b0b6c1328e068f7b0c94169825d1209133610f84cc8f633aa4646478991ce1a14472475b8eb62f24650475b9d52321a03bc04f005a01da3abc4bf09c91d261a983510f511d1e2f386208687027c1a18c288e6f0d4412d8386861b0b0c03f85ef061a1e2205ec0a101791cd61978dbc8e63363c029472f99b2007c6404727900a0f1c67c4721927a01ba386c2c31c85068604081a084af021404087dc820f095c00f810719111c2e2f981af13a9041e0838c7c8def027c37b411b81d2046a37cc2d306420e0208dc07f0bde0c3408d41d98b2207642cb41e78682072416381e68b7715642d3859089ff123c24386251d9108361198557041a366c3b644fd89fa16ec27f46f18786138c2d6842c8ddb0f5c1e784268963073c25846df96862d143428b308dbb0efc66946c78b4e2f3a362c5ad1cbd1b062cf8d248d2b))))) (q (q (q (ReplayFast.packedGroup 6 0x197c03d4511864a36fa03dc07b05a60314284838306421e3a284c3df07aa14061a88f2c80f7023432b807b018a094c280433587820cd2280c613011a0f7c1ee838b11da238c2de84e50c4a1e143fd83150cca191227dc123024a0e0c717834f1d5d01ee280807b018a0234422827b09f51406214808d018a14040088509013211ec14488448a1310a4046838b09f6041c41b868709022092280c429011a0e2c008809309f601ec0838837101e1f2c343882508ea20740418cf680f70b7c30983df07ba0f341ea8ea30a4e1e6403d44fb88520314046838b01ce21ea214c3cd00b103160628181085105d607481751a1910a606284fb09fa0e1404683dd00221e3c715832106260ca4080842889f713ec27ec2630f1d13ee06282df037614ac703817883030f3440b805b0237098c1c240c5818a0b7c295878f04c6046c40b85c1120a05e208dc78f00de0314131822d002614dc2a28ddc818b1e3c03780c50cbe0314131806f011a0f341c58013071a046c0c08355017e0e0437c82dd045a373c11481c10a721444707411b871635dc1e6800706fe066402c8e290f86192c64f801718bd03160b9806f011a0c841938313065203140c9819b0f7e1e0c3e1879b0f2e1dfc3c382c502350316008832706520c841b9826301120e2c00381810c2a162440b82450456024c5d580c488530e2c00887bf0f861e0c33681070f8e024c16e8e06861b12fc33542898716091413dc011012611dc04c4253879a0f5477a847d0851092e76c8868848b1ec46514181830209144db866d1365091633b868313d506064f189e70ce226ba066c00707aa094a037c5a700dd01ee312878480df09ec473856107be0f341c583d500f615d406682df0a7a01bc15589c51cca0e1a037c3df079a01ec2ba8509019a09ec16f853d0c2615ec03781df11ce02341ee83d50f0a092c18986451c0e39941228859064212040c0424b85be0f7c1ee85c10eaa0e020c0c2df07be0f7419383130c8a381c0b981930f861e5c3bf878305121e1a066c3df079a01ec2ba85090a1a09ec473808d071a211412580cd030219342804181811a211418683851bd6066c0c040cd84f601bc0ef88e70716001c15580cd070e066c020430d87be0f342bd8313064e0c84046884507ba19141aa838702e6066c0c9865713b6241c3fa882f10b60a2604f830c84970f7c1e6857b04f6239c046838b07aa004415482a105ba0b4c3c28181064e08941bc87990126041c43d4181811a21141ee83cd00220e140c0819301fa024c02c85530ca501ee3c7827b11ce0f7c1ea832900f60b7c2e089050b2d01ee473827b065201bc0ef85710ac202341ea854d00f6265c1a889050df20af416e85470496271c4de86751381092e1c5838d035e17cc27e87430e320dbc3b0828900fa092c27d85498c02114a2a3c907121619d448844fb930a260433a898a8497020c31087f880f701bc0ef857104f60ca427d88e7071600441aa86330b1a1be41c0807b05ba222404b8549049626f448387f50a8e26022a4c011012e0e2c46c88cb0fb223542a3c1af12b909ee13d879e8a3b1474356853d12d1147629c8537127909ee13d84fb91ce0e2c6ae4479879227ac33f89b287931a2c33989b684f701bc12785a70f75093634287be848b001c62d40cd97e22d940f08be080f7004c28681c080df239c2b0808d07160f54037824d0a3a01ec30985f7019a11d423c8b5d138a1e14319824504f6220a122c3d50a8d033612280cd10fa15142a48533130225644be8693074625e42348976848b17dc309801304f2181c3c289310c6614341228457113215bc33e888e848b2f4c50140cd8c26189c2fb838b07aa03342998a03048a0f243c286330b750f265f8836917f909160e785610716181c11082ab138a08241e48244819b184c1c5801110e209ec44184810fa2025c04180cd06d233b213dc6930cfe223c2c48898819b0e2c6788bad0c0d01ee28e824d00de158404683df079a09ec03d85890b1a0d7c2bc854d0a962d9c39a84a9019a0b2c348868f1356368425e885b132a028c30284731301033625489c113ae272c485869309ce17cc4d784fb1b4212f439f885f1332376c239873d130901ee13d851d00f6023437b85a707be0f342bc80cd13ad09ee28e824d00f602342b58819049a01bc2b0838b071a18541af863316ce09ec280451d80f6147445345b385a239ea28ec07b10ee093404683d50ade252c28e86f70a8f14cc2dd4541874624ea28ec07b049a21dc39a88ef0ae2250c2f9806f0ac20e2c30a858d06be18cc4a38b6709ce13ec38c8761188a253c2fb878504f73ce44e2424d80f60234126827b0b4e1ab217fc9e70ce6278a126c07b011a0bfc43b406f80f602340378877049a0bfe44a868905fd093604688e700f601bc43b851d0c2621b41c585f70a82223c33e824d11322fc44c1454180de15bc434451d90ee224434782ff8b4e223a066c6850cf227ac2b789de80df01ec04680cd00de234417f827b0f110bfe04682ff11d218541ef83d50c0e022447085950d1e14cc47242ff8cfa19e4470854511c901be066807b011a0f7c1ea89e500de0bfc2a2859680df239c1c5800707aa185428e860700de2fc41198b9685ff1bdc17f85a7129514762b083df07160f5430a86070b4e16542d989c485ff1bdc17f867913ae) (q (ReplayFast.packedGroup 6 0xf4046895300ba19bc23a894b126e14dc23e8943072624ca01fc03d011a0d8c01f86610ce6017417f87ff08fa11d429b8971130e0e4c4e1403f8f86023401f80a108f2162438440a1807e093401e84750142079c23e85890601079e050808d0d1200f412b864c8143023434483630a4a14dc4e48469132a0e8c28e403f849a0234344803d058e00fc23a828901421ffc23e8537060102860468689007a0f7c1ea8469061a1504314848108fa028429285370b290286050896910f225644b1895b122e160c2f6843304ee27644b240a184ae160c0f3839311b2221c4dc87ef1322028449041e791aa21f44be87e712ee2464050c2490c1e00e405081e6851311f42a2828912d10c064ba89c70726262a01fc08d0d1611e401f898f011a1c2429585430d590b1e126808d0d160b1c38488d710a615144418249011a1c2423c838f071a14ac2a189a712be183c18b847b0bf61fac6fc809f007224740f3c27703cd0b1e303824d011a1a241c7838d0ffe238442d847508d20d044c089950c22194c4de853f0bf2223c2408df9058e072412487f5124e05ec13b830106861c12329c08d0d1200f41c9864d88fa25a2303c24d0ae311f43d18475007a1e9c1c985370f6515061b08d94862f00f4046870912f214dc1c989a2851300f429f854504af26f41c98980848b23fc04289788387095c47b807f0fcd01be4c08085120d017623c895712a619c449f403d8c0e00f43298571020a004439e403d8ca615c4082803d00de02341e6838b0386197c197805d048a193414488a70cfe22ca144c01109020c5a0e1c289011a070c2a086530ffe14ac2a189eb12e2273c33f89b308d20f261d1899c851302340e1854105120f222a0c1c3007a02344ab89530ce20a2449f41c38ca615c4082803d011a0f741c7838b071a004439a86f712a6070c2fe8df902022454144893f0d0e346c4a580e90a8614ac4248933128e00fc2a041c38ca615c4082801103861cf67238098838700f439a86f711de254c3298571020a01bc046838f07160e3475283371bf217ec0e189368e6b194c037807a8def194c2b8810500221bdc39a847b0132181a39ac571020a1bdc00880930c0d1bde3298571020a02341c5801105121c2429585430e6a1cf4122809508c61bda39ec571020a10a239ac653011a11c437bc6f7133a25c438cc3a3139d1c2638489db0d2626ca384c6890d1626aa37bc68b131e1ab64af865b8746269a05ac0b51c2e1042144c6530ae204141e68011090211d404a80b50822385c14446578c0626d2329c08d0af200f44a445f387ba0044080830d01f90bfe17f86850cf227aa2bcc5f30af201bc01e808d0cbe0cbc3268679114d193613c8603136a0cbc46345798af2181a2ddc6150c6602243c245798ae2041400880990c0200f4037808d0caa09ec31985bb0af224fa303c6070ae118e60a7866a8c0f04141e6838b00b20912302c843010a213a2f9c08d0ae200f44a785f3020a01bc1c5838d0cbe181430084530c0e09ea302c06f0cbe15c43028607865e2302302c985020a00444858099010a0e2c67b45f3820a0e2c00885bb135e185431985f301121e1430086030132261448581c3810a33da0dec013037a070a2f9c6930d22275a2ddc5bb136e19e44d745bb8d2219fc4f345798cee255a2b8c571007a1e7a2b8c7830716023403785711d4a15e4196824d0b76084c6ae836d1a7204ac10f8244838315140e0424d849a02322ddc38b011a01bc6a6868b0d12041c2dd89ab137a241c2348995035e223c23e853312d217061d189c88b7701bc083808d0d160e2c6a685450b1a14ac2a185bb035e220c4458879074611a443f45bb91fe240c47983a308d223ea2c6c9a30a56150c4dc8963074611a44c84579811a1a2c34485bb0af2163445e838b1a9a01bc083800710d222cc76c8481016a3b2c2a187d518c600e445445bb871602340378ea50d161a143448647007a004c2dd8b110a3a23040098c7f0a4a26ac4e48469074626522ddc08d0d1215e42c6c545117915e60468685118115c63c187c300de197c199878e859b001c1ea85891b81041e1c7838b0bf21462062c38f0716146429f8e9680f717dc6fa403d807a01ec2b88199020e01bc046838b0cbe3a9441b403d820e01ec2b88199002203141aa83cd00b2066c1c5803d07020b4c0498244807b01ec2b8819900220f740c980fd020e031417b83cd00b2066c037838b048e15e43c7879b0f261e1c3bf825f045e09dc074878b035a2f14166803c8af309643c740c5820e01bc32f807b0ae2066400883dd032603f41e680590336041c062806f011a0e2c75289db106e27ac2a98675012a11d44f145718af215c408380c500de02341c5865f1d4a276c4d9867b13d515e6062810700de023432f88448ae3041c03787f1011a0e2c75287c28a9718541ee8013000e0f5400884c7016e37dc15d8d8d0cb5041e03d806f011a0dec083838b1aba16846bb45478bf615fa18bc47501290a261c5824484a7023400880930132066c23d884480f701ec083c0c50f7501ee037807b0cbe094c03d80c500de02341ee838b0022205c194831706560c940808803100e18cc0838d9d0131094e14480c504a51446194878e851301ec062808d0716142428883dd0022151c18b832b08520404471828907161124412454780de) (ReplayFast.packedGroup 6 0x1efc2f182cf01d207240838e07070a0b4c3bf86210ec237a417e87970f1e1c34193807f0f05041e1238c790efd03a62f180e9048e09743ec88dd039631e2074c2cf0bc6381c1c282d305fa162446587d90c421d8444d8de9064e1c3403f880a816b0224020803f001a017401e808d016a279c18089c7128222642f180e9037623a40e481071222182423b80a10ffa0e1c1238c78820f06bc083811b88ee1ff2083c5b300721f02074c9c713ce226416e82d30ffa24442d98039035e1d9c2a886d30b0a187c47440b581d200fc0068041070a0bf405a82d30f7e1e2c3d98f430f2d03a627e803e813f02f401e4041807a027c23a8041018b14dc23e80bc8083027c23a803f05be184c006805d007a01043fd838305560d543c285f908fa0c02020c09f08fa027c23a805d007a010454f83010a4a11a44e983a313410106006803f013e0b7c7038613007a091c1c8821b01d211d40838259017a027c01f8355001a17e40628c430be601043c141078c26091c1c8821b04d6084c08380bc81d311d401e853f017b1ecc3d183930f4d027e0468013000e00440c7809f0a861e8a04fc03f05be0eac04f80e90a6e0224309803f001a017401e83df07ba0c0448885fb017a0742074c03f001a02d627e8e06813f0eac01f82df001a14dc02e803d013e11041c980b50601027e1d5803f05be003429b805d007a027c23d83011c0e098c456409f807e0b7c006805d01d2027c3fe8e0704c61f52074c3ab0a6e0224309803d071e171c2fd830109fe20f204fc03f05be00340dd85370112184c02e85450f0a14ac3fd82fd0f16027c4e380b59c0e098c45b409f858600e4385806f8392072c46e4041879a004423a8481012a02d4221400d807e079c00684750082027403785d709be20f204ec05d0f8d01be1bd837305fa0664008847503360f740c980fd05be184c0038469016e0aec0e382fb0f3601bc37c878e80df004404a83dd01fa01bc42187dd101e068447b406f802202541e6805907ba03f4037872f01d21e1a037c277103a20043e58821068e0b0c04f87ed0c221b8a020c1990022066c04a83cd00b20f740c980fd09a2154c0f1400d83ce01741ee838d07aa003415982ab06aa0d4c1a780a106e626dc4978865099617f422e891113420c145c6400d8082079c16f805d011a0f341c0800d0bae022412b883d066a01bc193824480df02242e682790dd215fc0ee882f00de2eca006c04103ce0b7c1c08011032a003419386f90e7a205c19381e70a8e004418983dd020214dc17e8041007a004c003811b0ac206444078349102620742f7862f0726193c19e8777090602743f687ca83230f341ea872f0a86109c0de801f0386329c0c883ad0c0a03a448b41bd804631ea08dc53700260704115400d83ce0b6429b8507007a003419181bd116e0e2c01182be801b01740f380410a6e046c16f861307be0f740098011067617f42a2852b0a861e140df86450536003404a88b91152118c1d188ae8237004446386390235091604688b30d0e22f20eec687104a091467e85a519dd06560468013000e00440c7c7bb0d0e1eb2020c1e705be017401e808d000e091c1ba837b0722077412b824905b210a44b3825f032a063c77a8041049a20ec236854a84a7054c2c7424983ba079c1ef83cd07aa092412c85950a4a15d40f381dd04920dec4158274849307741bd8253049109d601e808d07be0f5412c85951dea0934298883a84af277c34389b684a70f7c1e6857b03ce00f4046801303f220ac77f81bf0a7a20ec126c24d0c960ebc636424d875a35aa124c03d048e0e441bd837503ce0b7c02e83dd002224c4463835b049206540c78103049a118c2a5424d80221f7a124c37b00ba07740f38931118e0d6c129824883bb00f4123839106f60dd40f382df0c2601741ee8013000e004429b826304ba09940df82d908ae093412b818f118e14ac1ad81dd02060aec05b84630fbd095e00888fd04920d6c463424987ba00440808248849b079c29b837b0026098c132845705b206440ca81e707ba004407e819f08f60264124c553100d00fe01f879e83cf00fc3cf808d0f7e1a0c02e8013000e00443d6808d0d06078c08283dd0022064c0cd80fd0f0e1f1c3bf81e702361e6a0f3c08d0d021eec13b862f060e0d1c17686fb053e160c2c487b7039a1e4a0f1c5bd03321e0a08dc35505f5017602e87c3011a19b43df40bd85a60d3c188838281430f7c1ee82b5069e074202ec08d00ba028423a80bd023600f4234847d133a25c41c989c30a4a1c6208dc08d0cde01740508475007a11a423e899512d2095c29285c0817b261c3378980814302843378671135502864ed867b136501762a1853700ba270c01e89710726261c29584630792273a02ec537011a19c42c68543011a19c402e80a1017a25e4231898f0a56196a05ec47508d225dc1d1852b12f902864af847512b1017604686710112017416f8661007a11041c9895f0a5615144b28879023623cc050846912b502860d782c103960234338803d0726257c2f5862b086602f41b786d501420a140f187e305fa091c1bf411b8c260f7c1ee8011090217f43c28645069e0c446218095082102f6273860d0e96170c729827504ee234c479891704ba0c4448240a1807a0e4c1b786bb0fda02f445482fd02e6046a02ec661007e))) (q (ReplayFast.packedGroup 6 0xf9c1f883bb0dfa20e431e892481470cbc71f409f880e39ba046c00700e6253407e835902de1a5405380b112120a5c04940858ce619e4561407d8d2a3d240b7403d800e1f845c782f280270c6472a401187ee31344d883a6801b17dc32a4007800e027c2b880110f4e001c044800d0c0226d405f813101190046220803d0022027c009848100fa02f2009c011013e004c234808500fa110405f803d011a1ecc18083930cf225b2042c09f001a0e34319872a80fb02fc0468119000e00342ff80a2802700442208007013e03142454011817e027c23e846708fe004416482cb0ff100460068011002617fc3d94013817e001c04680130cf214e44e04013800e022400689b50a72271a008c007001a0044009808501061f2c08d87d48027004403e84f1000e003400980cd12161fe430180811066046c1988295053a0b540df40cd817e023433c8175011a02fc33c80cc82eb001c044800d0fba195c3fe40cd801a02043e387830f2e18cc21a4011800e022400680110f7e05d406689b482eb023405f86790f8d041e1978e1e80231efc2f880bf000e003431087611bd21d8c72c8309031e208408d88ae800f023404f8007001a00440ba879f0f761e5c083868f1b421efc3c384750bee12043d389b50efe025c155808302f62d9c26f8ba882eb003413c8603136a041e04680070f3e1b443dd40b58c26186204fc08d000e02d43cf809f0f5d02d600685f7016a1eba066c6030f2d02fe003879e816b001c3cf800d0d2619fc3dd80a38b761f1a04fc6910f7d001e05180cd016a0b4c1c080a3001a02d416981750f8e1ad406680070f4e027c3c183cd00b20f741c683d505660d4c1ac845f0f0e11740c987aa816b02d400680070f4e180404f80be819b02d400680070f4e180404f8325017f0e2c1c680110d36114a05ac00d014614441c240a3848e003401e8391016a18044da87c7020e0f54066826504c6091c01e8391001a02d430089b50146023404f838f00260e3400886770f7e184c29b847b08c631fc2ef8447187a092c049877f017e1e5c3c1807f19d5041e05187ae819b0334051808d02ee1eba066c247007a0e4400680b50c0226d43e340a3800e1e9c04f800d07be0f341c5838d0c02114c13d8325187a224c32f409f801a004419580a302f202340668dcd013e0c2c0838c431b720e0c04b82df0fca1f1c3df86750ed5033606687ae82f3028c2b6800c820f0cac1ee834f06a63aba066c107019a028c006832b016a04dc300857f07ba023427d867705be1efa0bbc67b0f75041e006832b000e1f1c31988890f4d0336051800d06560f3402d80b50c02060408380cd0f8d041e7058384819b1eec33d808c816b001c3d340a3814600341958105000e1e9c0f187bb011a19ec44486330f8d028e006832b1c3e1e3a04fc00d065606646e6830b0275001e04f800d071e004c1c680070022023405a86150c660d5405187ad020e1eec066868d0bbe17dc3df4107801a18cc30a838f071a02242c185df0f6e17fc2fb86030f661efc3cb869916a23112051c00d016a36843c38c590f56028c1aa8b67095218cc30a809f071e0e3406685df0bee39843df40cd807a00341508391048e14441c040b5807a023422083df07aa1f1c06687af016a1eec33a87bf08fa02f42928590816b110406687af007a027c006838f071603143df82cf020e17fc2b585190a72148c0d687a30f6e02d40e587670da60ebc0f24107888203343d7803d0f6602f40bb8793020e394c29687b6820f110406287bf001a26943af81070f1e1dfc131832906fd05de22080c50f7e027c2f381df001a09741a887bd03361e5c0d0877f14c2386c74240c5818a00f2066c03d011a19dc33d87bf0f7614dc2a180bc817f06440ca409f8f16003404f80890a5e15144bf808d0f7e033405f89b4819b1f1c0bc8677050e03343d7409f8f16110400683df07aa027c2c885330a5214d405e8578813f142404f82db001a0f7c00383d516ce00f41c389bb050e165429485350179027e1ef83d504ca096c2ca85290a6a027a05fc00d0c0617fc29780bf0b120bf419583291172227c44d8807116e0b140e681770cba1d020c8c4a9095e06443d5419b833636ba0d0c78b0f2e06bc3d9419589661e1a0c9c4b703a906461c680b3816611720c7c5e7088905de2fa817682eb0d541ed411b8666387a083c2d10e8d02d62f381ec814310145ae409d84822eea037c2070de50176019879c808339d43ca400d8f860234020800d0026001c00887bf0d061eb201fc10108850036037847f00ba1f1c04e813d014200fc00684fd070a02d471583130b321dfc3cd81750f0502d602088c1007e003405084fd0b12381c16987cd057a178c01f800d070a0bf403780a10a5a14e431088b70ebe1d844d28de9016a222c729886c816b3b6434c82851205027603780a1084600fc00680b5013a13f42f98e2b0eae20fa05ac05d0f8e00fc050800d0b5e381c166833f0f0d01be03780410f7d01be046806f0d021eea050c08d0082225a037c041007e003402e803d011201bc16d82650f9a14bc39b838713ce274c4748353069e028430585e3039a2194497853b0602182448882c50d86046a037c041007e003405a809d00de1e2a074c5c708a501be3d18523007a03a416e81bb1c0e091c3df85e300de0ebc70040e98a46) (q (ReplayFast.packedGroup 6 0x346a124cd4d1a8e08145f58be70b5e0184124424d8bb61baa124c3ad1866066c1188f4f1a9508a66a98229077e2f040128d04845300a46bb41bf814e029405d81bf049609341df82290492330c07c8251804a32d2124c96b17f63ae2114c3f10f4213c41df8de100960fdc2d18249174208a46f8424980560922126c1bf07ee02ec0148cc712d635742d18c0d19263ae411883ab16ed092e2078cc112d600ac2c38d471a9a168c1f883bf0f423784124c7b9008614a429d846515762a641d18aa8837f02ec2078c2519a2161c6bb83bf1d71060611f8130814f06fc05280a70302006c63183f1125a09160128c3e846b102469d87288303012c05d8c571a9a2fb41d88bd10163300c6a840a7837e02c40c0801b16de30e40538c62845313546018cce8303012c05280bb00362dbc62e8c3918c631b42d1818119c6300c63541818e3e1afc1f8804b014a02ec206822918d62dbc1dd892d073a30fc0c080ed188d08a65b78e2c8437300c6b140b198ae02c46a6417d82ea3552058c3f1003224b467440618b3e3552008c061014a02c44b385b5118a328c1d680108163018405280bb02fa32645c48c310b6a0ec40088ca307760fbc49683990ab61d6c09d8c7b089e02c465040118ab2004463a81e70e3a07b462640119eea146c00881ed89b232c20bec0a5017616ac0f6821b075a156410e8bd10452313426c817c84531c7403184091051087600e8c3883db087408c41e797a2018c2048cac834f1bac68a411586ce27e2030c1e7014a08a446280611945019e2d28af280c302ec1e385a70ab207b41f988c51aba331c0c9806719ee069c6b4811500c1069e1f985a7044a37ec3638d79065616941b68b2280cf331c6ae83f31b2e019c0308d68832713646bc40679b2e331c1f98559034e070c0c982271aea0ba40a1806680c301846ba81cd1a361bac09f84128453169c10d81e5994630c464e83bb0762079210dc8bf18c6082e00d8d4c840716946bc41e7814a06fc0f383c70b4e0eb464e81e583ca2a620f3c02903cd07b62068d1d1d71079e1e385a7017615641d68bed1a8e3ae46608bd11aa210240318d550e3a169474f41e58b4a32c20dfc01d195105ee0148c98818b102c01580bb040e07cc4a88068814b02942d780c502f60efc10281e50a2602fe2aa83bf0a260e7c2fd82051ece189c23d888113d21f141098298817b08f4135826f06e208ba003cb5f077e08142d787a1073e153c2aa83cb089e112c290851f09da189c2ef800705763c743338596814b34c40df80c5017a029405d8513017e0efc00981ff1a1102fe05d81ed017e03ec61a40bf98a62f6c00940a5814a06fc07d8cbe814b02fc06280bd017602940f341ed918a313a052c8b1125a3d9c6298bdb07960f440528e11005a14ec40285290d6d079e010801f19b906fe06280bd189e00ac0df81e5817e00846954077877a00ac206804d111a03642288f670dca379c1e881f30a7614a429f8d1d0d6e122c15d84eb015d001e003807683c7001c2c041dd800e21d20eac00709b5074e00381d2815f001c057403b800e00ea0e8c0071059073600388a48397001c2c541c9800e1b9a0e3c0070c69070e003886a8383001c1f34015800e0052009c3bf0a2614140ff81bf1d061e841cf873b12520f3c1e88e5500260b5c1978823104e199c32241bf877e369a0dec1df03e6081c128880d109906ee1188f0b06e20ddc4118bab1ced06be0fb8ee91e563d2c002831b0f890666134823d1ced063e1108dee82cf00ac77640bf817e3232062c0bf018903e610283bf1a920122079c23301e502fe0bd80f9017e39fc69581671eaa0094670416787e222342df40f9817e371c07c8167044a0664698416782ce02fc6e3818f02f5059e0d780bf82f602fc4b380f902ce086469c8d43075a00a469581f70b5e09ac6a282310b3e30ca0b3c17b017e34e40148d2b110a08541e38166817f02fc69841af918a05ea0d0cefb072a37f20cdc3ad0aae0fdc74f8c330e3e1c7411a843710c21c3c2b185650c622ac427984f70e82192442a40f385d6125c0a2890d0d521afc079419981f6350a0cac3f7075a16945ac40bf817e03e20c9c12300e60364758869511f902fe69c83ad07f61dbc353871d017e105a0c8c0d91d6903e665f80bd1eb205ec466840d12f600ac07c80bb17ae1b720c0c00717d21b2a07cc40f01f239040c040f982f6103c0c88181000e23341f9882d01f201620c8c17b081e34340038c930462233409e8d391a6a161c17583f3105a016424881050db6082a0c7cb6b045106060a08d3882f702f4627417984063c620bbc5130af905d62cf864b0e9e1d92098c6171e09046620685af0b92016c1e88d1c821f043c30e40bd803604640988175002e02f42d785151a86144c0fc8f5b0a361dc464741758262005c6424131823239a469540a78176029a08cc01d1a71033661d88ab0e3e1c7421b86d90e1e155c6ef8dad10c227741d2862d0bd6139c42a40bd819a006c05e8119026239a46934131817a04640ba85a3026105d608c81310eca1c7c21b83bb1d9e20e2098ce691a5904661fb840f1a8634e46988141187639c465f40bd817a033207ec70f1eba39f2066c0171919031669c8023191902f600d80bc817f16946a240bd9b9634aa058c283053a2b9a053c00716be0fc4025823f081a) (ReplayFast.packedGroup 6 0x2c65138d5c814f103c0a08c5d1872289c636406380a20fdc03380a7019a1a746e780d107e6018c1d583ad10221dec0248d5f1992077c119824d1c49018e02880671b9e029c058805100ce03346e783f307a20f2c0538129081e161c66880d104fa018c38e8e9f189a16742688d1d11d606941aa83c7019503360288067025232ec06680a7003a31b2066c0a700a2058403340a780a2019c066882b00a2019c0668dcf07a20f2c09483f70316064c1d680630e3a029c20b406381a21a9c3878063131221043188e29027a08c428d8003005a00bc0ce859b1802024a0c9c18b00a2019c34e818d80be089c10d418b80a2019c066869d025206342b0818b00522dc4125418b981a331c48082070fb503360288067019a2d6c34e8dcf07960f440c585af07ee0624031871d082e167c0c98c570052318a0c9c6bd0415062e12383a10b5e34740a88cc10052331a066c99300a2019c09486e9019a06245138d5d003a31720c4c3ad0762318a066c21d0199061e204822882c302c46e740fd8ed235d205fcea51af102761108e8c80cf001c0c980a500ce31d404e8c3103fe03f465781870e3a06242d78161075a02fa0c4cb890176327400985a31d3e328a0c3cc7501fa32bc0ff86a7030e16bc0c480bf9946144c1df80be83131a9c48d8cad0dd632042508989027a2e0c5c38cb10b3e066c0138ca11e4a31ea0c3cc750ede327207ec559118a169c0f68ca3075a31340f3871c813b001c0c98067014a0ec404e816118ea0ec40528bd1195a10241fb871d0d4e1c3c3758989074a0064640813d08aa31ec74984a1099e3c941ad409d995e006463d801d1162328a033c00703260fdc052840f01fa25ac0ff802b193a019c657814119460efc02380b9013a07b467a409d92d6327465887250d9e1c8c3708663034e0622033c3f70a1a231465183ad03da105439286cf12d632742d3806719420d9c015809d037a061c3ad8b730315061e39286cf0e461b844b58c9d171202ec0c3877504623244658418780e604f44068187020a0a3a0dec7250d9e1c7464e8ca119020bac7618e39034f04f4118877480cf07fc1108127031e27441488325066207d4658844306da019a07ec00703260fdc05280bb18620ec40d381bd0342328c07e81ed082903f628981f90b5e03f438e41bd8ac230c420781410032328c7b48c7a834f10340268505171232bc2ac85a70342328c45d88f50f220eca0d0c01d1861064e05281c3042239a405d81a1075a0ec46068c6303fe064c6ae8249047a06f20c9c1931c25068605d81a103fe069c2d782490eb208f41e583d11a3a06f61e38bee834f07fc11c8a271d7e289c5fa8bf91aba0fdc20b819b0e3a356435381bd034d068610f81a104ae318c0138c3e84af006400e8cf6834316bc5e8825716da318c5b48c6b0bca0684630819b0b3e31ba0d0c12f0341095e12b859f003a35e212bc3f7082e1c7c38e88610d4e12443758989027a273400e8d1a843f087c11cca271aba009c677421f9db6155c5138c5d1ab205d46b342119cd202ec108821d87560eb41d88cc7181a3ae46314211838602ec10881ff043a08544b585af04922e8411e8239035e2e9c4118e76843b02ec10e8cc7181a3b5a10ec3f7081e2d8c5cf8b9b1986168c74f871f0db2218410e84911972087c0138cb4843f25341748ca4843b168c74f871d0e1e1c7c36c843707ee155c4308ddf1b5a126424d85eb09e63b1a108c0cd0422087466340cd87ee087c6058c0718c635742d180cc843f158420781410439070e052821f038509362d28d7c849307fc10a85af04d5087e734821e8453127c2af81c0843f372c7998d77075a2f446c286b1027a04fc69184a1139a009c68241c38176070a108c2150231070e0e18dcb19a1070e734840f1b9630940e182150b91070e0a08d76837b048c10f8f30834307e40d04185860632ba076c3bf1dc502c61f983f11aed029e2d18ebe80c304546b3836b1ab100463398ac0800f02940088061014e02c405d81bd0f4a16bc0c28b8907ee08446408007043608c40768cad01f22f32076cb5f0776070c1cb80ec843725cc42042118aae32645c48b5f0776009409f862318f621cc6568f6708a208c407641bd9932006c6184185993200a465140ed8812165449285210a4a19a44b0848b097a123a062c0d900e6049437740a78162004403083f7081e31d40df8c310b0e328c5c483bf017610344b58c9d0b4600ac052807703da33d439187250dc21b3c05381bd008e02e406780e312aa1dd409e81891961029e0f68c7b1902110c1df896b193a00ac5c480bb19ea1c7c39286bf0d9e03b465680c5008e02e406780e3030a255405341bd805606f20dfc01b1931058620d8cb081f3167c65840b18022018465740a7827a2992030c0a7014a06fc114816100c20efc05d80fb0162167475f820510ae012408280b9042203e426a86cc81f303e40128d0284233c8471640b181760fc43d084f101f6143c28183bf179a155c2b1874d0d4e1b5c4c48211027a0ba405882050b5e03e45828f211df216fa058c04b17f6086a030c0bb00c22fb40258bcd0161058611480fb049205842cf80291af1058605d840f179a00a46068d751aba08142d7840914b2086412684a104ae0eac0228049005e2584334816104b30f942654257878e2a62126cd69049a)))) (q (q (ReplayFast.packedGroup 6 0x7dc79780070b56085c0fb850d038a2e544df81eb0f8a1ad40cc406f80de004e00381ff077e144c684827d002501de22880d9013501be0338d7700ce3574033827d00de02741d5805f000e0fdc03b82271ad21db43578d790dc216940ed409d80ce09f4037805f044e060c1018d8a80df001c020802700de0eac04e80a50e5a331a04ec3ab03fe169c74880771ad2045c6bc84d902e604541c2809d19961694547409d83fe00ac023848115e2059c09d407783fe169c74885050a1a34241108127031e1f1447889d10526194402385df08e211ec21f406f800e14340ff85a7137e01bc05280dd198d01be00381ff00820fdc03b8d69040601ba03bc0070a1a010404e87b080df045c398406780460106020817300cd010608f8041004e01bc07c876480df01bc05d811f07620104052802707ee1c7c38e8861195a12442048a6a80df02ec03780a5004e31d44d680768177009c05d80d118e902ee08f83b100820fdc05d815110c1034608f83b1008201bc05280270f1a052c068859f07f21c742ab8ea7190105460a88aa10e3a1a9c3878989096a2ac20a8c4ad0956054208fc027014a047c03740cd8776206a020c041003a0332020c027195e01bc0528007004e30c410b85ab0ab201040fb85c50b9e347477b86591d150336066806f000e009c28a8ca280df009c0378161004e054c03783b1000e0c0c2898f6702da289c657416d804e006463b406f82a6009c0378c9d19460654658406f800e14140a980a5004e0fdc181851307760e741e983d1195e2e245c28c9d186201bc65687071961054e0138c7502da1584013840f0282328c0a98007004e144c7b3801918f505b60a98007004e06140b0c01d1945054e0528007004e2e245c28c7501ba30c20a8c16d131102ee1fb86a90e221c7c6ec40078176009c64c801b000d04b61dd848e80ef091c1d08b8b02a1001e03b80bb000e009c08fc82b186102ee011801700ee008408f8d4d01760eec62b8205003e33a406c899f0dde041402983f70d421c7c0588d54823f00840528077002e062a07ec6a10e3e02c46bc40df8b5e08fc098815081a3009c658407780ee0344013817a81a3008c03b40bb81fa315a058c59f1ea101de058807701bd024600b8c6280ef024405880d10042047c05d8cc100ee007c674411f91923302068c021002e315a058c0070122009c0588c73192a2df45bf8715003630b2066c027195d02c60038027019a006c05888c918e903360138c988123033404880d101bf00846a640d181a200846a340d1804223141fb820d1aa503360138c9d0122009c65188c501f632ba037c409077e037c26f898d017e0f3c33281d7098a04f40a9815900de115439389890c4e1aac2478713072e3bcc1d44091812203340108c56819b005c048c091004e32bc2d381e4817f209c27f40b1804e30c2048c09118ba029e1fb820c8123005c01381be80c71e04357402780a2018c0588027014e02c4048802700c601440338a7b017e03446b240bf823e1c6c4878cd08163018c028806716e20eac3bc81888123018c02880270122029e033811f11090246028806700c62dc40488561003a029a048c05100ce009c38d8063012239a466340918162018c3bc83ab02c1018e03180bf075a02446a6802519ed024602880bf00ce0ec4066812d105602fc028806707620334048812c819b014403380cd105602fc1d88063048a315a066c051019a019a0b0ce69017f058405f802700c60144033871b04a1058605f802700a2330438d8066817f014403380bf02c2006c0148027023e215c4158c6282c3009c08f80bf10ae062c00e8d4c817f009c05f856902c2357205fca27017d04b645f8c6c817f02fc1f98d65017e0fcc068c3f71ca22d6205fc50b004f014403380271b8e05d406880bf1a26085468a40bf804e02fc0cd8027017e05d40688857025a04141f8804b1a96351c4b58cc10c3a0bac0c38d5081a3009c05f819b01a103362b080cc82eb00940be40d181a215840ba802682fb034401380bf10ae04b41f8806300963364679817d19de25ac65a855705d6188c6818187830e0be41df8a7c82fb06b42b08175848e0332068c0bf004e03445b580fd918a354a068c025004e02fc03188c51a0902fe01380bf01a2382473f80fd004a352c62b855702f903f60688e09017e018c07e8c3e81a3009c0688c47003639a468940d1817e009c1fb8175033a006462e8c570b4603445138193082e125c61c8c610e3a31ac1758a6d1d310676012817580c630fc00d8ce9032603f6679855702ea341a05fc0bf01fa006463640fd917e009a05fc063187e34146e5801b19d1009e0288067004e346c0318cf7034a158407e8e091ad200941758d4d042a292c6e980bf14b903f6013806319ee346c0ce81a507ee35740688a27092e03f466341a59aee372c0128d4c833b009c631802700c6006467b419b9b8e0ef442581b71071064e09684cc81a3168c0fd40919b8e024470e40cd812239ca013c05100ce03340c980d11ec208540318027176e099c65a40d1819a064c3ac83d10796382410a80d100c606745e58bc71a2e1b040cd419d804e2ec45da8cf303360bac2ce8a4b05ee23aa0c9c0cd01a2158400e8b71014d062e4158c5682c300a46a340d1819a018c0138dcb1a0903360138063005233a2065c5570c45) (q (ReplayFast.packedGroup 6 0x1bc464680cf193a08cc3b786af0dc2198c65840cf8b6210141e18e67085a0f44123834d040a3d2c07180cf09023af479a40bd817a06160e48194817b02f410b8247074216bc10283c710562ef47a5818517de08f4137826b06aa070c47c88db048a05fc0d784090a020f8412c41af89ca047c55b40bd848e0e840588759042a0f2c1e881f70b5e3ba40d78d1d0179066654f81990cfa19d459741cd8b4206a20bfc64b0351033606681a4805f00bc05d414b87d205fa091c0fb032904562e58f0681d710040f588cf01d61aa203ec559004a0fac0278405038212940e6825b00e6048c08a807c80cb100412d86a70e2e019425c82310cc2099203eceb1029601f20e9c04f0fe604dc40a41c981f6085a084c10903cd035e1b685a1151d02f610981c8805f00a40ee402d817a16c40fb8405078a369c7418b4b005e00b406b81d2817b16c41e282051e1202f4495419d826206720c9c3e10325062624e818884cb09444cb418b854a062a12bc257179d02be2518dec801300240574263914200920e8c25703a102860508024839b095c0e6425f94d2009212ecda50049096e2d48024817f0eec05f41c7838e195212bc3eb004909462028024849b0e445be4111828604fc6414007800e0442052c00701490436003810c8497001c3e44249800e306a122c0071ad508e60038c18846f001c60a4229800e30ba113c0071915087e0038caa843b001c680421b800e356a10bc0071b0108460038c16841b001c6bf420b800e35ca101c00719fd07ee0038cfc83db001c69f41eb800e335a0f3c0071a3d07960038c6883bf001c69441dd800e353a0edc007192d07660038c9a83a70f4479a41c9838609c2079c0f31a1907161de82050b5e36c47a585031e4200bc01680e312c2177c5af8f1d1e6a199c178826f11f20f620e1c3771e4506fe31b8505104d06f601c89ec837735d46b480f31a35042e2d787e8811b3184627810b188d015e02581231c4e015c1e7808c830b185c2e285d10c2614642a6412d8c4e04b20a7c14f0309047617a8641023906162508e9b06b6061204ac4a114dd00562538015087202520d2c025000e06ec46481a48377001c0dd8ccd028235c20ddc05f034906e62a486011e0d06de1bc8373057506966c08d61199a0ffc0d2416f9bae1a7c3a940c7908e0d64063816e835b0abc1568035039106a60038d82834f04ac37a41a5841a33320cec59502963832057c00f015d049e21d8127033a1a4433f8b4c833b049c21d8b3b0cee2ce20cdc0171ed506665968b3f0cf22d020cac0071ac1047608e8389009e07020c4c45903110556206815483270f5c59e40a387c2028a0c4c40b0311062e156818a831f1374201418b856e08da0bec4e5023e05f20b8c1dd02e106260ab8850830b137c44e40af887a02ba0a9c153153902be057845c823f047c0c281891afd05d60ba818b0d121a3c561418b95221a04549411f823e360a056c7cf1e1e02b43488ac48313135c69f4187943a28543458a0c830b13642698d408307157450e417d95162acc33e8ab880232a3c0088abe82a305440be868f0cfa2b120becabd0cf22b020bacabf157a1a14547416d83b2278207ac6df01ea2d243478b3481eb1a24343868116650216744808501ea2a420b5ca4508d6290a0b3c3610079056630d88b5162d054e54d866d153d05465478a910cea2a520a5c36106ba165a093c43b168e2d0c33c8b30823f3a846a2411d8c860bd208ac35b1c760bd2089c1590cd2132207ec1231cb903e61b08b6681db05ac03440e98466050c4d440dd803a03460038c668177001c6b840b9800e00846a740b1800e329a03ac00700e9029e0038ccc814b008400f8ce681470f5c2bb8596813b01cc08e88fc80ef05643ae4025800e0094653800700ee22fc6b84077800e372c0148d4e804b00940038023116235c203ac0231ae10096012806f800e007c67e4025800e33f46538dcb004a353a031c0630ed9019e2ea80e88083028c2ba401580ea01cc253401380e6049404c400b809e01cc00a40078082005c0098007001601047b48047803e30fa013c1d30e41004e033800b01220102005c00700163da4053806f001601040118007004e05cc03b809c8017001c05380130082009c1fb800b008e09cc3ad80a500a61a8438f80b1010f007c6834047814e01bc020801f00160104009802307ee33c43a886a10e3e02c467d400b800e029c0fb8213008e029c03780410026029c011800b02262ebc0438007048e0d340fb85570b5e06ec4378840810f001c053821303ee011c05d400b814e002c0374047877e144c39d400b800e029c0fb809d077e084c28987c5008e02e46e88281001623c40d4839f0c12110468480d1048e0d34009804107ee247c0298c2105d21a7c35186a10d4e1acc38f8989010e02c409e8ef919b50276020801300460fdc04e40d1800e029c109896b03ee004c02083f701760efc289839f0f8a37442208047050202e402986a30d421acc38f8087016232da05dc0a70082008c4b5801f1965029e003885d014d01de08b810501b201dc6b480d91d66112203bc3bd08a21bbc03b86970372267a053c041003e33bc020801f014e001c05d80ed1969029e05380128177019c3d88040813b03f4029406f90560292009c013008201bc13e809d004635da04ec007042e) (ReplayFast.packedGroup 6 0x192027cb15004900060128f3900b6000402f825b04a2043c012400180ee365c03a80251a2202440b9804f04be000426880ee80a718040e3403b81a2014c01a80250b0e02ec037810d01620ef4026802b1cd2233442b87b91d72010c04e808b007501be068803500a600942c380bb08a201ba04ec2b91e99025673480ba8003000465c40918002330a046c00118e901f60008b9680ef000465a407580023312032c0011871017e0008cbe80b7000466740578002331a029c053006a00942c380ba80a71a5c1de839b07960f441de8035083200ac6f280450a763472025c1d906da087a01ac001014d00b60018092804f2b343368aca802b101c3e9400f932602ea005c31d1d3604ca003c04d004d0006000802d000e138c0a54007804a085c0168001001e001c22884df01aa02d439c83bb025a2d7c243845b00a5001e01a805f000200b4007804b00160144003813901720eec122801509be102401286370a260e741e983cf0e6606b41298077037e07f433284c50cbe05fc232846315ea2b245848adf02b200e40f2405388a2035439c84df016a113420483bb125a3d9c24783cf106a14dc03b866502d9012e01a80b900be0004016800f002a137c20483bb0c6e144c1ce83d3079e1ccc0d6825300ee06fc0fe8665098a119423185510a4206dc14582ba802b069417381ee801f08340078035048a002c0b781e6801f08340298145000200b402581a700e2003c228812b0182035439c800b00be0eec4968f6707960f44004848b0c2614dc29280150d6e06a40b881b3145d014e00581e68097002c01a804b01d6080a025c01f006b00d40588001005a39a40d2804181a2006e00d81dc806b000412a802d006a137c2d78235008100d600083bb005a0334005803508a22f0431b82290036076a01ac0b103ce07ec1068e090195002e012802d0002145c01a800b003e0872005c12300020eec0058035000200b428b80a4801700b4000824704fe145c2d786370a2607e428289bf089e0e742a78555104e237c5af83cb0a42189c23d8463009610446d48929029a002c17880f7016e2782005c8df0b5e05240058ef8809704841bd821305de07d419c40419c5a02c201ac0b1000215a4016c035004a085c07d802d032900d601a8c11000100b60168001006a015c0f6402d805a010401a804b0002015c08480c28097000402b813f03cd00b60208001006a015c0258245022e0144012821700a6030c352813d0e0202540d482e90059012e01a80410002015c0258041000200d402b80c500dd010600080350082015e1f483b5084901060008035048e09fc05882491c5900d6000820103da083401a804b006a010408481e704c21a7c66a40418002010444683cf08a200d402f80c7020a230c48d404b802e0342020c06f006b000401a8993016100d601a801903f500d606880b1006a00940c240358002219c227844b077a20e41f88025069616fc0e2805a805b045c7a04001828e000200ec0c901b6248c78e863e802b189c2928f3680173c740ce40018002002c011818d1aed002e00a80bd00163a040488000802b01d4000400b80460006000800b017a00547108ca2802b000400580bd1c421bc40d0400b8002002c00a821b004a03ec1054015834a0372005c0bb004a02f4000805f01622d6c70482450016085c0bf81e7005a0772005ce0901aa04a46e783cf16b6091c1d0809d1e7a0d6470182a9054a034c17a80410ba606ac01a800a800300540718015003a0004025805700ca06ec6ae4065817a018e0978cde80970004651401d800200546888ca2802b02ec000c001035e000400a80e30309005600e8014805b13e41758566802b00b400a4041832211cc3b9402d817a344479580d0802b00741238391017a02c40168c308003007405e805f00c6009412d8405000234446cb8bbf009e00540128405017a017c027825b177e365c0468c6b004a012c05e8d971a22156401283eb080a0704248806107820102027cd9701fa088c03e401598a231240798c4a8003018c6188c8d004a0f0c20285b7017a017c64e8001070a018400a816902221f5c09b8ace802b0094202825b0ab20fac1e185b700c20e140e981c10326124406c8d1d00be00540828cad00830284268814300ca202200ac4a500e6266c48488df0cb213a42ba4001995a017c0208111004a0f0c05084d1080a096c06c83eb0ab23204658849700ca1b2476081050002095c110817a8003000432880150381010606c8025080a156412d8d1d07d6013c03981251d66070414689090126266c0c988df09d20104131406380c6033c2f08c6d00ae17840e48c6b188e125c07441c99a22317202bc0bd00be015a074cc6b0802218a067c1c9186232346578cad080203a464080cf193903a66578cad017a073464e8ca106ce100407485a11961073606c8eb302f507260318c31048e0e4401680bc80c7072410b820d00c606520e4c0d11e5602f20d7cf39004902f605e81479e760092087c3ed1c9102f605e81af19ed032e0878244817b006405e4063839a08e411b81a90802032c107886300c6051c24a849306d20d9427b84f3068906be00e80bc819f125c43140bd817a318c01180cf035e070e1f68b36835f02f461840e38b5a3c52067c0d1017b02f46bb80bd031a02f406780ba817b008c05e85e1195e))) (q (q (ReplayFast.packedGroup 6 0x296c012868d083a2952012c9f1146e293c01c80488047014c012804b00461624260806c81630fac012825e814f1b1401dc03b0016005c058400b8002006a002c005001501e615482b500f1028e17e8021005e025416f8321065227bc4fe89f313fe07842f4408b8116028c15d4095818201e2017c0c1005d01fe538807f13ed006e04a81c3003600ea04ac1c3014e0252021c2d5036a010a039c05700d60aea022c07300aa011205cc05300560272037c0450962001a01bc03701c9010e01b806e800f010c0034045808a001a024c049000d028e1038006811707cc003407383fe001a038c0d9000d018e1e3800680ab0f14003402b8056001a005c00b027500563238014805301cc014402580aa009202cc0550989012e029842a808700ac021404580560112007c063001d011e1aa802f85b601e2014c00300e20312012c4bb097e028c03640218042005c01440218386022a009c339066e0a4400e400f808e004c0078058802700944c980251ed200bc010803b006e01ac02381db004a22c40f0801d146e01bc16d80131499009601280ba808f005c01d402f804a011c017869d017202c2010c00f044e012c01081de80970094023cf690175003e0078025804a029a00cc0470031004e009804a8017002c00c40c581da0062030c01300c1030e00981968047008c0f140c18e92006205fc02303a902f600983e2815302a400c40b79472006205ac163003102be3a2801880bb017400c40a78032004c0a040a5901a0062051c023039502860098e2a80d701ac00c409f8e06006204ecdc1003102460ae8018806700cc00c403180620062046c40d0031022e00981948113090c00c407d80260e1203cc013070d01de009822c80df004c104402b80560062036c7a9003101a6034801880bf10bc00c40598026076202ac40b0031014e2038018809f27d45448039147901060118052807b006401981cf085d00a60098c9c804f004c15282b0803f008c00c8167009e1ea200ec01304550056337802680270064009896b003d004e00c8015076e004c00a801d07d632ba00ec0191c0a0052009c0151dfe005400e8013007a3c54656401380320054136803d07fa004c24b8247049a32345c48ca3005203c464c8ca104261722009c03d0026320201ecd11002900762dc80158b5e007412383a1016200f4020824900321d641e5818b042a08ec35c82a706fa0052020c01912d6010201ec01900aa01dc12383a1002625ac003823f0f1a207c035803d00620aec09a836104de164c29985290a6a20e405d83af033206a202ac2170032102c0c58077048e0e8402f8163057608fc0bc8245002606a4325824b02160d8c02a82eb03cd015618786ff0dae329201ec2a71289007600080b08027006412383a101be0064009815f0f19004e00c801d002601b408f84e5048e0e842068025047e16bc098808b014600f42c985970a420f4402a82a306ee0b4c32f8245023a15ca02ac019048e0e8440682bb06e20d3c7578526807b0064011824700da0e8411f85af02621034012883d06aa01f401e837707ea006411f85af026217240bb822e803b00640118013048e01b41d08001081a08fc2d78131103e0464035808b0e92028c001821911f23bac122801d0cd600f402a8100803b0064206811f09ca165c1e8805900de15ca009c5af00da06a403680770026047c27282470742009400e812701ea04545b38633011a0acc3008488803b006403b82470742189400e866b01120bcc046815d0bb201e2044c66b0c4e01dc25280891bee01f600c863b048e0e8420688310cce148403e401d80da05f2009c019047e16bc00c806d12d6024400e811f09ca03d40938b670c660acc15180250caa039432f86010c06004a048c06d0351007600c847b12d611c405782e500ee091c1d0840d0116039431287b5011a165c333801c811b00642ef87b50a3e20c2045c019054e0acc0ad8720811300640ad8eba80fb00644068720802b00643ac8215079608ec00a40778302006203ac45d091501b6688806d003225ac003801702c101b6136801880cb283c0de8a0480af0064018815b00d1013623e8150806b27ec4fa824f13dd008e0268019803200d43fb80570782008c2ee808c803f005c003401980ee00640038065003e0232032c5e10069011e2038069085e0904406400781a2001c0cd87f7008d001e0038c30802b07a4138400781a20fb46d983c101a100160028007002a008c02b4015800a304401a4007800a00d404685ad12dd001603a84df002a0194003866502ae39b400a89bb03120012003c1571cda00544dd889d03ae127c24e806d000b001c0024015935a00540128088802b00541e7806d89c216b449a40159376000c0ab8ba300fa022c270806d002a053c02d815501c2067c0d1891306f21f7a045c1d1135a022203ec4df03a226b40ab840b098e118403e8089828202ea03ec15700da3c0203ac05b0421001e018800302ae137c736840b01c201d4108800680eb137c334811303ae11bc0f84005800a20d45af84ef017d01be1a78315023901962038a7480bf0594755405b80b6022478a405b81120f0402d8e5f04ba308c150824705560e1c0448bd501ae309a02dc4050112175c155827f17ee0e4403e823f078236cc1798eee809f0d7c01e4001804a027c02780010032) (ReplayFast.packedGroup 5 0xc00480a70076014c0428095005e0b740b580250782054c2d6803913fe0054500402580aa012200cc03901462802001c0090046013401f80a70076014c309800d0c4e00d40128071008e120423e8475063a0cb40998019012202dc001802b020600847818545009e0db467080310ce62a8c53b89fe803300ec029803f0266015c02d82bb00660062018ca791402020c5524025806a189c01d8053014e003430980050012008c026803f00b6007c1f5806b0112007403982bb026600c4012805f00d206c405f40358c4e184c011804d007e029c01d805b00a6110c01a808900e500d601d80530046013401f80a70886015c00686130012016c038848108fa00d40158049016e022a01ac03b00a6008c026803f014e110c02b81050c4e0034309800900b600d401e8043014a0aec19b835700d900d601d8053014e0034004807108fa12041008023009a00fc073804f075e2a743398a9e802303140084025866e19ac023400d85be0252002c0090046013401f80a70076014c26e8005013e110c0648a15012a0b7c0c140098046013401f80a700760ca4199800909ba027c2218a0d142a19fc3488a1f143602c403d4009809a008c197831f06660ca401f80a70076080402980bb018e0f3c1f580bd037201bc0048a1902a2110c006805701fe024401a83c1004900d601e82e313c1009601d842d09020084027803506da3384040807e801300ec02980bb079e0fac05e806f040206e4210841f015a151400480a905ca00da004c065090e0024012406f8076016c029802b017201540378068818f2cdc01d404d814e008c01d805300fa031c0258e1f0cbe13741f580bb009a368a063c03b00a6031c06583ed183a007a065c0c7014e01f4011803b00a61d6c09d80c9003e0fac03b40c9807613740c340c7814e01f4005875b0276011a008c011148a093c54940c580221a243378a948097387c32f83eb009502d61978333016a016c30a80b10c66195403586690c0217fc15d801d01360b8427a40bd8b8a173c32a408986c2022403640bb9c6603e4036407180e22a545498671151501c60388ac70d162ae2038c6730cfe2ada023ca1f141a19cc50e403f844a006a012c105007d001e0388006804700ec0118a5f008e293433e867f0cf2296452a8a5b0a8a12042118024808f008c52f80a70076014c04a802f05ba0b7c0128a5b0cea19dc52c842314a9008e01d8053008e008c00f4047814e00ec02980bb14b2107c05e8a4d008e025416e8024817b00ec05d8a59084229541f586910d1602f205dc03b07d602ec526868f0d1202f652d807b14b902ee053803b00a602f4023809505ba)) (q (ReplayFast.packedGroup 4 0x32c2005c003010d00260538d45000700ec362803b0782002c01d80030046014c004800d002600540148011090211ec038842d0236041c04c4011800600ec0298009001a004c00a80290032368c21683eb08ea025c01d8003000e00840118e3d002200f402140198b5a00ea00ac003004600ec26e818f00e21bb408d810700b2118c238809a802700ec00480030046004c071803a8027184c02d80530052007c1f5806b0112248c1798077003a29cc1dc847508c610b421885370b12017404e40098076000c011805b00a6002430a8015002600a400f83eb00d6022449182f300ee00742ea8291012602840ba84210b121234059806c8027002430a8003004600ec02d805309ba02c400c8013014203040138321124600b424684c300d1004e001803b001202c400c80af09ba10b4011801500a6364c0098025098612340478484804b1624036401980ee008a00ac0530176137405a804a801300ec001802300a6002400a80ad02a2137408d81070ade1084014804101310056194807c801300ec00180070046016c0298153010a030403e802700f200bc491801902d5001e02a8006800b025401782dd0091000e0028009014e00ec10080530006005400f808905e61754033802502ea107c21080aa804b014c061809505ba01d420e8488802b) (ReplayFast.packedGroup 2 0x51c0088003000e000c02880a700c600140a3801d0001000e00185610036005c0064003828e000a002c08d0009001e022803a80030004526400380063622000c003035200040038017000600040048061001e32c2000c00b0002004600d800d800632c2000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24162 : (runProg 6 (evenMask 217) (s24162,get4 s24162 0) p24162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h35 h38 h46 h52 h55 h72 h85 h108 h110 h116 h119 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24162 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R (R Z4750 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1973 37),(R (R Z6512 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z472,Z4286,Z472,Z472⟩,⟨Z1307,(R (R Z4842 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2268 108),(R (R Z6926 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3275⟩,⟨⟨Z669,Z4446,Z669,Z669⟩,⟨Z1504,Z5171,Z1504,Z1504⟩,⟨(R u116 Z2568 116),Z7269,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3603⟩,⟨⟨Z790,Z4608,Z790,Z790⟩,⟨(R Z1654 u128 128),Z6070,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u119 Z2834 119),(R (R Z7805 u46 46) u110 110),(R u119 Z2834 119),(R u119 Z2834 119)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4160,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1139,(R (R Z4768 u8 8) u72 72),Z1139,Z1139⟩,⟨Z2051,(R (R Z6654 u46 46) u110 110),Z2051,Z2051⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u27 Z522 27),(R Z4322 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R Z6986 u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3373⟩,⟨⟨Z700,Z4492,Z700,Z700⟩,⟨Z1537,(R Z5445 u22 22),Z1537,Z1537⟩,⟨(R u119 (R u116 Z2627 116) 119),(R (R Z7383 u46 46) u110 110),(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩,Z3691⟩,⟨⟨Z826,Z4648,Z826,Z826⟩,⟨(R Z1763 u66 66),(R (R Z6148 u46 46) u110 110),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2874,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4202,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R u119 Z1193 119),(R (R Z4792 u8 8) u72 72),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2117,Z6759,Z2117,Z2117⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z590 u44 44),(R Z4360 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),(R (R Z4900 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2424,(R (R Z7089 u46 46) u110 110),Z2424,Z2424⟩,Z3446⟩,⟨⟨Z728,Z4530,Z728,Z728⟩,⟨(R u27 Z1558 27),Z5785,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2689 116),(R (R Z7474 u46 46) u110 110),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3776⟩,⟨⟨(R Z933 u66 66),Z4684,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6250,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2926 57),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4246,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1240,(R (R Z4813 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u108 Z2251 108),(R (R Z6833 u46 46) u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3211⟩,⟨⟨(R u108 Z610 108),Z4408,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1428 91),(R Z5095 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2470,(R (R Z7196 u46 46) u110 110),Z2470,Z2470⟩,Z3550⟩,⟨⟨Z766,Z4566,Z766,Z766⟩,⟨(R u91 Z1598 91),Z5974,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2753,(R (R Z7661 u46 46) u110 110),Z2753,Z2753⟩,Z3859⟩,⟨⟨Z1001,Z4722,Z1001,Z1001⟩,⟨(R u101 Z1901 101),Z6362,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2946,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,(R (R Z4754 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u119 (R u101 Z1998 101) 119),(R (R Z6546 u46 46) u110 110),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u121 Z2982 121)⟩,⟨⟨Z488,Z4294,Z488,Z488⟩,⟨Z1331,(R (R Z4849 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u108 Z2272 108),Z6936,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3279⟩,⟨⟨Z673,Z4458,Z673,Z673⟩,⟨Z1512,Z5176,Z1512,Z1512⟩,⟨(R u116 Z2578 116),Z7297,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3620⟩,⟨⟨(R Z802 u8 8),Z4618,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1658 u128 128),(R (R Z6080 u46 46) u110 110),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u119 Z2841 119),(R (R (R Z7841 u46 46) u110 110) u128 128),(R u119 Z2841 119),(R u119 Z2841 119)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4168,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1143 u85 85),(R (R Z4772 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2060 u72 72),Z6714,(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3105⟩,⟨⟨(R u91 Z546 91),(R Z4332 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),(R (R Z4879 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z7013,Z2382,Z2382⟩,Z3384⟩,⟨⟨Z708,Z4502,Z708,Z708⟩,⟨Z1541,(R Z5480 u22 22),Z1541,Z1541⟩,⟨(R u116 Z2677 116),Z7403,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3708⟩,⟨⟨(R u65 Z866 65),Z4658,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u35 (R (R Z1791 u3 3) u33 33) 35),Z6174,(R u35 (R (R Z1791 u3 3) u33 33) 35),(R u35 (R (R Z1791 u3 3) u33 33) 35)⟩,(R u119 Z2888 119),(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4212,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1206,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1206,Z1206⟩,⟨(R (R Z2143 u44 44) u46 46),Z6781,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,Z3167⟩,⟨⟨(R u108 Z595 108),Z4370,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),Z4919,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,Z7134,Z2431,Z2431⟩,Z3469⟩,⟨⟨Z751,Z4538,Z751,Z751⟩,⟨(R u27 Z1566 27),Z5850,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2693 116),Z7512,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3789⟩,⟨⟨(R u27 Z941 27),Z4696,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6270 u46 46) u110 110),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2932 121),Z4050⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z4256 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1249,(R (R Z4822 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2255 108),(R Z6862 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u119 Z3257 119)⟩,⟨⟨Z621,Z4420,Z621,Z621⟩,⟨Z1447,Z5131,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z7209 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3568⟩,⟨⟨Z772,Z4576,Z772,Z772⟩,⟨Z1621,(R (R Z6005 u46 46) u110 110),Z1621,Z1621⟩,⟨Z2788,(R (R Z7691 u46 46) u110 110),Z2788,Z2788⟩,Z3863⟩,⟨⟨Z1016,Z4730,Z1016,Z1016⟩,⟨(R u101 Z1932 101),(R (R Z6378 u46 46) u110 110),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2950 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R Z4759 u8 8) u72 72),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨Z2028,Z6558,Z2028,Z2028⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z501,Z4304,Z501,Z501⟩,⟨Z1350,(R (R Z4856 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2276,Z6947,Z2276,Z2276⟩,Z3283⟩,⟨⟨Z679,Z4468,Z679,Z679⟩,⟨Z1527,Z5187,Z1527,Z1527⟩,⟨(R u116 Z2582 116),Z7310,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3644⟩,⟨⟨Z809,Z4628,Z809,Z809⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,(R u119 Z2853 119),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4178,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z4781 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2064,(R (R Z6725 u46 46) u110 110),Z2064,Z2064⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z555 91),(R Z4342 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R (R (R Z7026 u46 46) u110 110) u128 128),Z2389,Z2389⟩,Z3390⟩,⟨⟨Z718,Z4514,Z718,Z718⟩,⟨Z1545,Z5734,Z1545,Z1545⟩,⟨(R u116 Z2681 116),(R (R Z7428 u46 46) u110 110),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3719⟩,⟨⟨Z914,Z4666,Z914,Z914⟩,⟨(R u35 Z1825 35),(R (R Z6209 u46 46) u110 110),(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u119 Z2895 119),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4222,Z247,Z247⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R (R Z4804 u8 8) u22 22) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u108 Z2158 108),Z6788,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3193⟩,⟨⟨Z602,Z4380,Z602,Z602⟩,⟨(R u27 Z1404 27),Z5065,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,(R (R Z7160 u46 46) u110 110),Z2435,Z2435⟩,Z3508⟩,⟨⟨Z755,Z4546,Z755,Z755⟩,⟨(R u91 Z1584 91),Z5953,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2697 116),(R (R Z7552 u46 46) u110 110),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3816⟩,⟨⟨(R u91 Z971 91),Z4706,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z6306,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2936 121),Z4060⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u72 72),(R (R Z4829 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2259 108),(R Z6877 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3267⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4430,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1489,Z5141,Z1489,Z1489⟩,⟨Z2541,Z7238,Z2541,Z2541⟩,Z3574⟩,⟨⟨Z776,Z4584,Z776,Z776⟩,⟨Z1634,Z6010,Z1634,Z1634⟩,⟨Z2797,(R (R Z7742 u46 46) u110 110),Z2797,Z2797⟩,Z3873⟩,⟨⟨(R u116 Z1022 116),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1938 101),Z6454,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2954 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4152,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1135,(R (R Z4764 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6607 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z510 u66 66),Z4312,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1356,(R (R Z4864 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u37 Z2294 37),(R (R Z6953 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3337⟩,⟨⟨Z688,Z4480,Z688,Z688⟩,⟨Z1531,Z5191,Z1531,Z1531⟩,⟨Z2592,Z7348,Z2592,Z2592⟩,Z3666⟩,⟨⟨Z819,Z4640,Z819,Z819⟩,⟨Z1759,Z6138,Z1759,Z1759⟩,(R u119 Z2857 119),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z4186,Z161,Z161⟩,⟨(R u119 Z1181 119),(R (R Z4786 u8 8) u72 72),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u121 Z2096 121),(R (R Z6742 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,(R Z4352 u22 22),Z565,Z565⟩,⟨(R u91 Z1391 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,(R (R Z7062 u46 46) u110 110),Z2406,Z2406⟩,Z3437⟩,⟨⟨(R Z722 u110 110),Z4522,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1550,Z5747,Z1550,Z1550⟩,⟨(R u116 Z2685 116),(R (R Z7447 u46 46) u110 110),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3758⟩,⟨⟨Z924,Z4676,Z924,Z924⟩,⟨Z1857,Z6214,Z1857,Z1857⟩,(R u116 Z2904 116),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4238,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1229,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1229,Z1229⟩,⟨(R u108 Z2197 108),Z6819,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u108 Z606 108),Z4400,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1424 91),Z5071,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2455,(R (R Z7182 u46 46) u110 110),Z2455,Z2455⟩,Z3519⟩,⟨⟨Z760,Z4556,Z760,Z760⟩,⟨(R u91 Z1591 91),Z5962,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u119 (R u101 Z2729 101) 119),(R (R Z7637 u46 46) u110 110),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3835⟩,⟨⟨(R u91 Z980 91),Z4714,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6338,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2942 121),Z4068⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4276,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4837 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2263 108),Z6907,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3271⟩,⟨⟨Z648,Z4438,Z648,Z648⟩,⟨(R Z1498 u85 85),Z5159,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2560,Z7252,Z2560,Z2560⟩,Z3591⟩,⟨⟨Z781,Z4596,Z781,Z781⟩,⟨Z1644,Z6047,Z1644,Z1644⟩,⟨Z2802,(R (R (R Z7758 u46 46) u110 110) u128 128),Z2802,Z2802⟩,Z3880⟩,⟨⟨(R u116 Z1028 116),(R (R Z4744 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1960 37),(R (R Z6471 u46 46) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2974 121),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1033 116),(R (R Z4751 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1986 101),Z6522,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z475,Z4288,Z475,Z475⟩,⟨Z1324,(R (R Z4843 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u108 Z2269 108),Z6927,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3276⟩,⟨⟨Z670,Z4452,Z670,Z670⟩,⟨Z1506,Z5172,Z1506,Z1506⟩,⟨(R u116 Z2570 116),(R (R Z7278 u46 46) u110 110),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3613⟩,⟨⟨Z793,Z4610,Z793,Z793⟩,⟨(R Z1655 u128 128),(R (R Z6077 u46 46) u110 110),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u119 Z2837 119),(R (R (R Z7807 u46 46) u110 110) u128 128),(R u119 Z2837 119),(R u119 Z2837 119)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4162,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1140,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1140,Z1140⟩,⟨Z2054,(R (R Z6662 u46 46) u110 110),Z2054,Z2054⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u27 Z531 27),(R Z4324 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R (R Z6995 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3375⟩,⟨⟨Z702,Z4494,Z702,Z702⟩,⟨Z1538,(R Z5460 u22 22),Z1538,Z1538⟩,⟨(R u116 Z2674 116),(R (R Z7385 u46 46) u110 110),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3694⟩,⟨⟨(R Z828 u72 72),Z4652,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u35 Z1773 35),Z6158,(R u35 Z1773 35),(R u35 Z1773 35)⟩,Z2875,(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4204,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u119 Z1194 119),(R (R Z4796 u8 8) u72 72),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6764,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z591 u44 44),(R Z4362 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1397 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,(R (R Z7112 u46 46) u110 110),Z2427,Z2427⟩,Z3456⟩,⟨⟨Z733,Z4532,Z733,Z733⟩,⟨(R u27 Z1559 27),Z5847,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2690 116),(R (R Z7476 u46 46) u110 110),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3783⟩,⟨⟨(R Z934 u66 66),Z4688,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u108 Z1862 108),Z6254,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2929 57),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4250,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1242,(R (R Z4814 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u108 Z2252 108),(R (R Z6842 u46 46) u110 110),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3234⟩,⟨⟨(R u108 Z611 108),Z4410,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1429 91),(R Z5099 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2479 108),Z7204,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3563⟩,⟨⟨Z768,Z4568,Z768,Z768⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7673 u46 46) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3860⟩,⟨⟨(R Z1011 u52 52),Z4724,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1902 101),Z6370,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2947 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4136,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4756 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1999 101),(R (R Z6547 u46 46) u110 110),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z492,Z4296,Z492,Z492⟩,⟨Z1344,(R (R Z4852 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2273 108),Z6938,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3280⟩,⟨⟨Z674,Z4460,Z674,Z674⟩,⟨Z1513,Z5177,Z1513,Z1513⟩,⟨(R u116 Z2579 116),Z7299,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3632⟩,⟨⟨(R Z803 u8 8),Z4620,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6084,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u119 Z2847 119),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u85 85),(R (R Z4776 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2061 u72 72),Z6719,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z548 91),(R Z4334 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1383 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2383,(R Z7015 u128 128),Z2383,Z2383⟩,Z3385⟩,⟨⟨Z709,Z4506,Z709,Z709⟩,⟨Z1542,(R Z5507 u22 22),Z1542,Z1542⟩,⟨(R u116 Z2678 116),(R (R Z7405 u46 46) u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3713⟩,⟨⟨(R Z878 u85 85),Z4660,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1818,Z6178,Z1818,Z1818⟩,(R u119 Z2889 119),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4214,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1208,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1208,Z1208⟩,⟨(R u108 Z2145 108),Z6782,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3173⟩,⟨⟨Z596,Z4372,Z596,Z596⟩,⟨(R u27 Z1401 27),Z5051,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,(R Z7136 u128 128),Z2432,Z2432⟩,Z3470⟩,⟨⟨Z752,Z4540,Z752,Z752⟩,⟨(R u27 Z1570 27),Z5851,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2694 116),(R (R Z7516 u46 46) u110 110),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3792⟩,⟨⟨(R u27 Z945 27),Z4700,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),(R (R Z6271 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2933 121),Z4052⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4258,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z4823 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2256 108),(R (R Z6869 u46 46) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z628,Z4422,Z628,Z628⟩,⟨(R u21 Z1455 21),Z5132,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),Z7210,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3569⟩,⟨⟨Z773,Z4578,Z773,Z773⟩,⟨Z1622,(R (R Z6006 u46 46) u110 110),Z1622,Z1622⟩,⟨Z2790,(R (R Z7706 u46 46) u110 110),Z2790,Z2790⟩,Z3864⟩,⟨⟨Z1018,Z4732,Z1018,Z1018⟩,⟨(R u101 Z1934 101),(R (R Z6379 u46 46) u110 110),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2951 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4144,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1132,(R (R Z4760 u8 8) u72 72),Z1132,Z1132⟩,⟨(R Z2032 u38 38),(R Z6566 u128 128),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z506 u66 66),Z4306,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1351,(R (R Z4857 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u37 Z2287 37),Z6948,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3284⟩,⟨⟨Z682,Z4470,Z682,Z682⟩,⟨Z1528,Z5188,Z1528,Z1528⟩,⟨(R u116 Z2583 116),(R (R Z7314 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3645⟩,⟨⟨Z813,Z4634,Z813,Z813⟩,⟨Z1726,Z6114,Z1726,Z1726⟩,(R u119 Z2854 119),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4180,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1151 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u57 Z2067 57),Z6731,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),(R Z4344 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z7043,Z2392,Z2392⟩,Z3415⟩,⟨⟨(R Z719 u110 110),Z4516,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1546,Z5735,Z1546,Z1546⟩,⟨(R u116 Z2682 116),Z7434,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3722⟩,⟨⟨Z918,Z4668,Z918,Z918⟩,⟨Z1831,(R (R Z6210 u46 46) u110 110),Z1831,Z1831⟩,(R u116 Z2897 116),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4228,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R (R Z4805 u8 8) u22 22) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2168 u110 110),Z6790,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3202⟩,⟨⟨Z603,Z4384,Z603,Z603⟩,⟨(R u91 Z1421 91),Z5066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,Z7173,Z2443,Z2443⟩,Z3512⟩,⟨⟨Z757,Z4548,Z757,Z757⟩,⟨(R u91 Z1585 91),Z5954,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2698 116),(R (R Z7554 u46 46) u110 110),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3823⟩,⟨⟨(R u91 Z973 91),Z4708,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),Z6310,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2939 121),(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4266,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,(R (R Z4831 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u108 Z2260 108),Z6891,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3268⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4432,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1494 u85 85),Z5144,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2547,(R (R Z7242 u46 46) u110 110),Z2547,Z2547⟩,Z3575⟩,⟨⟨Z777,Z4586,Z777,Z777⟩,⟨Z1635,Z6018,Z1635,Z1635⟩,⟨Z2799,Z7745,Z2799,Z2799⟩,Z3874⟩,⟨⟨(R u116 Z1025 116),(R (R Z4738 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1941 101),Z6462,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2955 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4154,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1136,(R (R Z4765 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6608 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3052⟩,⟨⟨(R Z511 u66 66),(R Z4316 u22 22),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1357,(R (R Z4865 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u37 Z2296 37),Z6974,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3339⟩,⟨⟨(R Z694 u46 46),Z4482,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1533,Z5192,Z1533,Z1533⟩,⟨Z2594,(R (R Z7356 u46 46) u110 110),Z2594,Z2594⟩,Z3670⟩,⟨⟨Z822,Z4642,Z822,Z822⟩,⟨(R Z1760 u66 66),(R (R Z6145 u46 46) u110 110),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u119 Z2858 119),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4190,Z175,Z175⟩,⟨Z1182,(R (R Z4787 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2100 121),Z6748,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z576,(R Z4354 u22 22),Z576,Z576⟩,⟨(R u91 Z1393 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2411,Z7072,Z2411,Z2411⟩,Z3439⟩,⟨⟨(R Z723 u110 110),Z4524,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1551,Z5749,Z1551,Z1551⟩,⟨(R u116 Z2686 116),Z7448,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3760⟩,⟨⟨Z927,Z4678,Z927,Z927⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6222,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2916 57),(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4240,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1232,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1232,Z1232⟩,⟨(R u108 Z2203 108),Z6821,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u108 Z607 108),Z4402,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1425 91),Z5072,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2458 u44 44) u46 46),(R Z7187 u128 128),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3522⟩,⟨⟨Z761,Z4560,Z761,Z761⟩,⟨(R u91 Z1592 91),Z5966,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),Z7644,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3841⟩,⟨⟨(R u91 Z982 91),Z4716,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),Z6340,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2943 121),Z4070⟩⟩,⟨⟨⟨Z455,Z4278,Z455,Z455⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4838 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),(R (R Z6911 u46 46) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3272⟩,⟨⟨Z665,Z4440,Z665,Z665⟩,⟨(R Z1499 u85 85),Z5162,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2562 u52 52),(R Z7256 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3593⟩,⟨⟨Z783,Z4598,Z783,Z783⟩,⟨Z1646,Z6054,Z1646,Z1646⟩,⟨Z2803,(R Z7762 u128 128),Z2803,Z2803⟩,Z3881⟩,⟨⟨Z1029,(R (R Z4747 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1962 37),(R (R Z6472 u46 46) u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2975 121),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4130 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1034 116),(R (R Z4752 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6538,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R u121 Z2980 121)⟩,⟨⟨Z478,Z4290,Z478,Z478⟩,⟨Z1329,(R (R Z4846 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u108 Z2270 108),Z6932,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3277⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨Z1507,Z5174,Z1507,Z1507⟩,⟨(R u116 Z2571 116),(R (R Z7280 u46 46) u110 110),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3614⟩,⟨⟨(R Z799 u8 8),Z4612,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1656 u128 128),(R (R Z6078 u46 46) u110 110),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u119 Z2839 119),(R (R Z7834 u46 46) u110 110),(R u119 Z2839 119),(R u119 Z2839 119)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4164,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1141,(R (R Z4770 u8 8) u72 72),Z1141,Z1141⟩,⟨Z2058,(R (R Z6664 u46 46) u110 110),Z2058,Z2058⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u91 Z541 91),(R Z4326 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z6996,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3378⟩,⟨⟨Z703,Z4498,Z703,Z703⟩,⟨Z1539,(R Z5473 u22 22),Z1539,Z1539⟩,⟨(R u116 Z2675 116),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3696⟩,⟨⟨(R Z829 u72 72),Z4654,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R Z6166 u128 128),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,Z2879,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4206,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4797 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6771,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3155⟩,⟨⟨Z592,(R Z4366 u22 22),Z592,Z592⟩,⟨(R u27 Z1398 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,(R (R Z7122 u46 46) u110 110),Z2429,Z2429⟩,Z3462⟩,⟨⟨Z739,Z4534,Z739,Z739⟩,⟨(R u27 Z1564 27),Z5848,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2691 116),(R (R (R Z7478 u46 46) u110 110) u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3784⟩,⟨⟨(R Z935 u66 66),Z4690,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u116 Z1863 116),Z6255,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2930 121),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4252,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1245,(R (R Z4815 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u108 Z2253 108),(R Z6847 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u119 Z3251 119)⟩,⟨⟨Z612,Z4412,Z612,Z612⟩,⟨(R u91 Z1430 91),(R Z5100 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2485 u110 110) u128 128),Z7205,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3564⟩,⟨⟨Z770,Z4572,Z770,Z770⟩,⟨Z1615,Z5990,Z1615,Z1615⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7675 u46 46) u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3861⟩,⟨⟨(R Z1013 u52 52),Z4726,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1903 101),Z6372,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2948 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R Z4757 u8 8) u72 72),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u119 (R u101 Z2000 101) 119),(R (R Z6548 u46 46) u110 110),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z497,Z4298,Z497,Z497⟩,⟨Z1345,(R (R Z4853 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u108 Z2274 108),(R (R Z6940 u46 46) u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3281⟩,⟨⟨Z676,Z4462,Z676,Z676⟩,⟨Z1519,Z5180,Z1519,Z1519⟩,⟨(R u116 Z2580 116),(R (R Z7301 u46 46) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3635⟩,⟨⟨Z804,Z4622,Z804,Z804⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6098 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u119 Z2850 119),(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4174,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u85 85),(R (R Z4777 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2062 u72 72),Z6721,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z550 91),(R Z4336 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2386,(R (R Z7022 u46 46) u110 110),Z2386,Z2386⟩,Z3386⟩,⟨⟨Z711,Z4510,Z711,Z711⟩,⟨Z1543,Z5713,Z1543,Z1543⟩,⟨(R u116 Z2679 116),Z7408,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3716⟩,⟨⟨Z883,Z4662,Z883,Z883⟩,⟨(R u35 Z1819 35),Z6194,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u119 (R u116 Z2891 116) 119),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4218,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1210,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1210,Z1210⟩,⟨(R u108 Z2147 108),Z6785,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3181 u46 46)⟩,⟨⟨(R u108 Z598 108),Z4374,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1402 27),Z5052,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,(R (R Z7146 u46 46) u110 110),Z2433,Z2433⟩,Z3472⟩,⟨⟨Z753,Z4542,Z753,Z753⟩,⟨(R u27 Z1572 27),Z5870,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2695 116),(R (R Z7525 u46 46) u110 110),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3810⟩,⟨⟨(R u27 Z954 27),Z4702,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),Z6294,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2934 121),Z4054⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4260,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z4826 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2257 108),(R (R Z6871 u46 46) u110 110),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3265⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4426,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1470,Z5135,Z1470,Z1470⟩,⟨(R u121 Z2529 121),Z7228,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3570⟩,⟨⟨Z774,Z4580,Z774,Z774⟩,⟨Z1626,(R (R Z6007 u46 46) u110 110),Z1626,Z1626⟩,⟨Z2792,(R (R Z7718 u46 46) u110 110),Z2792,Z2792⟩,Z3866⟩,⟨⟨(R u116 Z1019 116),(R (R Z4733 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1935 101),(R (R Z6380 u46 46) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2952 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4146,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1133,(R (R Z4761 u8 8) u72 72),Z1133,Z1133⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6605 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z507 u66 66),Z4308,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1354,(R (R Z4858 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u37 Z2290 37),Z6949,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3331⟩,⟨⟨Z683,Z4472,Z683,Z683⟩,⟨Z1529,Z5189,Z1529,Z1529⟩,⟨Z2586,(R (R Z7337 u46 46) u110 110),Z2586,Z2586⟩,Z3661⟩,⟨⟨Z815,Z4636,Z815,Z815⟩,⟨(R (R Z1733 u33 33) u38 38),Z6126,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u119 Z2855 119),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4182,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u21 Z1160 21),(R (R Z4783 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2076 57),Z6733,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),(R Z4346 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1389 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2395,(R (R Z7047 u46 46) u110 110),Z2395,Z2395⟩,Z3432⟩,⟨⟨(R Z720 u110 110),Z4518,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1547,Z5736,Z1547,Z1547⟩,⟨(R u116 Z2683 116),(R (R Z7438 u46 46) u110 110),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3750⟩,⟨⟨Z920,Z4670,Z920,Z920⟩,⟨(R u108 Z1855 108),(R (R Z6211 u46 46) u110 110),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u116 Z2898 116),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,Z4230,Z293,Z293⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z4806 u8 8) u22 22) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2170,(R Z6792 u128 128),Z2170,Z2170⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u108 Z604 108),Z4388,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1422 91),Z5067,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2444,Z7178,Z2444,Z2444⟩,Z3515⟩,⟨⟨Z758,Z4550,Z758,Z758⟩,⟨(R u91 Z1586 91),Z5955,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2699 116),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3830⟩,⟨⟨(R u91 Z977 91),Z4710,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R (R Z6326 u46 46) u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2940 121),(R Z4064 u22 22)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4270,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4834 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2261 108),(R (R Z6895 u46 46) u110 110),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3269⟩,⟨⟨Z645,Z4434,Z645,Z645⟩,⟨(R Z1495 u85 85),Z5155,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2548,Z7243,Z2548,Z2548⟩,Z3578⟩,⟨⟨Z778,Z4588,Z778,Z778⟩,⟨Z1640,Z6030,Z1640,Z1640⟩,⟨Z2800,(R (R Z7754 u46 46) u110 110),Z2800,Z2800⟩,Z3875⟩,⟨⟨Z1026,(R (R Z4740 u8 8) u72 72),Z1026,Z1026⟩,⟨(R Z1957 u110 110),(R (R Z6469 u46 46) u110 110),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u57 Z2956 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4156,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1137,(R (R Z4766 u8 8) u72 72),Z1137,Z1137⟩,⟨Z2048,Z6618,Z2048,Z2048⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z512,(R Z4318 u22 22),Z512,Z512⟩,⟨Z1358,(R (R Z4866 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u101 Z2313 101),(R (R Z6976 u46 46) u110 110),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3341⟩,⟨⟨Z698,Z4488,Z698,Z698⟩,⟨Z1534,(R Z5213 u22 22),Z1534,Z1534⟩,⟨(R (R Z2616 u52 52) u55 55),Z7357,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3689⟩,⟨⟨(R Z824 u72 72),Z4644,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1761 u66 66),(R (R Z6146 u46 46) u110 110),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2859,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R Z4194 u22 22),Z176,Z176⟩,⟨(R u119 Z1183 119),(R (R Z4788 u8 8) u72 72),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u121 Z2106 121),Z6749,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z588 u44 44),(R Z4356 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,(R (R Z4898 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2414,Z7074,Z2414,Z2414⟩,Z3441⟩,⟨⟨Z724,Z4526,Z724,Z724⟩,⟨Z1553,Z5751,Z1553,Z1553⟩,⟨(R u116 Z2687 116),(R Z7452 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3763⟩,⟨⟨(R Z930 u66 66),Z4680,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u108 Z1859 108),Z6224,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2917 57),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4242,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1236,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1236,Z1236⟩,⟨(R Z2222 u99 99),(R (R Z6823 u46 46) u110 110),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R Z3209 u110 110)⟩,⟨⟨Z608,Z4404,Z608,Z608⟩,⟨(R u91 Z1426 91),(R Z5073 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2466 108),Z7188,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3545⟩,⟨⟨Z764,Z4562,Z764,Z764⟩,⟨(R u91 Z1596 91),Z5969,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u119 (R u101 Z2738 101) 119),(R (R Z7646 u46 46) u110 110),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3854⟩,⟨⟨Z985,Z4718,Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z6346 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2944 121),Z4072⟩⟩,⟨⟨⟨Z459,Z4280,Z459,Z459⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4839 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2266 108),Z6922,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3273⟩,⟨⟨Z666,Z4442,Z666,Z666⟩,⟨Z1500,Z5165,Z1500,Z1500⟩,⟨(R Z2564 u52 52),(R (R Z7266 u46 46) u110 110),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3596⟩,⟨⟨Z787,Z4604,Z787,Z787⟩,⟨Z1649,Z6062,Z1649,Z1649⟩,⟨Z2804,(R Z7767 u128 128),Z2804,Z2804⟩,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u116 Z1030 116),(R (R Z4748 u8 8) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6494,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R u121 Z2976 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4132 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1035 116),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1988 101),(R (R Z6545 u46 46) u110 110),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z482 u9 9),Z4292,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1330,(R (R Z4847 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u108 Z2271 108),Z6935,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3278⟩,⟨⟨Z672,Z4456,Z672,Z672⟩,⟨Z1510,Z5175,Z1510,Z1510⟩,⟨Z2577,(R (R (R Z7282 u46 46) u110 110) u128 128),Z2577,Z2577⟩,Z3616⟩,⟨⟨(R Z801 u8 8),Z4616,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1657 u128 128),(R (R Z6079 u46 46) u110 110),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u119 Z2840 119),(R (R (R Z7836 u46 46) u110 110) u128 128),(R u119 Z2840 119),(R u119 Z2840 119)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4166,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1142 u85 85),(R (R Z4771 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2059 u72 72),(R (R (R Z6670 u46 46) u110 110) u128 128),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u91 Z544 91),(R Z4328 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2325 u110 110),(R (R Z7010 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3382⟩,⟨⟨Z705,Z4500,Z705,Z705⟩,⟨Z1540,(R Z5478 u22 22),Z1540,Z1540⟩,⟨(R u116 Z2676 116),Z7399,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3707⟩,⟨⟨(R u65 Z859 65),Z4656,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u35 (R (R Z1788 u3 3) u33 33) 35),Z6170,(R u35 (R (R Z1788 u3 3) u33 33) 35),(R u35 (R (R Z1788 u3 3) u33 33) 35)⟩,(R u119 (R u116 Z2886 116) 119),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4210,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1201,(R (R Z4798 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2141 u44 44),(R (R Z6773 u46 46) u110 110),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3158⟩,⟨⟨Z593,(R Z4368 u22 22),Z593,Z593⟩,⟨(R u27 Z1399 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,(R (R Z7131 u46 46) u110 110),Z2430,Z2430⟩,Z3463⟩,⟨⟨Z747,Z4536,Z747,Z747⟩,⟨(R u27 Z1565 27),Z5849,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2692 116),(R (R Z7506 u46 46) u110 110),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3786⟩,⟨⟨Z936,Z4692,Z936,Z936⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6269 u46 46) u110 110),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2931 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z4254 u22 22),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1248 u72 72),(R (R Z4819 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2254 108),(R (R Z6857 u46 46) u110 110),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u119 Z3252 119)⟩,⟨⟨Z618,Z4416,Z618,Z618⟩,⟨Z1446,Z5117,Z1446,Z1446⟩,⟨(R u57 Z2490 57),Z7207,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3566⟩,⟨⟨Z771,Z4574,Z771,Z771⟩,⟨Z1620,Z5998,Z1620,Z1620⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7677 u46 46) u110 110) u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3862⟩,⟨⟨(R Z1014 u52 52),Z4728,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1904 101),(R (R Z6377 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2949 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4758 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2011,Z6550,Z2011,Z2011⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z498,Z4300,Z498,Z498⟩,⟨Z1347,(R (R Z4855 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u108 Z2275 108),(R Z6945 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3282⟩,⟨⟨Z677,Z4466,Z677,Z677⟩,⟨(R Z1524 u22 22),Z5182,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u116 Z2581 116),Z7309,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3642⟩,⟨⟨Z806,Z4624,Z806,Z806⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6102,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u119 Z2852 119),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4176,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1146 u85 85),(R (R Z4780 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2063 u72 72),Z6723,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),(R Z4340 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R (R Z7024 u46 46) u110 110),Z2388,Z2388⟩,Z3388⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨Z1544,Z5714,Z1544,Z1544⟩,⟨(R u116 Z2680 116),(R Z7410 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3718⟩,⟨⟨Z898,Z4664,Z898,Z898⟩,⟨(R u35 Z1822 35),Z6196,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u119 (R u116 Z2892 116) 119),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4220,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1219,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1219,Z1219⟩,⟨(R u108 Z2157 108),(R (R Z6787 u46 46) u110 110),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u108 Z600 108),Z4378,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1403 27),Z5062,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,(R (R Z7158 u46 46) u110 110),Z2434,Z2434⟩,Z3475⟩,⟨⟨Z754,Z4544,Z754,Z754⟩,⟨(R u91 Z1580 91),Z5879,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2696 116),(R (R Z7540 u46 46) u110 110),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3811⟩,⟨⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z6301,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2935 121),Z4058⟩⟩,⟨⟨⟨Z352,Z4262,Z352,Z352⟩,⟨(R Z1252 u72 72),(R (R Z4827 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2258 108),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3266⟩,⟨⟨(R Z642 u5 5),Z4428,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1483,Z5137,Z1483,Z1483⟩,⟨Z2537,(R (R Z7232 u46 46) u110 110),Z2537,Z2537⟩,Z3572⟩,⟨⟨Z775,Z4582,Z775,Z775⟩,⟨Z1627,(R (R Z6008 u46 46) u110 110),Z1627,Z1627⟩,⟨Z2794,(R (R (R Z7722 u46 46) u110 110) u128 128),Z2794,Z2794⟩,Z3868⟩,⟨⟨Z1021,(R (R Z4735 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1937 101),Z6390,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2953 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4150,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1134,(R (R Z4762 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6606 u46 46) u110 110),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z509 u66 66),Z4310,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1355,(R (R Z4861 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u37 Z2291 37),Z6951,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3333⟩,⟨⟨Z685,Z4476,Z685,Z685⟩,⟨Z1530,Z5190,Z1530,Z1530⟩,⟨Z2587,(R (R Z7347 u46 46) u110 110),Z2587,Z2587⟩,Z3663⟩,⟨⟨Z816,Z4638,Z816,Z816⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,(R u119 Z2856 119),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4184,Z141,Z141⟩,⟨Z1180,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z6738,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,(R Z4348 u22 22),Z560,Z560⟩,⟨(R u91 Z1390 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z7052 u128 128),Z2401,Z2401⟩,Z3433⟩,⟨⟨(R Z721 u110 110),Z4520,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1549,Z5737,Z1549,Z1549⟩,⟨(R u116 Z2684 116),Z7439,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3756⟩,⟨⟨Z922,Z4672,Z922,Z922⟩,⟨(R u116 Z1856 116),(R (R Z6212 u46 46) u110 110),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2901,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4234,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1228,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1228,Z1228⟩,⟨(R Z2193 u44 44),(R (R Z6800 u46 46) u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3206 u128 128)⟩,⟨⟨Z605,Z4396,Z605,Z605⟩,⟨(R u91 Z1423 91),Z5070,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2445,Z7180,Z2445,Z2445⟩,Z3517⟩,⟨⟨Z759,Z4552,Z759,Z759⟩,⟨(R u91 Z1590 91),Z5958,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7633,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3833⟩,⟨⟨(R u91 Z979 91),Z4712,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z6328 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2941 121),Z4066⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4272,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4836 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),Z6905,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3270⟩,⟨⟨Z647,Z4436,Z647,Z647⟩,⟨Z1496,Z5158,Z1496,Z1496⟩,⟨Z2558,(R (R Z7251 u46 46) u110 110),Z2558,Z2558⟩,Z3579⟩,⟨⟨Z780,Z4592,Z780,Z780⟩,⟨Z1643,Z6045,Z1643,Z1643⟩,⟨Z2801,(R (R Z7756 u46 46) u110 110),Z2801,Z2801⟩,Z3876⟩,⟨⟨Z1027,(R (R Z4742 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 (R u35 Z1959 35) 37),(R (R Z6470 u46 46) u110 110),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,(R u121 Z2973 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4158,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1138,(R (R Z4767 u8 8) u72 72),Z1138,Z1138⟩,⟨Z2049,(R Z6626 u128 128),Z2049,Z2049⟩,(R Z3074 u52 52)⟩,⟨⟨(R u27 Z518 27),(R Z4320 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),Z6982,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3372⟩,⟨⟨Z699,Z4490,Z699,Z699⟩,⟨Z1535,(R Z5318 u22 22),Z1535,Z1535⟩,⟨(R u119 (R u116 Z2621 116) 119),(R (R Z7371 u46 46) u110 110),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩,Z3690⟩,⟨⟨(R Z825 u72 72),Z4646,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1762 u66 66),(R (R Z6147 u46 46) u110 110),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2873,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z4196 u22 22),Z187,Z187⟩,⟨(R u119 Z1184 119),(R (R Z4791 u8 8) u72 72),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2112,(R (R Z6758 u46 46) u110 110),Z2112,Z2112⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z589 u44 44),(R Z4358 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1395 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,(R (R Z7076 u46 46) u110 110),Z2418,Z2418⟩,Z3443⟩,⟨⟨Z726,Z4528,Z726,Z726⟩,⟨(R u27 Z1554 27),Z5783,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2688 116),(R (R Z7462 u46 46) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3775⟩,⟨⟨(R Z932 u66 66),Z4682,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u116 Z1860 116),Z6238,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2924 57),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z4244,Z300,Z300⟩,⟨Z1238,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1238,Z1238⟩,⟨(R u108 Z2250 108),Z6829,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u108 Z609 108),Z4406,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1427 91),Z5086,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2468 108),Z7192,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3546⟩,⟨⟨Z765,Z4564,Z765,Z765⟩,⟨(R u91 Z1597 91),Z5970,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7649,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3858⟩,⟨⟨Z989,Z4720,Z989,Z989⟩,⟨(R u101 Z1899 101),Z6358,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2945 121),Z4074⟩⟩,⟨⟨⟨Z471,Z4284,Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4841 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2267 108),Z6924,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3274⟩,⟨⟨Z668,Z4444,Z668,Z668⟩,⟨Z1501,Z5169,Z1501,Z1501⟩,⟨(R Z2567 u52 52),Z7267,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3598⟩,⟨⟨Z789,Z4606,Z789,Z789⟩,⟨Z1653,Z6064,Z1653,Z1653⟩,⟨Z2805,(R (R Z7803 u46 46) u110 110),Z2805,Z2805⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u116 Z1031 116),(R (R Z4749 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 (R u35 Z1971 35) 37),(R (R Z6510 u46 46) u110 110),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u121 Z2977 121),Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24162 ok24162)
