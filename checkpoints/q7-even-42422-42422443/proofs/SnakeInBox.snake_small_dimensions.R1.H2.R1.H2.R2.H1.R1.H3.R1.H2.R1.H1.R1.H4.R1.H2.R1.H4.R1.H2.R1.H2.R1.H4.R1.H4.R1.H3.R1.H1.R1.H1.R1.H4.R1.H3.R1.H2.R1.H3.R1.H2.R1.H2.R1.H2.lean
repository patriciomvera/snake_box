import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s16278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8191093033839028895752) (lf 57349) (lf 57349)) (lf 846777897163571364) (lf 16040943843) (lf 878307491728326696)) (node (node (lf 9887652997285959254020) (lf 7231970431693979353102) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 9298023808193998979228) (lf 974951) (lf 1117018065000661092)) (node (node (lf 6241624093) (lf 999907975236386886) (lf 6241624093) (lf 6241624093)) (lf 1695943) (lf 3178761) (lf 9371909845535072895004)) (node (lf 1384585) (lf 1826911) (lf 3195211) (lf 78073312280590))) (node (node (node (lf 1597603) (lf 1062924286098636808) (lf 1597603) (lf 1597603)) (lf 4362543157) (lf 138554371817700) (lf 1144021519279570988)) (node (node (lf 9731956877) (lf 1071934784022478862) (lf 9731956877) (lf 9731956877)) (lf 532537) (lf 17114816747) (lf 711654512695427100)) (node (lf 6375858207) (lf 14698602707) (lf 3178773) (lf 123152819290184)) (node (lf 12684992677) (lf 6510338141) (lf 3277151) (lf 1112511164757819428))) (node (node (node (lf 13221601413) (lf 8191048000041778364428) (lf 13221601413) (lf 13221601413)) (lf 12819341499) (lf 1076488969238724782) (lf 1144021520219095098)) (node (node (lf 10182981059645553180690) (lf 7305757420083579682852) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 116561454579844) (lf 139105000063164) (lf 1135030261064368224)) (node (lf 1351717) (lf 14967038151) (lf 3375401) (lf 738665113665699848)) (node (lf 1433767) (lf 16443613413) (lf 3473779) (lf 129754385449052))) (node (node (node (lf 40134926082057) (lf 1062926485121892364) (lf 40134926082057) (lf 40134926082057)) (lf 139101174472891) (lf 8121131061) (lf 138551552344136)) (node (node (lf 981871590655615122) (lf 8191246184813662093372) (lf 981871590655615122) (lf 981871590655615122)) (lf 876635) (lf 8523751489) (lf 9298122867041077215256)) (node (lf 3154452519) (lf 6241869907) (lf 3440955) (lf 806234502648332300)) (node (lf 105564794618024) (lf 15504023721) (lf 878307490654584856) (lf 6051171642093026263048)))) (node (node (node (node (lf 286739) (lf 8191201120230085984264) (lf 286739) (lf 286739)) (lf 1098981675319574692) (lf 2056427) (lf 107213658914856)) (node (node (lf 94568470151309) (lf 8781496933888400261134) (lf 94568470151309) (lf 94568470151309)) (lf 4228341807) (lf 2023655) (lf 1135033563021803622)) (node (node (lf 51131384569869) (lf 8781650087062056714310) (lf 51131384569869) (lf 51131384569869)) (lf 14966972615) (lf 3178765) (lf 94565516771372)) (node (lf 128655344107682) (lf 69825364418591) (lf 3408215) (lf 1062927584633184270))) (node (node (node (lf 2483101701) (lf 8781713103371979554824) (lf 2483101701) (lf 2483101701)) (lf 4362543129) (lf 1957999) (lf 107214061568046)) (node (node (lf 9731940489) (lf 8191093043734633545754) (lf 9731940489) (lf 9731940489)) (lf 565315) (lf 9372081034554964132026) (lf 1008893187614048286)) (node (lf 999903581552459918) (lf 5704933445) (lf 3326229) (lf 1008922872280514644)) (node (lf 15906218125) (lf 1859683) (lf 3178861) (lf 1112511166368432188))) (node (node (node (lf 4764803079) (lf 846753701934104588) (lf 4764803079) (lf 4764803079)) (lf 16845856923) (lf 111830139851395718072385586) (lf 1008913531800387648)) (node (node (lf 5838725143) (lf 7305793448880598712356) (lf 5838725143) (lf 5838725143)) (lf 56630687899719) (lf 1148555360443678942) (lf 1144039659342381156)) (node (lf 55528357437477) (lf 15101255893) (lf 3391789) (lf 98415418245128)) (node (lf 16040583343) (lf 15369543845) (lf 3449251) (lf 1112519964743286878))) (node (node (node (lf 684626317392527492) (lf 8781713105571002810380) (lf 684626317392527492) (lf 684626317392527492)) (lf 139100906021021) (lf 16980582645) (lf 1117009268907638868)) (node (node (lf 1286173) (lf 8707863105269526151228) (lf 1286173) (lf 1286173)) (lf 1925327) (lf 8389599297) (lf 1143997876692451352)) (node (lf 1384489) (lf 6376087579) (lf 3547567) (lf 135799082024972)) (node (lf 105564660367504) (lf 136354878750888) (lf 1144021517937393688) (lf 8190993954647226564616)))) (node (node (node (node (lf 1204357) (lf 8191237149027105013768) (lf 1204357) (lf 1204357)) (lf 1515699) (lf 68727060930605) (lf 878300894926897196)) (node (node (lf 9961448981879698046982) (lf 8707745986390446866446) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 17114341567) (lf 2040053) (lf 138551552344176)) (node (lf 12617752716) (lf 16040714383) (lf 3293453) (lf 98963563282484)) (node (lf 59927477723173) (lf 105785658228184424395685918) (lf 3178845) (lf 84668569772058))) (node (node (node (lf 4630618117) (lf 7231763265011608305676) (lf 4630618117) (lf 4630618117)) (lf 12416622761) (lf 69826572574767) (lf 107214463893556)) (node (node (lf 221203) (lf 8781532969282489057306) (lf 221203) (lf 221203)) (lf 1728707) (lf 8389500989) (lf 1026915282704957484)) (node (lf 6510092313) (lf 14295916741) (lf 3326235) (lf 1144050653250650224)) (node (lf 15906349229) (lf 59930162520133) (lf 3342701) (lf 108857825738803))) (node (node (node (lf 9597689991) (lf 7305793435686459179020) (lf 9597689991) (lf 9597689991)) (lf 68723570860085) (lf 2056419) (lf 1116999922857476160)) (node (node (lf 466969) (lf 891802892347424804) (lf 466969) (lf 466969)) (lf 1035945575865442498) (lf 9408965512754617893054) (lf 702645112269930520)) (node (lf 125906229469349) (lf 16711868569) (lf 3473717) (lf 999873892053663752)) (node (lf 11745468561) (lf 134705543946405) (lf 3416479) (lf 6936606350433440595976))) (node (node (node (lf 756688309946753156) (lf 8707556835206096961550) (lf 756688309946753156) (lf 756688309946753156)) (lf 106115557073053) (lf 16980549861) (lf 1135024766928781398)) (node (node (lf 1946378253) (lf 8191246189211708604484) (lf 1946378253) (lf 1946378253)) (lf 128657491869890) (lf 8121098337) (lf 711654510547943452)) (node (lf 1333096278779019272) (lf 1126021967331868826) (lf 3260741) (lf 1071955127001006092)) (node (lf 417811) (lf 1925227) (lf 1008913529384468508) (lf 7231817306008113594376)))) (node (node (node (node (lf 1335431) (lf 8191246156226359771144) (lf 1335431) (lf 1335431)) (lf 1466519) (lf 13429788193594314407980) (lf 1026927928967725100)) (node (node (lf 81605370723245044522893318) (lf 8707754993589701623822) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 17114325167) (lf 17114833147) (lf 1144050657881211000)) (node (lf 2080563215) (lf 1687696) (lf 3244303) (lf 1144019866925006912)) (node (lf 1417381) (lf 8265145767599913156766) (lf 3293533) (lf 1112496871106445348))) (node (node (node (lf 9463472261) (lf 8707502790911056789516) (lf 9463472261) (lf 9463472261)) (lf 12953526425) (lf 110621361578709332567638062) (lf 1135014320561684532)) (node (node (lf 5704687641) (lf 1062934181703286810) (lf 5704687641) (lf 5704687641)) (lf 11953868501719538221060) (lf 139104664527037) (lf 139647641436232)) (node (lf 1335331) (lf 12618104422856248672278) (lf 3326241) (lf 806222407751811080)) (node (lf 1433647) (lf 15906676963) (lf 3285391) (lf 1062958375723958342))) (node (node (node (lf 10134610055) (lf 8781532961585907662860) (lf 10134610055) (lf 10134610055)) (lf 95509714830349899919622172) (lf 1728691) (lf 123151745351691)) (node (node (lf 85232590831888008332066826) (lf 8781650068370359042084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 180324806475844) (lf 8523849793) (lf 1143997876692123672)) (node (lf 8412490009117514285188) (lf 16711950489) (lf 3473719) (lf 806222408020246540)) (node (lf 12953428137) (lf 15504007367) (lf 125357412974692) (lf 8190984947447971807240))) (node (node (node (lf 1155085) (lf 738668410388643854) (lf 1155085) (lf 1155085)) (lf 139100905971885) (lf 16443547829) (lf 1117015865977405536)) (node (node (lf 499741) (lf 1062957271447470148) (lf 499741) (lf 499741)) (lf 5302181903) (lf 3195139) (lf 8264952078723155656732)) (node (lf 1384613) (lf 12839366271999406669852) (lf 3211591) (lf 1112496869630050318)) (node (lf 1466515) (lf 16040960235) (lf 1144021518205829148) (lf 6936714436824497684488))))) (node (node (node (node (node (lf 155653) (lf 8707601867903835865096) (lf 155653) (lf 155653)) (lf 9002857885867424759972) (lf 16846282987) (lf 107213658587176)) (node (node (lf 95118293082253) (lf 846754801445732366) (lf 95118293082253) (lf 95118293082253)) (lf 4362592315) (lf 974935) (lf 1135032463510175844)) (node (node (lf 4093878285) (lf 1062958370959097926) (lf 4093878285) (lf 4093878285)) (lf 1827023) (lf 3211529) (lf 9371954881531346681884)) (node (lf 102266259734690) (lf 69825498701911) (lf 3260747) (lf 135799216242702))) (node (node (node (lf 1089541) (lf 1071931485487595528) (lf 1089541) (lf 1089541)) (lf 3825639465) (lf 130307833233580) (lf 107214061240366)) (node (node (lf 9731956873) (lf 8707863079980758712334) (lf 9731956873) (lf 9731956873)) (lf 12953575613) (lf 17114816731) (lf 1134992877669023772)) (node (lf 52228882915343) (lf 8043744303020015894674) (lf 3195157) (lf 1135030259721961544)) (node (lf 11611185293) (lf 794719) (lf 3318163) (lf 1112496872717058108))) (node (node (node (lf 13221798021) (lf 8781343810401557757964) (lf 13221798021) (lf 13221798021)) (lf 12685107355) (lf 1144045712696787118) (lf 107215269199936)) (node (node (lf 10182981059645553131524) (lf 846766896073637924) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 125357547602052) (lf 139104597409980) (lf 1144037460319125600)) (node (lf 29139809902627) (lf 14430036119) (lf 3408169) (lf 1112479277041090568)) (node (lf 1564847) (lf 15906676933) (lf 3252619) (lf 130853897093212))) (node (node (node (lf 9740061028098481635332) (lf 1071933684510851084) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 103916399665309) (lf 8389566549) (lf 139651063988296)) (node (node (lf 981886983952629915) (lf 8707755018878469062716) (lf 981886983952629915) (lf 981886983952629915)) (lf 12175328519692063621130) (lf 8523620417) (lf 9371909843336049639448)) (node (lf 6912548903) (lf 8255152219) (lf 3309885) (lf 1112496869495832588)) (node (lf 95669055717520) (lf 16711999657) (lf 107212584845336) (lf 6936615357632695353352)))) (node (node (node (node (lf 548883) (lf 8707709954294892953608) (lf 548883) (lf 548883)) (lf 466995) (lf 1941613) (lf 1116999921246863400)) (node (node (lf 94568470126724) (lf 7305793436785970806798) (lf 94568470126724) (lf 94568470126724)) (lf 12953575611) (lf 2023639) (lf 1144040762276560998)) (node (node (lf 103914386186381) (lf 1062971565098647644) (lf 103914386186381) (lf 103914386186381)) (lf 16040714439) (lf 3195149) (lf 1135001672419442732)) (node (lf 128655344124066) (lf 105785658228184424664186958) (lf 3473751) (lf 1062947927880466446))) (node (node (node (lf 4630585349) (lf 5682236762817187397644) (lf 4630585349) (lf 4630585349)) (lf 3825541145) (lf 62129856929895) (lf 1116999921649516590)) (node (node (lf 1187981) (lf 8191201130125690634266) (lf 1187981) (lf 1187981)) (lf 581699) (lf 2072701) (lf 86871083188254)) (node (lf 999903581552427150) (lf 6241820741) (lf 3162395) (lf 1135023662652325972)) (node (lf 12684992677) (lf 6778806307) (lf 3195245) (lf 999906881429028932))) (node (node (node (lf 1543626759) (lf 8191201122429109239820) (lf 1543626759) (lf 1543626759)) (lf 9224227824150620029082) (lf 2056437) (lf 1026927930309902400)) (node (node (lf 1253401) (lf 882795693092667428) (lf 1253401) (lf 1253401)) (lf 98530627489893313900199942) (lf 1148555360443678910) (lf 138548129792112)) (node (lf 55528894308389) (lf 14430150809) (lf 3440943) (lf 74774777397256)) (node (lf 16040452263) (lf 134706081079493) (lf 3473785) (lf 5239505895649074839560))) (node (node (node (lf 756683911430455428) (lf 6051225688587089690638) (lf 756683911430455428) (lf 756683911430455428)) (lf 106115557138605) (lf 16712114405) (lf 1135023667417153620)) (node (node (lf 237595) (lf 8781650081564498575420) (lf 237595) (lf 237595)) (lf 1794243) (lf 8389533793) (lf 6346391615862070296604)) (node (lf 22542605918217) (lf 14967070875) (lf 3178821) (lf 999897532962947084)) (node (lf 434227) (lf 15436906664) (lf 878300893853155356) (lf 8707502788712033533960)))) (node (node (node (node (lf 1335429) (lf 8707745983091911983112) (lf 1335429) (lf 1335429)) (lf 1515687) (lf 68726792429613) (lf 878307491996762156)) (node (node (lf 9961593097067773902854) (lf 8781532962685419290638) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12819325103) (lf 2039993) (lf 139646433361931)) (node (lf 1302559) (lf 15101190289) (lf 3326221) (lf 105560633049152)) (node (lf 59926403915789) (lf 140202833862871) (lf 3195229) (lf 98416626204698))) (node (node (node (lf 303109) (lf 7305550241306580729868) (lf 303109) (lf 303109)) (lf 12416622745) (lf 69826438324271) (lf 954870335466537012)) (node (node (lf 679955) (lf 891797394789285914) (lf 679955) (lf 679955)) (lf 1859779) (lf 8389369917) (lf 125353990062152)) (node (lf 1297089471254331416) (lf 16443416773) (lf 3178785) (lf 1144052852273938544)) (node (lf 15906218125) (lf 59930162520101) (lf 3162479) (lf 108863664390214))) (node (node (node (lf 10134560903) (lf 882782498953134092) (lf 10134560903) (lf 10134560903)) (lf 33539064438813) (lf 2056403) (lf 1135014321366990912)) (node (node (lf 10268893321) (lf 8191246171619522560036) (lf 10268893321) (lf 10268893321)) (lf 963883583311200390) (lf 8523849849) (lf 7822194189957278826520)) (node (lf 125906229502117) (lf 16711950549) (lf 3359031) (lf 1112511162878771208)) (node (lf 12953444521) (lf 9003074083391570215076) (lf 3383707) (lf 7231754255613330292744))) (node (node (node (lf 106507) (lf 8781343811501069385742) (lf 106507) (lf 106507)) (lf 139101174472877) (lf 16980549845) (lf 1144031966183538774)) (node (node (lf 6241361947) (lf 8707755023276515573828) (lf 6241361947) (lf 6241361947)) (lf 1695823) (lf 8121098305) (lf 9371657643955939688476)) (node (lf 1384615) (lf 68725718605909) (lf 3293509) (lf 1112519959240359948)) (node (lf 1482931) (lf 7449976939) (lf 107212853608476) (lf 693629115579973640)))) (node (node (node (node (lf 1597575) (lf 8707754990291166740488) (lf 1597575) (lf 1597575)) (lf 1564839) (lf 13429788191944845590572) (lf 107213927350316)) (node (node (lf 783713206245908614) (lf 8781541969884674048014) (lf 783713206245908614) (lf 783713206245908614)) (lf 17114325151) (lf 16980599019) (lf 1144052856904466556)) (node (lf 6375596055) (lf 1835152) (lf 3260687) (lf 9298276011418640646208)) (node (lf 1548461) (lf 9371954918371161129118) (lf 3342685) (lf 891802890870874148))) (node (node (node (lf 11074084997) (lf 8781289767206029213708) (lf 11074084997) (lf 11074084997)) (lf 16711688377) (lf 140203773452463) (lf 1144021519816441908)) (node (node (lf 5704687645) (lf 8707863086577828479002) (lf 5704687645) (lf 5704687645)) (lf 11953940559313576148996) (lf 139105000128748) (lf 116557897138260)) (node (lf 10699552943005363372067) (lf 12618104419007622332438) (lf 3457315) (lf 806229004821676040)) (node (lf 61026049777679) (lf 15369789637) (lf 3309935) (lf 122052099670067))) (node (node (node (lf 13355835527) (lf 891789698207891468) (lf 13355835527) (lf 13355835527)) (lf 95509714830349899516968988) (lf 9224480056518695862450) (lf 123158389325896)) (node (node (lf 85232590957989897477251082) (lf 882808887232200764) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 180324806475784) (lf 8523817073) (lf 954846691403137048)) (node (lf 8412526037914533249156) (lf 136353804877976) (lf 3506487) (lf 1112467182681440268)) (node (lf 11611218065) (lf 16040911047) (lf 13087408240) (lf 8707493781512778776584))) (node (node (node (lf 1206980094170578948) (lf 8191093037137563779086) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 139100905971869) (lf 16443416757) (lf 1135030264486920288)) (node (node (lf 761885) (lf 1071964470836428868) (lf 761885) (lf 761885)) (lf 7449862223) (lf 3227907) (lf 85769423749148)) (node (lf 101716168319113) (lf 12839492374438441861148) (lf 3375433) (lf 891811142040076302)) (node (lf 1482805) (lf 15906726115) (lf 1135014319085289502) (lf 7231862342004387381256))))) (node (node (node (node (node (lf 155655) (lf 8781388844198808289288) (lf 155655) (lf 155655)) (lf 1098981675520925874) (lf 1958123) (lf 954870334661230632)) (node (node (lf 85771571798148) (lf 8191201123528620867598) (lf 85771571798148) (lf 85771571798148)) (lf 4362592303) (lf 2040055) (lf 1144039662764933220)) (node (node (lf 6241361933) (lf 1071965570348056646) (lf 6241361933) (lf 6241361933)) (lf 1958095) (lf 3227913) (lf 1134992876326748188)) (node (lf 128654538801314) (lf 53332690001951) (lf 3342667) (lf 999897533097164814))) (node (node (node (lf 872488965) (lf 8707863076682223829000) (lf 872488965) (lf 872488965)) (lf 8120639541) (lf 138554371817644) (lf 954870335063883822)) (node (node (lf 1187983) (lf 8781650056275731136526) (lf 1187983) (lf 1187983)) (lf 12953559225) (lf 17114816699) (lf 1144000076923781148)) (node (lf 122606218076303) (lf 1744981) (lf 3227925) (lf 138546787516488)) (node (lf 12684992653) (lf 794717) (lf 3342687) (lf 103360267518003))) (node (node (node (lf 1105927) (lf 8191093036038052151308) (lf 1105927) (lf 1105927)) (lf 16845873339) (lf 1144045712428351662) (lf 954870336271843392)) (node (node (lf 10182981059645553180676) (lf 8191201135623248773156) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 1026937276495052932) (lf 2089087) (lf 125353990160484)) (node (lf 55528894275619) (lf 118211661586583) (lf 3424553) (lf 891811141637423112)) (node (lf 1433743) (lf 15906676901) (lf 3375481) (lf 1062971569863491678))) (node (node (node (lf 9740205143286557491204) (lf 8707863078881247084556) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 139100906021045) (lf 8389566517) (lf 1008922877850550356)) (node (node (lf 981886983818403986) (lf 999902477678247996) (lf 981886983818403986) (lf 981886983818403986)) (lf 1695939) (lf 8389599345) (lf 1116976278525575192)) (node (lf 6912598055) (lf 6241869851) (lf 3326269) (lf 891811141905858572)) (node (lf 105564794618000) (lf 16711983273) (lf 107212585173016) (lf 7231763262812585050120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305793433487435923464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 417831) (lf 68727060930661) (lf 1135014319756378152)) (node (node (lf 1171471) (lf 882783598464761870) (lf 1171471) (lf 1171471)) (lf 12953575599) (lf 2039929) (lf 136352529055856)) (node (node (lf 10537353356) (lf 1071978764487606364) (lf 10537353356) (lf 10537353356)) (lf 13893165199) (lf 3244301) (lf 95665028399150)) (node (lf 1417261) (lf 105784551419033653416149022) (lf 3490135) (lf 1062927585371848718))) (node (node (node (lf 106501) (lf 6051171644292049518604) (lf 106501) (lf 106501)) (lf 8120639529) (lf 69826572574823) (lf 1135014320159031342)) (node (node (lf 1187977) (lf 7305793443383040573466) (lf 1187977) (lf 1187977)) (lf 1614019) (lf 8389615709) (lf 810742500590780460)) (node (lf 4362330137) (lf 7852499029) (lf 3195163) (lf 1135030259722092640)) (node (lf 15906218149) (lf 15504023779) (lf 3244397) (lf 999906877402497092))) (node (node (node (lf 2617368583) (lf 8707709956493916209164) (lf 2617368583) (lf 2617368583)) (lf 1548349) (lf 2007219) (lf 1035935129564659776)) (node (node (lf 1677910025) (lf 8191237164420267802660) (lf 1677910025) (lf 1677910025)) (lf 98531217785703672605851654) (lf 1148555360443547838) (lf 139647641436272)) (node (lf 55528894341157) (lf 16711950551) (lf 3375413) (lf 135798813589512)) (node (lf 16040583343) (lf 134706081079461) (lf 3187075) (lf 5682227753418909384712))) (node (node (node (lf 756688309476966532) (lf 7231817309306648477710) (lf 756688309476966532) (lf 756688309476966532)) (lf 106115557138589) (lf 16712114389) (lf 1144030866671910996)) (node (node (lf 1946378253) (lf 8781713131959281877052) (lf 1946378253) (lf 1946378253)) (lf 1925315) (lf 8389533761) (lf 7895918118056491204636)) (node (lf 1333096278779019300) (lf 14698569883) (lf 3195205) (lf 1112511163147206668)) (node (lf 483379) (lf 16644882600) (lf 878307490923020316) (lf 8781289765007005958152)))) (node (node (node (node (lf 1597573) (lf 8781532959386884407304) (lf 1597573) (lf 1597573)) (lf 1564851) (lf 13429788193594314408036) (lf 107213927022636)) (node (node (lf 9961593105863866925062) (lf 891790797719519246) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 12819325087) (lf 2056315) (lf 139651063988336)) (node (lf 2080595983) (lf 1835214) (lf 3162383) (lf 1116998268758130752)) (node (lf 59927477723149) (lf 140202833862815) (lf 3244381) (lf 999897533902471194))) (node (node (node (lf 565253) (lf 639588119074684940) (lf 565253) (lf 565253)) (lf 16711622837) (lf 110621361578709332567834702) (lf 1026927929504596020)) (node (node (lf 14161240211) (lf 8191246166121964421146) (lf 14161240211) (lf 14161240211)) (lf 1613893) (lf 68726792364093) (lf 9664593992)) (node (lf 1297089473536049180) (lf 134154714497220) (lf 3211553) (lf 9372081032898448162936)) (node (lf 103915460010125) (lf 64328745918533) (lf 3211631) (lf 999907980940656710))) (node (node (node (lf 11208302727) (lf 8191237151226128269324) (lf 11208302727) (lf 11208302727)) (lf 35738221977645) (lf 2056371) (lf 1144021520621748288)) (node (node (lf 12416393353) (lf 999889283538714660) (lf 12416393353) (lf 12416393353)) (lf 1035941177349128326) (lf 8523849841) (lf 783709902878392344)) (node (lf 6641602578041397330052) (lf 15101239449) (lf 3408183) (lf 1062947927477813256)) (node (lf 11745435793) (lf 1892455) (lf 13087408200) (lf 7305541231908302716936))) (node (node (node (lf 122891) (lf 7231862345302922264590) (lf 122891) (lf 122891)) (lf 139101174472861) (lf 16980549813) (lf 1026943873429831776)) (node (node (lf 51129237069837) (lf 8781541999571487998020) (lf 51129237069837) (lf 51129237069837)) (lf 6375989319) (lf 7584096321) (lf 6641602571436743295004)) (node (lf 12416524453) (lf 68725718556701) (lf 3342661) (lf 806234502782550030)) (node (lf 1532083) (lf 7449960547) (lf 1116999920441557020) (lf 8191047997842755108872)))) (node (node (node (node (lf 1335443) (lf 8781541966586139164680) (lf 1335443) (lf 1335443)) (lf 1564823) (lf 13429788193594314358828) (lf 1116999921515298860)) (node (node (lf 927837190414786694) (lf 999877188910809102) (lf 927837190414786694) (lf 927837190414786694)) (lf 1581121) (lf 16980599003) (lf 774702708455473176)) (node (lf 4228112399) (lf 5839167571) (lf 3293455) (lf 9372062987713613070400)) (node (lf 1417357) (lf 1843297) (lf 3162463) (lf 98417297293348))) (node (node (node (lf 13221568645) (lf 7231817308207136849932) (lf 13221568645) (lf 13221568645)) (lf 1531963) (lf 1144045712696983758) (lf 107214866874426)) (node (node (lf 10182836931263069306884) (lf 8781650062872800903194) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 11953940565910645915652) (lf 1139548161054703804) (lf 1135023663994601556)) (node (lf 1351843) (lf 12618104422856248573974) (lf 3227941) (lf 738665109102297096)) (node (lf 61027123585039) (lf 130307497681093) (lf 3482023) (lf 122057803939932))) (node (node (node (lf 13355901063) (lf 8191246158425383026700) (lf 13355901063) (lf 13355901063)) (lf 106115557187765) (lf 8389599349) (lf 13087146056)) (node (node (lf 120409073901723) (lf 8191237177614407335996) (lf 120409073901723) (lf 120409073901723)) (lf 745551) (lf 8523817025) (lf 9298113859841822457880)) (node (lf 8412526040113556504708) (lf 1794139) (lf 3522871) (lf 806229005090111500)) (node (lf 12953428113) (lf 9076870067985174806694) (lf 136352529252472) (lf 8781280757807751200776))) (node (node (node (lf 1206988890263601156) (lf 8707601871202370748430) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 139100905906333) (lf 991351) (lf 1144037463741677664)) (node (node (lf 4093878285) (lf 8707863109667572662340) (lf 4093878285) (lf 4093878285)) (lf 6375989263) (lf 3252619) (lf 954848890426392604)) (node (lf 11342749833) (lf 12839492372788973043740) (lf 3457353) (lf 78071500005390)) (node (lf 4094074917) (lf 16846266603) (lf 878296496611885096) (lf 7305649318299359805448))))) (node (node (node (node (node (lf 548871) (lf 846751502910849032) (lf 548871) (lf 548871)) (lf 1098979476296319140) (lf 1925347) (lf 1026927928699289640)) (node (node (lf 94567664820356) (lf 8707709957593427836942) (lf 94567664820356) (lf 94567664820356)) (lf 8523358271) (lf 2089207) (lf 126456924340326)) (node (node (lf 6241624093) (lf 8707863110767084290118) (lf 6241624093) (lf 6241624093)) (lf 1695887) (lf 3326217) (lf 1008900880974020652)) (node (lf 128655344124076) (lf 69825498701855) (lf 3359063) (lf 1112511163281424398))) (node (node (node (lf 73733) (lf 8781650052977196253192) (lf 73733) (lf 73733)) (lf 4362543145) (lf 138554371768492) (lf 1026927929101942830)) (node (node (lf 9731940489) (lf 8781713106670514438158) (lf 9731940489) (lf 9731940489)) (lf 106115624304824) (lf 16846119099) (lf 86871082860574)) (node (lf 999886538786652302) (lf 51132995625029) (lf 3277077) (lf 9298122900026426048596)) (node (lf 15906349229) (lf 1843423) (lf 3514795) (lf 999902483382517820))) (node (node (node (lf 1006706695) (lf 8707601870102859120652) (lf 1006706695) (lf 1006706695)) (lf 12819325083) (lf 7584211053) (lf 963877535526600768)) (node (node (lf 5838675991) (lf 8781496945983028166692) (lf 5838675991) (lf 5838675991)) (lf 1630279) (lf 8523735135) (lf 1135032460087623780)) (node (lf 29140078370853) (lf 9076798001593970114710) (lf 3457321) (lf 74772965122056)) (node (lf 1958063) (lf 16443547845) (lf 3408249) (lf 1112518865231642718))) (node (node (node (lf 9740205152082650513412) (lf 8781650055176219508748) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 103916399599773) (lf 7852564533) (lf 116561319690324)) (node (node (lf 981886983952621714) (lf 1062952873400959036) (lf 981886983952621714) (lf 981886983952621714)) (lf 1794255) (lf 8389599329) (lf 1134990677303492632)) (node (lf 15503581351) (lf 8255168603) (lf 3350935) (lf 98415686680588)) (node (lf 105564794585232) (lf 16644882660) (lf 1135014318682636312) (lf 639585920051429384)))) (node (node (node (node (lf 1106053) (lf 882780299929878536) (lf 1106053) (lf 1106053)) (lf 93696104730989123072213014) (lf 62129722662957) (lf 1144021519011135528)) (node (node (lf 43433863667727) (lf 8191237152325639897102) (lf 43433863667727) (lf 43433863667727)) (lf 12953575583) (lf 1693419988264583224) (lf 138546787516427)) (node (node (lf 12617752730) (lf 8781713150650979549278) (lf 12617752730) (lf 12617752730)) (lf 16040845519) (lf 3260685) (lf 1008905279020531764)) (node (lf 33538124849165) (lf 105785658228184424664121374) (lf 3539287) (lf 1112518859862933518))) (node (node (node (lf 2483134469) (lf 6936615359831718608908) (lf 2483134469) (lf 2483134469)) (lf 12953526453) (lf 62129856897071) (lf 878307492533633076)) (node (node (lf 1204243) (lf 8191237158922709663770) (lf 1204243) (lf 1204243)) (lf 1630403) (lf 8389501021) (lf 94567664255020)) (node (lf 6509813785) (lf 7852433477) (lf 3277083) (lf 1135043453861691504)) (node (lf 12684992653) (lf 1876069) (lf 3309933) (lf 1112511166905303108))) (node (node (node (lf 4764852231) (lf 8781496932788888633356) (lf 4764852231) (lf 4764852231)) (lf 33539064504365) (lf 2056439) (lf 107215269527616)) (node (node (lf 204809) (lf 8707745998485074772004) (lf 204809) (lf 204809)) (lf 98531217821735768159698950) (lf 1148553160883421374) (lf 6641530511643681980440)) (node (lf 88255274414894044026257412) (lf 15101255833) (lf 3391797) (lf 999897532694511624)) (node (lf 16040452239) (lf 130307497435301) (lf 3219847) (lf 6051162634893771505672))) (node (node (node (lf 756688309946753158) (lf 693632414114856974) (lf 756688309946753158) (lf 756688309946753158)) (lf 139101174472885) (lf 16712114357) (lf 117660831318102)) (node (node (lf 6241361947) (lf 891820484533469252) (lf 6241361947) (lf 6241361947)) (lf 1925339) (lf 8389402689) (lf 8264852999531353325596)) (node (lf 10920724715757726105608) (lf 16846119067) (lf 3227973) (lf 1062947927746248716)) (node (lf 417827) (lf 16644866216) (lf 954870333855924252) (lf 6051225685288554807304)))) (node (node (node (node (lf 1204359) (lf 891787499184635912) (lf 1204359) (lf 1204359)) (lf 1466535) (lf 13429734148749317144620) (lf 954870334929666092)) (node (node (lf 9961593105864873598986) (lf 8191246159524894654478) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 17114325179) (lf 8389615675) (lf 1135043458626453624)) (node (lf 6375596059) (lf 15034073232) (lf 3211535) (lf 1135012667536048192)) (node (lf 1351139265865949220) (lf 9371954918371161194702) (lf 3277149) (lf 1112511164086730778))) (node (node (node (lf 4630814725) (lf 8190993956846249820172) (lf 4630814725) (lf 4630814725)) (lf 12953526441) (lf 110620845065368920025317422) (lf 107214464221236)) (node (node (lf 3557007385) (lf 999883785980575770) (lf 3557007385) (lf 3557007385)) (lf 55531042054213) (lf 139105067180221) (lf 138548129792072)) (node (lf 1297089473536032792) (lf 1761367) (lf 3277089) (lf 806221308240166920)) (node (lf 130304812884133) (lf 59930162274341) (lf 3260783) (lf 1112511167039520838))) (node (node (node (lf 13355786375) (lf 8707745985290935238668) (lf 13355786375) (lf 13355786375)) (lf 68723839311901) (lf 1859763) (lf 116561319460936)) (node (node (lf 101165338640520) (lf 8707863092075386617892) (lf 101165338640520) (lf 101165338640520)) (lf 40136939708425) (lf 8523849825) (lf 83570400493592)) (node (lf 8412526040113757855906) (lf 16711852185) (lf 3424567) (lf 1071955126732570632)) (node (lf 12953444497) (lf 16040911075) (lf 116561319952468) (lf 630578720796672008))) (node (node (node (lf 221195) (lf 7305649321597894688782) (lf 221195) (lf 221195)) (lf 103915996946589) (lf 16443547861) (lf 123158389456992)) (node (node (lf 237581) (lf 999906875724759108) (lf 237581) (lf 237581)) (lf 7449731143) (lf 3162371) (lf 7084360458003596869660)) (node (lf 11342749833) (lf 12839492374438441861204) (lf 3162439) (lf 882803942785318926)) (node (lf 1466531) (lf 8255299691) (lf 1135014318951071772) (lf 8707556831907562078216)))) (node (node (node (node (lf 1597587) (lf 999873890375925768) (lf 1597587) (lf 1597587)) (lf 9076653869361316282518) (lf 139104127639781) (lf 1135014320024813612)) (node (node (lf 927837191354318991) (lf 1062927584633520142) (lf 927837191354318991) (lf 927837191354318991)) (lf 532541) (lf 16980598971) (lf 1134990678645768216)) (node (lf 6375596047) (lf 14430150867) (lf 3326223) (lf 9372081002112122585152)) (node (lf 1941677) (lf 6510338141) (lf 3211615) (lf 999897534573559844))) (node (node (node (lf 11074117765) (lf 693631314603229196) (lf 11074117765) (lf 11074117765)) (lf 11585104751533025091634) (lf 1144045712696983726) (lf 1135014320964337722)) (node (node (lf 10182981046451145162756) (lf 7231970443788607258660) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 125358554259650) (lf 139105000128700) (lf 1144030863249358932)) (node (lf 1859747) (lf 14430134471) (lf 3309861) (lf 806234502379896840)) (node (lf 1360121175480778766) (lf 125909316706469) (lf 3391859) (lf 135804584968284))) (node (node (node (lf 13356032135) (lf 999876089399181324) (lf 13356032135) (lf 13356032135)) (lf 106115557187741) (lf 8121131093) (lf 136352529055816)) (node (node (lf 837756402579759250) (lf 891816086486958140) (lf 837756402579759250) (lf 837756402579759250)) (lf 647179) (lf 8523751521) (lf 9150548914451132366872)) (node (lf 8412526040113757855876) (lf 6376104027) (lf 3359035) (lf 1112473779751305228)) (node (lf 12953395345) (lf 16711999717) (lf 878287699444989976) (lf 5682236760618164142088))) (node (node (node (lf 1206988891270258698) (lf 8781388847497343172622) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 9298023808194401697948) (lf 1040503) (lf 125357412712548)) (node (node (lf 6241361933) (lf 8781650085962545086532) (lf 6241361933) (lf 6241361933)) (lf 7449731087) (lf 3383707) (lf 8265105201110486532124)) (node (lf 1515689) (lf 12839492374438441811996) (lf 3162443) (lf 98415820898318)) (node (lf 93091568025198314593337380) (lf 1941739) (lf 878300894658461736) (lf 738665111853760520))))))
set_option maxRecDepth 524288 in
private def p16278 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26ce4d9849f0849277e198833308b527761af837893b7144c03d49d980620b5c0af814905750f161e2842293af11cc25f49d581960c9405f49d38786108a4e8c32b0571268e4d189cf8162129e07980d88497129c12549c5923a024a297c52f0a36024a4d1c9a3129d26061ed82d092770b0c160833108ee0eec22d430f861e24ea4bdc5170a5a02c406c49738b220de24b6c19d129525ae0e2809e92cf0d7c2c243d185c20dea1dfc3bf07a2116a4a7c32b057917461ef84408b9f041403f45cd804a01ea2e1c30b07b611022e0c047012505160a284f68b7f011c04a45bd85d206122d9c123091e001404945a780e625aa2d1c07712d913f6039897a88c300c427e412988c204a22cec2a9138916362418966891f01dc4b943098612253a15cc2a905710af615482bc85770aa415d433989060ce223ec47d091d0cee241833a859f0aac16740db80ee036a166c2ab0599036603b80d8812f01d404b41ff83d607fa048c0750121026603a8098812701d404942cb85560b2a03dc07300f501fe039807e810301cc0404567861626022b2c5670ac914c62b385308a53159c294451f8ace147a2acc5cf0ab100362e7800c8b07169c2c6413b8b7a04ea2bec5bd0af916062e885be8a9317442a445638b46158a27dc5c309f515562e6855489ef173427b457f8b9a16ca2adc5cd0b3911262e0844885c7160c17145598b020b8a2aac57f05c5083e2ad820e8a77156410744f98aaa083a09dc53b0275003627c800c89f713ec00644f789ee0032492c2f900ea2492398c4870e610b1615682c492a3121c4a842d1855e0b42264c4870991134624384d08997121c265432385620c8a267c487099d08160f982049223122448843dd89120f7212ac46704a90b4e15782d2857f0ab415f42c3855a0b0a1a3c48b068d155e15685568b73016c18689308b6f16dc2d0c5b90b411cbe0cc872e8a0715b428149cd86160bc24b0c30912c116ee2d185ba939706640ab49c987760f1c22d4439898e10e24e3c143017927160188193076e13f24e1c49f031126fe02989be93830ebc0b483d507d526fe02a821e93370fcc21c45078ace141a038c18100df01bc0078070930f12d41bd415f8092261a0abc15f0026055a299c533026915a64c1841a8abb083c2b4855c8a5b173c29645c9880e266a2c9c37b026e17242c949bd87de0fb41d683dc85830ab4160450b8b9e142a4ddc3a7062926e615680430585236e25788da936f033c03245978b2e16e42b8429589461332125c1f5052a092a4dac3a506f526ce0fa824a8a5714ac05f85cd0a4126c6204845a935f04f40c449ad880a061a2dfc5bf089126ae00c81588a47173c29149a98a1e14dc09b49a781520c5a4d2c0c30a4b170c29249a38a5617342b549a18a56173429945398ace14e2200c4030802116a4cfc2ad007a0b0a4cec36b01c5266e09f818a8e0b130438249998566116a4cbc39f06f5253600880e48347068c4a6497186d6039a289c5670a250b7e16f82dd12e114de2dc8536932b173c2c94993880a110a4c8c405031600841784587880a0bc2064c0c90b0d096612c823d131f10140c5498d86d603824c5c02500f926260fd815a930f0094033496d81da25f4058896c8a5f16e42974985922e01f24c1c5af0b31245e48b841893030f6c16a497f839e02724b5c03112d525f6039802d01ee01ea4bdc02d010225e648b84168b5f168c2d742c580860b122a9c487052e154a266c487099925de0f98233040925d603285158a2a173428045858b0a0b8a282c5c30a0916ae2e785aa92e70da409180d892e302c406c496f8a2e15b62e7856c92db036448d850892d701ec15c85d38a26159c2ba455f8ba6157a4b4c3b908b5259e064831d067525861a08398825311f4112812892270a64220458788fa117c489848f12c2161a495c20f125615024b2c487093213224b1c1f304de08bc23a820492c3174c2e245cb845a11f42e545478b7a151a4afc471097d08260f982088b9705c424785c78a8e16f42e5454f83e608bc102421d845a11f40f58461028e04a624781ff0a9e171a093c127043a04a24aec13312b7142c2e4c5cf0a69153e2e8854e8aa7129426644ff89fe154c10745458b9215124acc15507a5255e0fa8487094a116a101c1f30405081e0f98206892f0a2424b823f83da08fa4aac5d30b0d1cc624c84ca8e5f04f40c24527817e15c4261c5b90a4d08060f982008983130c22584c08e2b1c5439784d90e61254e020808492a30a44266494f86820b4a4a6c03f010d16b62d6856f8b8615ba19ec4830679155e02082c28a97083c2a585c90aad0b5615782d4929701040434949838e110227ec07d0a1a13f42b782ba928f143c4a2c5b90b2d250e15483b7006e0aea4a0c47108b524fe1ff82f0927b06a4211453f8b4614fa49dc36b05e124e625a841a80fb01cc03e4937815624ca04ac075012924d61838930926706740434931838a0272497c019002624b60c0806a86e70dcc20d45778b9a15da2a6c20f0a9a24ae2e9855292530d7c1c74927819e04ca492c04f0129248e0be806a92430c1418c491f8a1224762e685149237173429549198a5a173c28b49178b5e168c288453d8a1a170c29e4915860e0272489c31d067110ee243843b1223059c1ee4255844207ac0a6825503fd05ce0bf8173043d) (q (ReplayFast.packedGroup 6 0x2b9a575c17d00dd24be056892e84970abc125443388660e3a53cc39f14f124b6056892c924700ec4914ae9838e110252bc1f103de00c452b89509227244c21e49a5806207c40f58a2b06562692502c031140a28aa573c1ef03d600bc0a749a5820a26942864ae586562912571c1f103d60cac0614ae183e207ac56fc0cf017928fe07d8a3e95bb066c12081c303052b6e1d0835f1505248e056892295b300f44964ad786020b4a1b9ca4506e6156256ac047142527c623789f095a7245404f81e303ca0164147817295a306b41ff83c48b7302942dc499985622662567c537124d132e07584ca942b03ac50a4acd86020c622c3c2ad0b0d28365068a12929310144a443c9879226e2565c34905a12b261a482d2958f0aac1af82f50aa92b161d782be93af275c2104ac387860b0a520c3ff030924fe17e8a4084970c0449f40dd81ba092a512c19d0a910e3608f82fd07420d7c1c64a1d8736287408880e294370d7c5124445823e286a21fc44505d210fa534c1c714d12b060308170957f05840b649c588ea080a14cc299099d17364e285cc8a7b14f40a74abd851e0a9a55dc23508de080a050c2f901412ace23d854e955f02a4557438d95660e3255cc51f0b492ade07b807a952b0bf454a41b58682260201fc03f036926de0d2808a836b06d4045492781f6249a100c2330401091e12381828a2b011c2e08515136d02760ce809c8097012c08c80929357003c4d54ab58602015c16a4ab38b4a147c0494ab1803a0392557c039010d2ab6073801d0305036600280d8954f08c410041b7836e0ffc5534aab896a0fcc48b4aa984e613022dec11d0b81110612181868143013c48e85770882025204ec0a1038a021c00780130b7a02724d9c1850312070c4d941a38156068a4d3c3a7062d0d3e01c80a906020d3c4d344a786ca129a4c3c10107420d7c4c34a4186be156c48e83a11426047c0228a40954f04f41218188859b012416649db8ae616bc20a432386f6276c2cd40b5816a0c8a0bac2a502ea07a202fc05d00bd2a9614d80e6868f0c0418183469547011c5054aa186020c5254fc13712b625f254ec3050629019602482d700c92a6e0bc81568b8f171c23e46cf819e07f43674a9981da2542186c05b061a0b4a4c0c30b13012a5e11c82a6862f0c0c18b4a9582461702549c10300f52a460818a8f831e0202546c39515170a6c26742c5877e0b124bac04712ea02520e6c775008e1cfa0e5c1cb039a087a2d9c91b123a0bf42d94a0180622802048c04701212a26244848708792a1e177808b00260622230c2a908c1271602389c50a112a16089839895070414515894706f12a0602782cc94ff00c41bb4a7d928a0dfa053c039014d29ee2c8837a94f3131c1c74917922e020253bc4b506f9273e1b289ce94eb0ffc0c44a738b2e0df2538c5310b3529be15c859706f129b6072801d031128ae0168376859701241654951806201ea290c0cf01d602c405f8521123a246c51545cb848603920b7c16302dd127603085ca87270e4c4a8449b893612741784a6b80ae159a534c4050e5d299e24c84ba94cb09b4153434f80ae0b4c1a7806892ef09ec4bb499787f210922a4c0ab0111150e1af8996832f05b40cb85490a85298e017819300f929861f884ab0849297e0a581ff02da15462a3855094bb0bbc2114a5b804e26da52cc02506ef03fc03d42e385c625141bb43e9890a0fa2247c4270846126c2474a5789f6143252ac1150125294e0248a0b804a282a528c3650ab1293e17e811f012d29361b5812a93130ebc4c44a4b87f2110a4b7c02b05f20b5c2e0896f0575054e23c815294930f0c2ab4a47875a116a522c037076e0af2521c04f05f2024a0a9c153040529061c6833705a5028e01c80a2947f0cac4e8859713b928f625783a506fd28ee2ad8590944315c42ba84c30a0e288405f4503806a012416b8502944300140324309855e0c22265c0b114410a5e2528297099528e602380350a0726dc28189d1806a2742053c0a713d128de08f83a1143528d61b7836d14670ef41e5845a946325141714a2f93ba284c28f859a945b16ec28e4a2b808e0b7a514c1150b8124ce1e4815a8147029c499405180a2028a513c0d501a6087a512c2fb0aa914a6294859a94470adc32549dd87422772051c0a31261288608b836901b1271e4e384f6941703dc505807a943f0d9408a80d9134204ca297c365022a14bc06c4a1d848e092426549cd855e273250dca13143304cc29b851a942f0f0c15f405f80be087a509c2fd14250b7e08a82df0125285605880be9427047c0494a118aea144c4be49f787fe27da506ca0d0a2d283e02782f9022a03b448fc093123e01ea187c3f9061d2806500807a941b142c4be4a0b8a1a14144db4a09873e0dda503c3db07d528162e9894e9407130c2874145828a030a4bfc31112fd28062e982ba93ff0ff4247c3fb08b503c605880f1091d0f360aa8159079a0812220c2cd03720f5422049eb85ae27aa4fec3fd07f6277a4fdc2ad05e1169e15485a693f305a403349f7833e108a4fac3f90b8527ce00e8158939b0fe44e643cf879e26e24f8c235040927be1ff819f030927b61b6845a93d70aac2d3c1050656169a4ecc9d9131527a60d4808693cf0cac05f49e5833e06040f149e387fe067c4e94969878225a24f0c2e90845) (ReplayFast.packedGroup 6 0x131c3744747813a1f4a3a1c0a512691d060178a8e8c2318440a586188e7b1594590414f83fa053a29ec10303fa14f404047258ebe1d7410f41c5838a27ba0bac03b02e91c4e296859f071d097e12f811101c11c461aa806e84cf0804037425f81ce038412f826703d11c360cd81848e1703fc3ce46fb927e2092123ca4d01c9070e0e182468b4f015c56b427584ea27dc1d789d884eb169c0c080ad0df60c6c13a806e8e130d641f746fb830202b40c681e900de0a7418d839d019603dc54f46b78486039a2d3c0530b4e2a8c02987eb1442227a2d3c5a710411676037854d8636129e110805506b226f2247c19f0849109e0d884270972123a230c4b30a8510de18189ba885f12cc1bf42a3822a129a13dca5d06da25a212cc4c7071501662a9899080a7014c02c8181015a0c6c0378259031a09d61ac8afd07dd09660f18af303d1014e02c80ad00a6066c3574255854626fa110c489090a0fb20bac1f303ee0552029c18d00b208840bb803b015a24bc49681e902ea0c6c037815500aa014c15181f3043e0d6424483ec84430164056840b056a0604037831b02fe0d64582417f8d6a104435b4157924a10bc3a3405982ae01640bc8031033203dc040850d0ade0aec1d789ab02fd070612e82a682af03dc02c8179032a06340e08a01075e103c20981570b4e2c8c403405984420704018825504b2250c2ba8513010203f407f80a5038a245400c80590e9a1d2413a880684b30704110825503821cfc3a18221014a00c40e289150032016407b80810a2216bc2b182750ff20a7c58484b104b2201213ac19b15ba05cc0f14255860e02940c681930e861cfc56942218442070401880f701021424286856f12861f8413a8255060a252420280a10ff909d60e08031010214342b789430a2216bc13a8b090ff109d60cd84470e1109562ce880484430704018818d032606543a0873d0ff21f8407b807b14021444284840f082616ec48e84370df61c941348187080a201417f804b0df61c94386827b04ea06ec0de87110e260954110854c886f06e40e3880507e60bfc21b8925012a0f543fe8045068b0c0416a4205848611040c182ef1561070659289ed006201f4286850508c20ebc0cc89f902ff0ebc0bc819902ae07cc09e8a6902fe0fac1f7870908de08d420682050e162b744b1826503c206240e082e9080e102410f891108b60d141694b2b873a0c6a594c1c7131d27b65928179031a00c407b89ec964b2c94593c307014a0c62592c59d1546288443c4b238df609ec3924ad3838a2b4a4c9c1c7132527b6500807b075e14340ab85050a4a27b24adc13312b601ea4e5c1fb13952c86258829f04b52c7e0fa81f703152c262588b088ba7173c2e981ea963b0fcc1fb4197832e143a171c2fb05c52c6e2578b08963306ac0f04a1b928a0df2171c4af07e601cc154839f06be286c17185a9162f0adc5894b1588a612ea589c3f3088e1052588c2e706312c3e1af8808961b111c4a74b0b888e0fcc25889849613111c20c4b0787d2039a4a7c109129d2c161d6847107dd0eb61f783ed075a0f4a4a4c30b07b62522581c0ff136b12bc4da4b018656208a53bc29d026d26c60c585c91361245e195835f14ed0fde08284af122d057e16b815e86cf0fdc1b3855495ff10240c24afd875e11823ddc3650f752bee24983ec94e32b8453889ce95f3260c20e4ae186ca0cac5704af787e6286a57ac3f305ee1552573c3f305ee1562510c02b019e274419580fb1441133e14884ce94fb274419580fb14fa15c220cc3f30831279e077802b019e02c44f34ae386ca2b822d8c57f086915962b285b0818700240614ae181de0de24c3c591130d2ace09e8ab2958f2b1c4b9c35f074203ec19589729567090c0d081828a57033c26580eb016214aa555c32b06f12a1e2d7841a950301dc1b485850a62132a4a6c1a50486042c543894d0115277607d832b13b929961d28135853e04d24f9c01113e527e602289f9135503d61b280f506f5296e1778424943f03fc4ee42cb85ee0b2a4f6c1fb019e296c00280bc934b07e40fa80e492ef0c6c1ac806e8137067c04d43e986de27b20f2c01d01bd065e4a285428137026c0cb897682ff12241f4409b87fe07140c28019014a026c0f181e5051e05fc4d282a693b303dc500443985f610e2028c30700a126961ff81c5084a061c13081e493470ebc255842692ef26943be494f832a2aaa16fc0eb05bd14be077852e8f7700d44d147b181de287a3d2c03515c51e6e0138ae08a43009c29043c5845e29920f7c1ad078904ee0f7813a83d700d44a7412983d604a23c8c0ad12411d1e17c8a80841b09b4559420b80820b020f8c47512ed065e3c8879b049a102c4d28031055201d40f881ef0e8e011c27b84fb0a1214042b585191316065c3d8804706020c541d38a130f75065e018820b041a0b5c4ec819700cd1e464d28af50f36069c1ff89a500620aa402782f90f4a06e42208a0f0f21081610281569527015c49147a580ea07c40f784fb0a3202523cdc7a50f36269415480750e8e011c0818a568f37067c54987a507fe108c1e283af15ce2bbc3cd4ae78062063c573807c95eb2bbc3d84a9395261e92579c28d152d2a4e154803100ea07c40f7804f09ee142454947a5934a1e92578c0ad06352bbe1808aed815a0c62573c5110a7e))) (q (q (ReplayFast.packedGroup 6 0x248418c8b1106361dc41798303073a1dac38089a50e4a1c0e26387128e0325fc18c8303060e2c4410a821903ea07e409580e702191bfe4c885208ddf06d43b846ed8d521ccc38f46c9804a261235fc3b7080703dc27e431f8ace003c4c0840305820b0c18f89c88d670ac4156833485130ab421283d2847f0a2411f46af81ee26fa2e3c0f701f603ac41f40f3907a03cc429417f82fe1aba1c4c02d071114e616b86b289631b2435f82b70d71117e0918a70871304145158a0301890e1e08f8538870b05843af822d08be171a123c24711b61682123c4b3096223e206fc24701bd0e0e1c183850dfe0e243814385870e0e1438043838dde1bb41c186f291cf0e7c537469f823e0e8434f8ad491cb0b5c51f48e3953e166a29cc9dd01f6166c29c813291c312bc2a14723874a12bc391438d808e0e3246ec075123a1554049835d1509231628f8ad48a2b0bf428a442b88560b32455ca5901fe26a22a5c1c71359128625084c8880f0cac54142c5808604f4397819915fe101c1df82c508b611ec0ae41bf8a9606fa443c3ff030d221645d811f10e12136157830105e1212e164881c8b6724fc2848a5881db03b42d985091531202e1af8311130d03c60788919152920261b589608f53003c16047a7807a0b0235bc92702261ada38cc303062901ae1958ada80ab01bc0358055144d1c5e1b7836d13910a3e147812a8e2b0c1c18a46c3849226c2360c6a90e2a1b0c38c4057807a015c03646a9898a1c5a295c0270a55161e18285868d4b1014488414580660512350c033138d168659385a085331284178409f951a0a6404f45c3815a269a2d0c5a1086e01622d0c5a1109a221c2e1880b0a1700940238a130a2e142c55b45c38b42213407b80ad124223b4056888715e2044408f86a1098e2a3435245a1910e168447186a90b85145608f85148d531af402c88e7009e033c35446bd8156269a2d0c5a1110d1ad65098517132a27722d0c34f0b42202a351c30113751a7e567851a8b87028c40545a181562b3447182f90092269c02c811f1426146c2d08a8f063623b41ce84c71252239a1bec2fd00ea24742aa800714250c461558af483ab0aec2cb837a81bb0c4406e40a9815224820e5c43d12260a520abc99f007a0ebc160841b064a0df2050c2d70141023e2b383db0b8601740ea8afb039501660ab80ab109602b440480a50d3e23ac02c88dd04ea0b5c4a488e080b3023c474815701560164425469f811e23a40ab80ab10961a7c46e805987920164462469f811e23a40ab80ab10962394056880914b2143c4a285110b5e03fc052827505ae23841808315073a12bc3fe82b706fd023e0ab80ab109602b440480a5110a011c50581570156212c47280ad10122964284891d014a22143d487a70d3e237404788eb05fe16fc51481b91156067c1ff89f71482061c1e583bd0026092422d809186620b02047c69f11ba0ab40ab80ab10962394056880914b2143c4a28509123a03fc05288850f521e9c18283f9062a0e74048808f145222ac178835d06de0db41bc8a33064a0afa047c1570156212c47280ad101229642878537014a221404789268123011c3d487a7124a024404a88e1022a0b744558379064a273451a82be8d3f055c055884b015a2024052888505ae2384550869f11d627d41ed898103aa0d341f6469f91ca2964284891d05fe16fc51481b91156067c1ff89f7030e10941e08249097d055e472869f11d21a8c46e831912420c1c18088eb110a238435a884b01fe00c403d8509123a15dc492815703720b5c4f288088d6b029c40482d714711a8e34f89e311d11a7e472869f118a068c42580ff0816130408884af0d45055e0ab86b48d3f102c47284c1074a12bc02c884b01460674404894b11ba1b0419580cf0d7a0d5434f405991ca03fc0c9802f0102144428785af128a2c6c4da88eb06ba0c144c981c700b125fe0208936839f064c2238b1c81bb25fc20281cf0032006c178809f01ba263a488c19b15d11d060d089ae843f04243a041679222059c22b821e945f004400b806a8e6b0064009806a832f12bc0cb47338d861c5438dc6c30e651c5e38d87150d861c5a38dc4db09c2135438d473389da1cd2361c4f309ba1b0a38bc4db09a61c5a361c4e90e651aa607d8a368b6f0e8c26386a915161b0a1c8c3910b6e10d2000ca1f01fe28bc2cd8001153f144c1bb4917820e245a4cec11113392a3e055892087a301fc288850f0b5e25141e8841a94eb0a4414584a8830707dc0fa8199030524ce0218179126529761ed83ec94a70fc458f475d8eb204543ae4a4d88760fb2510c3c3084128060d381f703ea29d21bec2e106f9053e019814e821f252c4a981af021d27b60fb81f516511d7608981f503f21d643ae811f01ce0dac3b5497192e21d3a4ecc1f703ea067c53a4175833205d2499c1f703e624ca0bac17702e925c608989708437084c10d82a6900f2c3c403457d832a2c22224c57d0891274e23c845a937f03ec42949ab928e0dfa4c8c325041525ae255837e92c7285c4fe89d28e27045c26583690e25107607c81fd032212c420e46ad8786285c19884268d3b0b5c52942018d5a080434e493586ca03bc4da49158d9a2a343554125824a25aa3fec4af162515960cd8440883b2c842b2841c8ebf08b40b6474d820e12d41bf46e9888e) (ReplayFast.packedGroup 6 0x8dc327462b874e1332314c487093226620aac3e502a90986314862b09ca18b20f7c1ef04c22804205426185da06c42128485090e098426ec6510d2a1a3426e864e84c30984363462185da0bac11d8a75054d13a635386910d1a13a432744e789ce19e433d84e50ced139e273869109e21a5a273c4eb09ce1a322a7c65b0cc213ac32e41ef83de27642a741ef802a1b4c17681ef055a121424387630f321e8c0c7819f0c42186c26d861c8da702ac4f446c785da00840cf81888ca3194427084f30d31153e0cf854e8d8b1b1427084ed0d351b1634a84d90d21194632a84db0ca11ac603085e68d4f1a9c32984e50ca11a9e27984ed0d2d17be08f891e8b732b8450a812f139d16ce01289748b370e9c54e458585ca0c622a8c269031111ee131815484e302ec322420988f60822128ca230c89093e12782510c3d021e00a808704e202122a7c2ed00420ac42118425138625a2205c2ed0362102a29cc243034e29b2232c0f908c908ce0c083ec83b307740ec806e82f705ec01d806f0e6a08cc0aa446581ee03ec42441ff88ca051c0ff8551157d09b6136854e89a3120c1078583067912e605c85ee81e703dc07944b1835e2aba245c02f1521116655c838e885f0e94217445786060c04478444d92f2298a20fc48b09120b42208c41f05e1102e204842484c7098c0c44409896e12e44cc43dd86be12bc50441d5884a108c25583af03a90f460b0875e875b26542ac8a6106f506ce1e880ab1186009c1d685a1149206cc45f8089065603a420483dc875b02ac1d683dd934e01621d6c8c3075a22fc05583dd147d10261af88e707bb0b5c56688c0875b230c055894b12a6269c0c680e900b2155c54783af118e111c1d643d181461fe21d6c4af15f223821c3c32515890da61c781b9098a110a091ca9502460da44bd413f830a061c09f824513bd0dce20482450e810c360078ac8859b0a2c13082a681c70a9c55e828b01c508660418110840f11bc11a8206842312844b2842483f312ac19141f785ae09d20e8c2d70599073606780b10f6105fe0d989e081af02ac18c407d964e035c03e8215043205fc1818301025627643dc878b0f8a0b5c08f82750d4e02ac3b7417f81ae01f40bf89d90f72140c3e0417f93b21e2c3e080df0ede16cc21b87c481bf02ac56640d780fa05d44ec8754812724fc284407d80fa02ac0ba8acd01262a3c18d8319164e0e7418180d705ae1ed43bd87b3019e0e1a06bc7450eae1ce43a783f300ea2b1c3a4409380fa02ac226840b08aa12ec0ce817e80fb05d40e8807d00a61cdc01580d701be0aec2b5891d012607dc18640938eb21d740238ad501261dac17f86ee81bf07cc1d783b715361d8206bc07d00a605d439b81d103e61d9459387590eba0eb44b783af153501f60ba807d01ae07343a28b270062085410c81f503f21ce4507804f0e76037c07489510a12247450989711485073616b8211014a07343d9859b0a262962108c7b30ef62964284891d15aa10dc3da40d78e6e0b5c3b2407d80fa035a0fbc767066e0d043b5838d0b721d6206bc76702ea1cdc0e8840b01ce1154226821108b2086406b8335019e0cac36986db0976104436e407d886e28440e881f300fa1ef40fb8a9b15ca1e7a0fbc3af03d501f60e8840b02ea039c22b8455089a085410881f7043207cc03e83af07a605e40aa800f0ace035c268837303d61f0c06786e886e707ac3a4407d806207440ba81f3153601f43a4873f01fe0d7c0c980810a1e2514581407d80620dcc3ce83b703261ac403e80a50a121dfc48e8ad486e700c41a3c0ff042f0d7c1d084af064507460738457089a102c0e8819907a507460cc818d068e02940ed81d106e6085c22b83eb13da0f721d6c7370ec21d943ac83b70eba25ba1b9c175140e0dcc0298a53006201f42878945075a0edc15b879d0e1628f21d6c03100fa14442d7841b082e12bc22387c287070fcc17f858486e70aa439b87610ece1d643b883b70eba01d41f982ff0b82145c2d5856d06e50d1e0c6840b02ea11542268215159a0d1c018807d0a1a143c2b78945039a1cfc1db8a450d8a0c944d384cd097612c426a86c6839b073402943478e6e1d843b283b70a71073616b87b3134e03fc47087b482eb05d44ec80e7089a02b40c08977075903c60278a0c81cf039c01e82c1015a0c6c0c0871081cf1c0407389330e322c9c0e68701164e1dd407b807b0a12247450984370f3d039e380802f164e03c439c870100f2085410c80f7086e1d3c09580e7073a1d241af800106460c942578a170ea9039e21b8455042a116410c81f503f20c5454e82e7068e1344073810d070503c63808b2701ee086410a843702560f4410c8b27042a1c0421b812b03ea07e41ce831505e60b9c07380f114b20e8428487850f2a247451440f1873a0c54593821903f207d410a8701086e04ac17380e70f7a1dfc078879287a300bc1e880cf12b61ef408f877e87a32964284850f123a251438f8325057e0ebc1e187250f8a064c25783d08e4b2b54470878a8e3f03fc0fa81f9143e0de41ae836501ce1e52372c4ed09d21b9238cc025005e1cfa380c97f0ece1c0405680a50e6e1d64023871906020c5407d80cf074e28dc3b547198eba1d6439b87651486146c29b804701f6033c4938a37073a1c643b5470192fe085c10a82110432)) (q (ReplayFast.packedGroup 6 0x7c041829101e61174272865d010e0a9c176802103a61c32043c2b3055e08e411b85e5093a05840b1826108761a1a041c69909ca1a5200fc01f06a6083c11d8485026200fc0418621054e0854148899908d6056a042c1470c0e17fc0a685fc8107007c1a9820f0262020c0b8866d0c760d6405c85e88107093400f8353041e121401f829100fa102c072808b010a021c04183c503ae05541e9816c8117083c00f80e5090a00fc03e840b049a0bb41728319014a075c0ee808b0ba20d4c01f8021002a0564103801500420564123416d82da08ac15b86150c46180c1138630848f05b411582b70cba185413a8603081a0524423422b8c4e181c30c82270c6905b630286250c2e089c31940e586a600fc1f281df0bb2175415b85d6803f1c2c2a7820f047604c40b6848505220a9c01f807d081608ac1e981ab02aa11ac17582b30562007c4ab826d01ca02142e386dd0be508ae01f80b709d602ee05d8664844f088c0ff420f89d203cc01f864f09d619241a9834d06b2191432385e10c860adc18e80c70c960f941ef86b10c02193419d822b02c6162c2a38ac082db1a54275867c82631314098816d0d190706117828b038105b626d84d50d2d04c62628131041e0d4c113817102da17c431c417183e605c20b6c4d5041e0d4c113816d0c6d089e33584d50ccd083e10784d509ae19da107c69109be19ea0d0c65b06a6195a0b8c48505da0bac2378999095209744f84131848e03ce07984c50d8903ce14e84e901e61a6c15982b102620f9423583df0c1a255c3448335044e058c31f8481069a0d640f682830ce2179c06384ff0a8219e40b8413181e61a0c01f81310cf6198415b83530cd504c60798683007e198415b866b06ae04c42f340f3866a03cc1a9820f09da068401f420f89da0acc15883e508d60f7c1ac86c50cce18242f28687069a255c113848102c619bc31e831d018e07b4141820f0b060cec164865c834302dc32e415b8cc61a1415b866c81e70a7427440bb856e19d205bc67f056e199a01fc4cf02b609dc01f81a101e6095c05b835304c902de07980bb02b6068426c863904c602dc2f3426384ee00fc07984cf06b2095a05dc15b04ee0684267862f016e02ec2f083570c89095e32886550ca6135c32441ef82ba195426f864e834307bc176802104ae098c0d084c084af00fc362803f099e1954123c65309aa193a01fc27702b603a417582b30562007c01f84cf0502095c317865304ee056c07481ef05660ab4158824704fe255c2368270850309dc0f7837284af09dc0ad81ef055a0a041ab83e309da095c47c83750ccd0f8e0ad83e304ee0a041ab8639017619aa140c40f02b60f8c27686ee84af056c12b83e301d2133c15688db050206bc357440f82b60f8c2f380b70c710f8e13b815b01d20bac15982b1003e00fe237895701ca00fa19ac3350d2213d433d433589da13bc33b403f84ee056c074820713e200fc3744277899e13a4079c1ef0982056c07482ad002a03cc0f784c102b603a4175801f0b9503ce4db80f284cb19b405d863a84c711d424f82650979068613c818882bb068427a84e10cf90556010801502aa05720d0c69509c619da0b6c0b906b217920adc33502da0bb4267815b0bbe194a0adc2ad03de056c2f5847b048e133c20783d30c96098c300814b02920682131c3e30c9e193432184eb0d4d068630982770c5d056e25584cf09d207bc23d82ad048e12ac26782ed0042193c2758649069a191c0ad827704c5056e26786430042005435882c902b60f8c326416d866a0ab40f7816d048e104c13b840f03420ab40f785eb08f613bc27683d30cee19fc31b834d0cde052c25c86088bd7233c25788ca89730f8c32e82c90d0d11ee15682af11e612bc477441389da07bc23d840f07a6186c33f85eb082612e431b447b855a07bc12382ed0042005423d82ad03de091c1768021002a103c1f2826302b9103e255840e82db0bb40b683350bbf07bc260827d004215420b6c16d081f133c274416d866a177c207816c87a70acc15683d2881f103c31c85ed0cf60d4c33585f186b202e42f345ed89ea1a42207c27713e105b62ef8021002a103c0b6817902b105b60a082b305620f941ef846b0c1a1a243628691044e058c240895709ea05b431f867b0a8207b41418359069a13fc2f380c70ce1103e19a81ef05660ab42f5840f07a711ac1e945eb85da00841318aba881f177c341861f03de0ab431c814d119e103c34845df866a07bc1768021098211a425d849f04fa062225cc2ad119e053430d4335899e07bc2f687110bea0cd427784e30bee17e41b9c46914cd0cd619a85eb0e2217d44f8848503e611bc4cc8373040d0cd62f887110bea0ab415887190bbe1c7c2fb8469066a12e238fc1fb0e2217d426785ed03de0acc15682b10956136412385f904fe255c23684b88e331c441ac85f48e23133c2f684f30be51a36346869509a61a42385c46d0d651b7627585f0899f0bb4010858503ba1b72045c437099d021600a808503ba022a377c5e5016e18da30ec61d09ca186a1cac3950aa51ba615680f28dbb075c0c246d385da00840d381888c2311cc19a41478c22051c0a486348d63194c274864f07be13ac32686a78c920b241a686468cf31ac433046518ca21a6c271867a8ca313bc26c867c85370a6c39842378c12) (ReplayFast.packedGroup 6 0xf6c18f891300b9099e57185291429031607d80c50e9907260da81c8845f0d7c1be41c98616107c00bc3db0616159c02e8017039208bc489843f05de2a92132c19f110d04be058803506ca03bc11381eb0f7604bc2934263896a0edc52282630ae60b84543426394e62912060c02d018109860fe81030179097625b842484af276c0f54253820a12bc2e7816d0a1e0b8450d42518c2211cc58a424f9342249a123c591143d08b6093822d0d5508a601282288183040c060403f87b60c2c202803e834b0fec1fe81a4848b039c1e186ad091212141f34225844a28cc4cf423f85fe28a211ec0ef155614a44f3423b81fe29fc4a3821a846f128426484a301e50076583801d046d08d650181ee843b067c1084109896604220efc48b128e077a0e9c21d03a5072e17381ca84330d8c10c4061844601820a9c23502a508de229823682cf01cc0b3413f963e04fa11bc44f0d8508c603a83828307060c162410982120c8a117c553052610fa116c22d111e0454457422d823e045c43641c18d521bb436081c109ca1c72115c0fb044d04d608f80fd026905ce35280588127024c1bb405f866e0e2a02ec56700ba017c0b9849314b908a6023801a84370cac10d8a04844f07ac2cb8aaa834306e40d04225807a0242060c1fd091600cc060850c84431f2c13a87e4843b0dbc13d421b93460dfa07cc0f9026b0e8c09a4219874a12b41bd421586520cbc2c04213946a03ca102c1b90409083e24883ee841b0ffc106403f922600fc21e420d834e1102101c2031105081e35285a084071a94437420180260b020ffc87900a21ffa0fdc483059d07d60b7811083e712ac4d541ef83fa040c00141ed855607b20f2c94503c907b62aa8577085507964b5842083bf042423041a593be285a0cec19d040101962808064834308f4443418b83520ffc0c289b2830f0d74079417194d21fb20b7c19b04862ab20a7c009029d010625a804104160b0c19283af0ad21d320b1c24300b10406080842e82bb0ffc49e415b80ee29420acc245030d05460948370802b00542084131802a0c3a094c015093503ce00a82f0818f2a9c13340c58b2a149400140c384f22712060c5250185015e2d38ab5133e1e9c1f0834b00ad02ee1b285a2817306944a540b780560af2042c381023e16da001c0c500060302036c04f05f214bc0018a0e80c3119c52f4053856e014a01fc015052a0a64266402186ba161a00fc1e50315006e07f85ee802b00fc00a84cf01e5005600f80150176021417680211552062200ac469010a299c05d808505da005400d82e5055e05741ac8353069a02e405b83df07ca0f4c21e806d028204a406386010bc2193c323864d00c210b442540c788fe13840f7863d0bca19bc343860903da031a094c6550c8219cc2f4860f0d1607bc0f68483018f018411480c702c624ac0b74085803e021400f80bb08d2115436984be817707d424f80ba819309f410c40bb890a11a44cc40b78172094405b84e102b50216242846905660ac422d849f0d8d007e00f858509ba077c00f807d010a161426e813105da0b9415782210176075c221821b02b102ee23882b3055a008400a827304de10244ac4085803e0ab415880850c2204c2042c2270172007c0ad84db016d007e00f808507de16140ef80f2810b0ab41588611010a007c05c80b709e6089a042c4870932032400f80b90176021431a82b7040e18ca064c2b30562083a05dc01f044e01f40ff40858932007c05c807d03fe02dc128829109e202ec1c9858503f60d6c54b824d04e6077c0428128803f007c0d08499042a0b943158314803f054427380f30b0a007c34b8225019218fc0ee81df0c3e093c0f940c9803e0acc15884a512ae154c1ca839308ee0e042fd8671019219aa0a8c01f02a1054e109823102b1054631c80f3090e05c4252863f08f21a5c15982af045e0874126820302a605040a8861f0c1a0fb4129843b0bee18b410683850cd508761178291090e05c4252863f092a11e434b858505da0acc157821d08760984153826b03be0a24306823f028215842a283d0843b16140ef83ec83e7087430641a188e218a205cc4cf0c8602e432d84f50cb902e632e81f30172197c2c284f3045502e61ce822d0cc6007c0d0866106b202e2116c1f30cba1614270822b83be190a0f9c1f3003e19820f9c22b0cbe19741ce858505da00841ac81a10172198c27086430476075c166818a8173178c234862903e602e4318422b891a0fbc32e801f09b61984331847100fa18a2113c6690cbe0adc340420f83e611d422d41ef850e0a0c320415d83de0574324420788e61aca0ffc4730c5105c615982b103e6274a079c0f3003e194a098c01f02621a6a019c03302e107be1ce81ee83a70ffc29c4065805601920e0c4e10e35039601680e4803f12ac00f4185802627a20b8c18f0a7905b601683f682cf0aa452b4159844226f20aac48902cd051e0138ade81cb0654585408b85f60d9a043c2ab15cd020e0808a64803f007c043820f05ca020c30581df0631020e00f80870262020c10782ed004205a404580e503ba0612072c01f0bb9022e15982af1499021e1078131003e020c14880f305660abc22e84e50cba021c153824d01161824116847d0b8a157c0728a4d04c103962ed81dd0c3a07fc24b8637038218f2045c20f0262)))) (q (q (ReplayFast.packedGroup 6 0xa2c086839d0de2019442081cd0fb1019617e835f041e0864032869f0f9a1384389401f803e2a3c352846482470fe4109401f802e07943c8821b151e1c0400f812310c9007e1828315073a1e440f2821b151e1f641208113080a1a940e3801f132509060678927055a14d416e827e84372a3c00b83050e02083c10c83f913f62a241b6836f04da0bbc4eb82be84331a7c3ed420f830e16444704187923a156c0c3822e83cb1e440f28a8f10bd079654781e1823e0bf43eb83a3019e0ab20e5c07505fa231404b40ed903e03b43f9418787e20ca20acc8b301da240209ac8df026a2402091c921060a0fe454480f306da0dbc0e5825312d20f5c0ed8122807f00fc0e541059326071c12081590999025e154896680cb2a741ce811f012e14ca01fc3d707d1005e21b818700f200fc3578065008e00fc00b830507f2033c08287ab11ee2964284850f123a246c29b8a9d05be0e744578137053e03cc02c836d06de0bba082c0cf008e0414222418780ca00fc1074065886e019401f80170f222044407811f06be061c51540a1809e0be4408801b101d023e1d0845880cb2a3c01f830515da1f4a01fc437007e019400b83f9060a2a2403e80a1011e2b32050c0a1008e25f407b8a0d0a1e240454e894506560e74080821b03620162050c08d03ed01960328a9d073a00fc0678047151e02842e3844480cb24840558017007e033c03283f9060a03cc1b6836f008e01f4177846501421a7c222885b073a2a82050c03f0142217a032c30507f201920c3c3a105e104161ce8a9c807f10dc00b83f9007e079454e839d03c2041400b897d0a12061c5358900830f0e7418283f9023e061a0f0c30507f2078418283f9103e25f408f8509030f061c04b41e5807e005c027830507f22a741ce8aed043104161958a05145604141d781e50a1d007e2a9801e843306ac0f0c187080d06ae506881e807f00fc1828a8f15da1f643ea827b0fad00fe490804f007d0586509881e803f044400f40cb9426217a01fc0ad01560d2a00bc03f002e032c197869f11f1005e2cd80cb007e0cd401380f700f6142448e835b0a1e251429b850d0a4a141448d85110b5e0c1402380cf141a0b7c3cd80630f561ebc4578169002e23c417c89250b7a012c0dc8161062a1eb41ce8137053a0a7c1508b03095e28f410c81e100b213e41708361065a06340d5858108360ecc466435b95aa23da19ac0cb007e083e54788550d3e214a091c20f08b500fe2cd80cb007e2a3c091808d04ea0b5c03e804703920cac34f89070f8e005c29088ba839328344854123807e032c432869f10c100fe2cd803f024628ac28789450656041451e4123819600fc09187bd008e023413a82d712fa240428481c9123a246c16f88b6807f032c091803f014301f41958a8f0a06148442e81c9108100fe18280cf080a00fc480806581420192091c0cb0a16032c34f8a8f066a20fc2e38122866b01f401581c90a2a0b5c42d40cb8f22032c19a859b10210cd64a48791019620340278a8f141a1f4a065c59b01961e4441289491036013c35a88208197166c19a879112920d6c40c80cb102d0d6e027897d01ee2834287881f128a0c7a1a5c7d90d6a1f5a19ac791151e00d43eb832b14d21f3c0838a450fa215ac2b886a51236130c4a285b90f990cbe21b88fc86530bf408f83a106be0da452740cb86560002037c06f03ce032c53b431f865628f2187c0fb06560c3c0f5431d874229f2187c59714790c2e182831507b60a42178c0970a1105460a880f284530bf440e822912090a5648480011209025e17e891d0ab6025c1c781b9098a0a52177c3f9060a2a240d884270396265c2388a4685db0c943d342eb84862c1a172c0f701d6210a036c8bb00da241a12ac1ab04a90b5616e85a2859b0fa42c3407f92ba01fa162c2c511b10b2600883bb078e2c1a13ec30304f90b16081805884e70bfc2d981b904e505660cd815883eb26341b581f485670fa4426401593ee005413742b1833e078212ec1b104b90abe1df89b8855b28642e042a78222119422386d0854b02b4549817700760a9206dc5970579036648d80d901b5056e0ad851714a90a96496854d15d500e65778038829b03ec1f98447095e28f42cc85950b5e149458d8415029a000a14dc7fb08be1fba14cc1af0a91074e5868058836b069c0e94017836a005a11ec3650479072e17781ca852b0c1452540b586da02d2042c4290109098609484ba82df1594177816e839f00bc0e7425392d2108a0f7c3f30326111c22641a193061ff20a7c8250326111c12940db923a246c04c81a101b5040e0c7848b0a22143429f852503de0e1c0a782608013040c13a848b14060022130c02f04c10a4e0ca808085230c0416a8acb0f510a2e08f8115108100e6055831b0072060449684a700dd0a260c080ad0b3a2b62143c39905360e5a05ec3af045500260fe8031000602f415b80090065095612a81e885070a7458c426386be08aa083c1910656041c131419d83fa0672140cadd110504be195812e818b07f40624257876e095a13fc995136909060cd82410a950956152825484fb0dac079427b927e25ca13cca2d133509de08a8a19145108d64c580cf046909ce36c86d508621b5a138c9c9057d02ee08a80ba84df0ffc247426d879627fc109426b802224ea02ec30b083e) (q (ReplayFast.packedGroup 6 0x2bfa036c017159a10dc550830100d20e7407380ad07920ad420f82ff01ee0b1c169800f008a0b0449d823702520c941aa835300da033c22282ad04e6046416c857b12aa0cf436f86e309a61b82036ca0d0356053c400406995860c3450b403382221c1200ec18100e2078c0f480d301aa0d6414681550465006e056818100e21c245784017886e01bc17f801701ce03dc016801b00da0ddc05d85110a12143428785af123a14944a280a10f6e22d4057811300d202540dc801d02de024402c88d3031e00cc05f80b3120d01a60228005008e01a2057c01700de0bfc07b802d123e1734022800500d301a440c40a18ab6247417f811480db006c480811f002e01bc17f80f7005a25f450685cd0a1a011400288170a4a01a605687a7007a2754034401b805a283c027806f05fe005c07b80a106ee006c48f85090226247449281b900da02bc02c8033879e039c4fb826f13de09941d783bd0272004c24f803305821e844ef40af820a05bc3cb406d805a02841bb8509123a24940dc806f0a2216bc07b804f05fe247c089801b002e283c036804313720b041d7833101c202bc02c816f0f2e060a070c7c7030502be1f98195127101b601680a106ee142448e8925037201bc07b804f05fe247c089801b002e283c21480e700f201d4144806d0222016405f88d711521e84188801d06ba02ba05fc02d06ee14442b180f7031e040c0fe80cf025a209425a825a80db01bc01683770a12247449281b901ee013c17f891f0226006c507806d039e05bc454406d82de01b2050c017005a283c027806f05fe039c07b807900ea03c445b87bf0142242c4be891f0a12044c48e8311124a0d740dc816f003a0444057c26b01c102864f1801680df005c21b806f009e00040508a0d121902860168a0f009e0be407380f706ee006c48f85090a1e1f2445e8113123a251449281b90142209c3d38325147a04044878059044a27f412e40a1819e0f240b782c480df10dc00b8001017d005e037811d0142005c0168a0f1162013c17c80f700f223ec1bb801b123e142447f8113123a0c0c1d3836b02690286016811d141e013c17c806f01ee02840ba80af021a05041bb801b123e142445787af0226247449281b9041a27dc137801d12bd050650688f6821b00b4507804f05f203dc4be8a0d123e142447b88af11fa044c48e81d3021a2492057c5c30143047403780af005a283c3f8804f05f2005c07b8079101e02841bb8303074e0dac48f85090226247409ac39b124a06e40b78134815f0474037804f086e2834067802d141e013c17c82ab01ee01e403a88f7115e0ddc2e685090a1a044c48e85050a4a249403181b902de044402c814105ce0ba40574141862a0e7414f88aa815f038439780af0d42233208ec06f11de01bc00b88f505fe03dc016807906ee02ec284850f115a24744a2811d11e60fcc11788f108ae0e9c1b585c3101a16fc2e081b9022605bc50e4135852e267208ec3ff04de09f4255854311e102fe484829505da08a2059c7a702ae277c25a81630b9101be4be8509123a14442d782b5002e00b409a8159009e1a745078925148606e408980b300de02fc3ff8823027e208205fca0d12fa143c4a2850d0a4a142415480f700f201d41958a05147a209440187f7017e0512037c97d0a12247449281b901ee143c29b80ad03022bc41ce806e816704d40598158817f02bc0fa40b38d3a013c17c897d0a1e25142848577056a005c07b82a502f2069c1958a05075e0fac1ea82cf016628f404740b3940a0ebc195814112fa142448e8a43023a15dc17c804f030e283407b81670096249428682a9005a01d40dd80bf01660ce42c7855d01a2272c1c441a7854a013c21b81aa82e705cc1d883b506c20d8c2244159886e04d44be850f128a142448e85110b5e0ad400b815915aa27745068903102e011449188d1027e24120acc0f7120e0c7c480413592fa142448e8135009e1a7449281b9034e10dc0d580ad13c904d609a8159034f28141d789f682b310dc480413592fa143c4a285370a1224741c0811f13ba293c52181b902b2083409a40bf89ee0eac05f4187890207ea0b9c2db057104ee2238438817f149427d80bf0276034429d413f87e6064c1db8447082d048e15b8061000504561d0835f023e08bc2198a4e821b06e40b7401d88961144124801c8123010c04882ae820b069c1ff8a41027e0802047c001105101961ae81f914b5008618284050209007e17e811f011e2b52000c59b003e03dc00b8305062a0e743c8801f021a01940008021030e045452c85090a1e247448d8537008e023449382df0786221208ac0bb0fe901960868305062a0e743c88065116e207c08a80cf05aa09da086c017060a0c541ce80e70f2204340008173030e048c0e380cf1156073452c82c10a1e0c941a98355128a1b941bf41cd819e005c02188d70206081a0e3c3f91512084a091c753024620920c3c305062a0e7407382c3057e008c192833106660ddc287894506f20d7407983f90f8e10020b9c017021a00861828315073a00b425780210645000600b83050002061c19285090582008c1bb410d860a0c541ce879100ca207c4be80cf0a1e14dc09b829f02e5019600b879105fa047c2e68a0d009e0c2c40b401f803e019454785c680cb007c0f2808d024e0c143c88a8f062a) (ReplayFast.packedGroup 6 0x37c4694005803e068c0478005036602ac4b68937119a008c1958064800b023c00f81a3010e253400288a8811f007c055896d012601e603c808f003e02ac000803901be269c41289070a0623f2049c08f003e02ac043808d134e024c22384af045a1b2c4a684c08127021c1db80a080f31a7c03c80fb023e0d7c047808705fe007c025859f132a27744da80a31025023e019801e8113068451e4087803e022404780ab134e25b4043408f8112000400f80ab011e25b440a408f8146007a044c01f0156269c07d801f034602ac044800100720c64402882706be0e8411383af076e05fc04740898002007c044869f0a06037c48440898606035c00f408780021a7c47f407992fe007a019c0ab06320ba40d48033030a10940448551031500ce0ae83c103520ffc21281850126062200fc033003e01e4000801300ea02d404c885910ae215417f83a5098e0d7c08f838f0b3e021c57788508133007c0008098816b170c00f40a183d602562b985af0ff900ce019801f00f2004c056801b075e269c1878864806702cc00fc033002610dc04a8855014202d400f8447095e0e9405b80bb0656033c39583550dcd02ee04a8013086e01e400f80a1006602d4223885504a20cac18780fb019e053435d86fd075e1b6c42280c903e22a6a05bc01f002610dc03c80a10066215425784470e5a094405b4095803e025405040b786561ca205ac013016a10dc3ec40b5802600cc3e982a9003e00043ee83f305fe01d41af811f0ab2167c025401f80f2004c3ed8437002601e4000886910ca0d7c263801e806710dc03c80130066086443240338066028600080130fba10dc34f8866806710dc019409b8b2216a43fe838707b900ce0098005012a21043b5809500261f641e48845019e03ec3b68079088e12bc1d28241029a00cc089832504860b0416482be812b02842c880fb11c1020e1b28a31126901e6009800100f202d43ee809b10b20aa43b9877100ea10dc43382fd06be0e8408f8ad5071a072c28b851b066e0fc42b685370106213c0d8825d08460eb404a82e4816b01e40098001013621642e1886701670e8c1af80bd0035026e03c8013000210dc433869f0fba02665778288812b0ebc4b480b7064a02d203cc095013209940dc82ff023e012c03c85a4813309bc4fb8471093e12fc1348093011a067c21b8127012a047c214821100260f0c04c883d01de131c379409987420d7c05e409593ee067c1378437095611c417f8013074a0254049828b10820d9407780d914f502560098ad1108a27dc1e18855006e0ee43b6826f08e20ebc0cf83ff13b209940c481b9003224bc3ec8047012a145c2b6806f10ba0c0412582d305660c840a84093893e090c25f400b87e604ea003c35f05520fcc0494005800a001c17f800b000b0d941f982ff02b608c400285310545024e51889168017002c29740798a3e293a037c2d70575019606d8100809b0bfc13c809880970d7c53c401781fe092c0cf8064802710dc025806f000202cc01680170026203c40883770142142200bc06f002e000405980be8097012c0378017000202cc180897d0a1201340498079104624fc41340938df6208203cc0170602024c02282d3068601344be8509123a14442d78513055201bc07b80b300f20234118813f0136207c07687ff023e293c0cc813d0372070c559812b100e04440ca86ea813725f4286856f0a4a1424037801701ee02cc18082c7127e1e943a880ba812701344be850d0ade142448e85130552012c03780f70166005c1638161141a059c3a88825017608c2026c00112fa143c4a2850912362474154804b00de005c07b80b3060200b41a083a70612011416f804d05fe247c46e811307e620243fb404d81ee20a44118b011479012e049897d0a1e25140598017086e01bc07b8301062a0e74025881f15560cac11d81010362201a025c017058e035404680b3012601bc13a82db0af60c0418a839d05fe25f4284891d0096143c29b809b01ee047c506827b149e04cc026874b037a034427f40938002035400980b3002e10dc0378301005a203c049881081ab02cc00b843700de000405fc301005a208c049882680df10dc00b806f0a16000406780f706022a841ce806912fa143c06a8537121a23fc09b80bf0475035617f806f002e2a841ce80cf008e03dc01685090a1a143c48e85050a6e16fc0318137037205a414e82b0817f06c414f805880df142c000804701ee25f4284850f123a246c4a282df00de10dc45d890f05fe004c2e685bf11fa044c0dc81c902de0cac08085a080df005c3518001019e011c016850b12fa1434282806301ee14943cd8509123a246c16f8a0b002e0b1c03782ff002617342df804b0b7a044c0dc81bb017e0354457816f03a503560b48079065628141c483af0246088c1f7824d096a134415384c106a20d5c39340bf8a1625f4284891d00de0bfc2df81b901ee1734089804712360b7c28885af116e05bc2be805880df0004285890d0002142c4be8509123a011c48d82df117a143c4a28537019e03dc1d28b03026604dc16e8113053e01bc2df40bb805a0cac0b98a0481672bbc00b40af865607ac4c4800280df06e40b7805880db0e8c3814013802e0c0420f8acd01ce10dc550806900da0cfc1a4834d04e20b04225801304c208dc0e081dd03ae))) (q (q (ReplayFast.packedGroup 6 0x16d42bf89950b56026c1ee8b13056e02ea02ec05d00d30f2400a405d868202d408c8337073e011c0658067016e02ec05a811905f60d7c25784c70716167c4ca85ab162e0f72023ca9d008e02ec00a806900ba0d341ac898101b60b5c06480ad15d501760348119153a0e9c05a835f008e02ec1ce801504560ebc1f783e702fa0f6c02e80c880d32a7402380bb00ce02dc08c84af073a29f2023c01500862a741ce8119008e031c1d38091016a112c22882c106be0c9407d83790b22246c26582cd01f1019e568801480bb0b5c06d4015802a03ec08c401580d202dc21b8067019602d400a80bb00ba036c08c8447098e0d7c257809b06221a3c4b2869280cf01a403380c9019e10dc05a80b7153a04641ce835f095e164c14f802101c501a60338015017610dc05a80c900f2285c12280e30222082408c81fd0d9e0e840ab4067802a02ec02e87910511005608c805d01b6005405685030191005600a89210195005608c801501920e9400d85c3075e098c05a40158232017406d807905ae019c1d3801500d202da00ac0b5002a017406d80b505ae131c214821d0d71005603c803700ba036c16b835f073a011c063831313ee0ffc00a819f07820ee41f481d501de03e2033c05d01b601e408c82d700920bdc2148037012a02dc21b8315016a0ba41d0835f0cb21c840f685010ad6019c037814b02920ebc38787070842054c061409580ba036c03c811905ae01a61db80951285017608c805d017601e403480b7095e252406583f3088e095a034c11915420e9c05a835f073a02ec05e89f680bb0c04023811900ba0c54065815b00d202da0adc301062a10dc22383f3016a0a4417d809b098e0f542d8415991c6287a0abc3550df105560c7823482a30e842658117049d00060008220829f00041014147800205c20a2c001037d050e000878c828300043c4413d80021e2a09dc0010f1d04e60008778826b00043f5412d80021fb2095c001113d049e000886e823f000444c411d8002224208cc001106904560008780821f00043bb410d8002226a082c00111110406000886c81f3000441540f1800221ca076c0010fbd03a6000886a81c7000441740e18002220a06dc00110650366000889481af00043f340d580021f8a069c00110e9034600087e08197000441d40c980021f2a063c0010eb502fe00088708177000441840b7800220e205ac001106d02c600088a4814f000445040a380022202050c0011125027e00087e48133000444b409380021fa2047c001111d0236000889c810f000445140858002229a03cc001105901d6000887e80e3000443e406d800221da032c00110f10156000888c80a3000443d404f80021e0a026c0010f0d012e000877c808f00043ac403b898e0bec1d18712803f00041f983110aaa0aa4445400d888e13f2003c001000e05d40288783015a003444f80a70632269c58882f3113a004c0ff803b0002014400f806d10dd00ee000800700a202b4006889f06362bbc21480298362007200fc00100a220d407b80ad11060444063829f03fa063c37b86f503b208e40714013815a248c0bb803b035a006412a817b07990036000800700a202b43c1817508520fcc223800d0346248c0bb803b106a006402a80e505010036000805103fe003401c8834801b00040c9800d111a267c1d78402801b064c35f400780021f9c38a800108521f9c0528307074e027c40f84c7000e208422380010fce0294366400780021f9c00380190389001e00087430fcd0016223841c8003001c00080050026003443186bd1219003600680050026001c21b885e801b001c002800d0d7a028c40f400d801a001c00f86bd00b1007e0068007003e001435e81a3015623540c880cf03390036258894d000e001400686bd116d003600681a3000e001435e88d4801b001c002800d0d7a207a006c23f0a2e1464282800d0dfe001c00286bd11ed0036014804700ea0aa406780630a4600a405880eb001a050c0a34041883216b415c4007808202ac025800701d22892025c0410156047c00f80010096131c22389150109012e00080050072208a020c005002601043eb801f0002218c56a85170a3a14b42dd84cb107e078407484650016066c1024041803e0004002801310c60fcc17e811f0746111c263804110b62ad42d383d5066e0e42020c013000a007c000886305fa01b441f84c7088e047c1c0808d009e01340dc80ad030201c45888a2f03ce097c069828e803f0104019801e8083007c05589a7000a242c00f8005023e01044108ad50a2e146c2968537099603e445c894d0b410106051801f800a004c4308001000a004c00f8acd00821f5c18d819f003901060028013003e269c42f8acd10b61da400088630ece067c4b1821110a6131c16b86b8803f0014009843710be02b43eb80470196145c29687690ece132c41f81e101d206d42324007808e033c5958444800b0014047801f034602ac04382ff01f6001c524810f134e082c4a688d7064a06cc1d0811f0966012c51d837e800f01e4002c01f0156269c04383f3011e007c0d180ab000a0e84003810f129625340c680410365001e34f808f003e068c04382ff00ea01940d9880b000e1fec1a788c880cb0e84047801f034612c44a6829a800b023c00f81a3000200141d78557007220040d188cd0a06) (ReplayFast.packedGroup 6 0x27f4028825d01820162006c003003202341d287910002017414f802100b1000e0338003001a036418580d90602001c0538005019e00540088017025500461d184c701ee0bec025811507e6111c4be85110a1e16ec29b800b086a04dc0998165050a0a8408d8144801b000c006800f00ae04340088015006600ac08f4011801e1e9c1928ada801b004400087a7064a2b6c00640118616000c00c83a101f6009c1af8adb06460c9425782bf0786047a001c0670022000c01183310666013c2008305064a1e44000852b024e00fc0794023800600441928adb00332a3c00a400d81520052001c01100060054002800f058e0a22002c033014e00140954003864a000c161800d07920aac01183af004a006405340258556008c0178158804701cc032807500e22bdc123400d9586000e1928023007a010c000800f00620194024815501c2000c122812a800703dc067815507e6064c531850d0a0a1494031800302d60184006401180ce1e9c008800f014e0afc10582c1075e00540218065142e00660f7812a80231e9c15f820b0582010c54e839d002a00041e180cf01ee0044032812b0326040c03f8117029d004603982f505560c141af8a5902a214242878555128a0fc40798a890e2e2c0c05f4007800e029a007c0110062003c0008037002a0094223894f095e00640c6837701fe0e94288850f064616bc4a2835d06ca1ff451e8325075e00941bb850f0a6e014c01c82bf01a500e61e48179014604044f986b6803300c40078447095e0fcc00080370d920052008c031001e00dc0e78014801f00dc007801106be0e9400a8001004a03fc03e4017942e0f0c18a831906a60fbc1f381db0912258a008c00f006e00540188001002210dc17b83a5009a00941bb85090a1a15dc282856f00f2023c0af81d1138201ba008c43701322a841ce8001006e00540128016801f000401b8015002201c401c8087004a0ddc286856f0a4a03fc1e48179023a07dc08f8309001e006406780ae807300541af83c9023a0e842034011806e00c40008437010e0bec1af814302820054012807306ee03fc1d085090a1e144c191855b0a6e251450f832508c6004408f8039023a0aa404b832701160fd42c085890082163419d80cd0265010604382fb04b100e618082fb0582003c263805f05a5004601283770a1e251450f83250a6e0e8409d813d03ee047415f82c1078e0eec00880cf02a2249c08180bf02260bac2d04037806200ac019800112fe047435e8047147e0b5c06f811e8063029c0188015000200dc02080a1006602141d2823d01e2042c08281070071010610583250792009c03a8033010a033c1d2826701e2042c0628104806f00c400a80a70066021405581a30532254c03a8105020e0282018c001004a10dc0588031010a03dc053835f074201f2018c0b1004a0d1c0534001806e0004593813480032c9c06b84370126016c00a8031008201b400082e3004204b2020c05b002a03fc21b8093079203440c9802f032e0202018c03101a2016c00a80d5032a03f424585110ac607f4590403180b6005406a8195006e0f2401880fd052614442d78091028d00de5688037164e034201bc077164e278c0368041086e024c01b83a100d203fc0414077964e01a4017809b01aa06c403b80d681372c9c034809b01ad01de4cb84ab11c60e9407f854301ea024c09880768137087c0ef83a50966143c0498945026203d403b40958252250203cc0ff00ce2b0c50b81a500460c9451081f306ed016e04e8a8f00f100c6018802500b5024658480d481070d7c03ec1f904dd01e603c802b025901e6019813480ef2c9c076406d964e027a02dc05b0fe201b440884cb12361644075881311c2203a02dc07700b61a9440a4077813e029402d881501ba027a036c05b0b36205202dc09f014a016c18b809f060e029402d812500d9016e04f80a5060e24c404f874700ee204c039809f00b620341558811000e0d7c57b8591160501de00c81c5013d01b63f883a700762042034c0330191019e593807d01ce043a02ec0cf1155011e019802b010d010600388228073068c03a402b805600e4020894d008e10dc04740478076040201cc039005602ac4b680a28073001401c80fb032207f439e8b1a805700e4002802b076e011c083812f01aa2534076404780720014067832b029900e6002802b12fe00e402381a301a603a40558b2b0479011e0d1802b007225fc00280d3015625340d984b501be01b416b831d134e0142020c0ab017100e60d180d0800b0fcc0558005035e25344a58055024e0aa418c843705e62a04046400580720014070403983460192002c039076e001201cc97f00a900ae2148038802b011c00a802b054a0322015c02b01b6046402080b500d2239405d4041802a010401580db05ae01742bc856d00ed017602e80f906d60c0c1d3802b01b6011c0658067016e0b5c08c82cb066e0a1c391407793a2046202ec02b01b6011c0658067016e0bdc15583f3023201dc041402b802a00ac020c3c9017500ae0158341016a017451f8118805701742d380c90602019c05b8119095e011c065844700560b4c00a8079057201042b98575031a16bc2838b13075e27e203cc32b02310176180805d05a20f5403c8437016901e603380b7023212bc02380cb088e0fcc17d84c7086a)) (q (ReplayFast.packedGroup 4 0x54016807b0a1e25141cf81090a86028c25581b1132d00260018007000203ec047800b002a00b410b40018002002c00880068003002c00a8009000e026400689eb000100363c8800480172a3c002400992920012003c005129203640018055000a001c3c88000800f07dc00c40058006019c006800f00aa001400a8073000e00d415480a7009e002c009806503ee03641808aa1073a033c07b897d00761424286850f024e09d4004808b0a0a14dc0708133026e08dc090811b053a0a8400b8063008a0b4c1a2833f069a0f6421380950381005e286856f0a4a019401a804f009604540b5812309f20af410a83a913ee0ffc1e082b28027001400a8007014e004c34e80d880272a841ce80cf01ee25f401d850f024e14dc09b829f036e0382005c12b019e03dc4be85110a1e16bc2dd8537027e01940bc83a301ca002c09b80e103720a0a007c00d0006019c00b80a1001e0054019802b0239003e00780a105f60d7c0398013023a0fcc581844702da16440c9801f1526034a009c00f027202b457780130636034c0ef80290145005e059800e802301ac00a400d80060234007800d075e006a006c00f015a0c6c57780b1008e005404785d3031a0072001c06700060234026800d001e02c43d3899f008e0c941d7801501f6022404383cf044a) (ReplayFast.packedGroup 0 0x2c9c21b8003000a001c000808f06be03ec004811d0066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16278 : (runProg 6 (evenMask 217) (s16278,get4 s16278 0) p16278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h38 h64 h74 h80 h85 h88 h102 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s16278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6801,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1354 u74 74),(R u101 Z2738 101),Z4272⟩,⟨⟨(R Z272 u38 38),Z7118,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1552,(R u57 (R u27 Z3014 27) 57),Z4684⟩,⟨⟨(R u16 Z687 16),(R Z7782 u110 110),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u104 (R u101 Z1985 101) 104),Z3351,Z5171⟩,⟨(R u116 (R u88 Z1034 88) 116),Z2382,Z3663,(R Z6147 u110 110)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6871 u110 110),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z1395 27),(R (R Z2800 u102 102) u120 120),Z4368⟩,⟨⟨(R u88 Z382 88),(R Z7161 u110 110),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u64 (R u16 Z1625 16) 64),(R u121 Z3142 121),(R Z4751 u8 8)⟩,⟨(R u16 Z734 16),(R u121 Z2102 121),Z3412,(R (R Z5770 u100 100) u120 120)⟩,⟨(R u85 Z1126 85),(R u16 Z2439 16),Z3754,Z6384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6927,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1475 85),(R Z2855 u120 120),Z4512⟩,⟨⟨(R u10 Z482 10),Z7513,(R u10 Z482 10),(R u10 Z482 10)⟩,(R (R Z1760 u100 100) u102 102),(R (R Z3208 u110 110) u128 128),(R Z4887 u8 8)⟩,⟨Z883,(R u108 Z2201 108),Z3508,Z5975⟩,⟨(R u88 (R u85 Z1175 85) 88),(R u116 Z2578 116),Z3839,(R Z6662 u110 110)⟩⟩,⟨⟨⟨Z161,(R Z7024 u110 110),Z161,Z161⟩,Z1530,(R u57 Z2950 57),(R Z4584 u100 100)⟩,⟨⟨(R Z666 u69 69),Z7700,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 Z1885 37),(R u64 Z3273 64),Z5034⟩,⟨(R u27 Z941 27),(R u37 Z2281 37),Z3593,Z6046⟩,⟨(R (R u88 Z1249 88) u120 120),(R u116 Z2677 116),Z4080,Z6734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6834,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1358 u74 74),(R u101 (R u85 Z2746 85) 101),(R Z4300 u120 120)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z7126,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u27 Z1564 27),(R u121 (R u91 Z3040 91) 121),Z4704⟩,⟨⟨Z691,Z7789,Z691,Z691⟩,(R u101 Z1995 101),Z3372,(R (R Z5469 u100 100) u120 120)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2401,Z3718,Z6157⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6881,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z1400 27),Z2806,(R Z4408 u120 120)⟩,⟨⟨(R u104 Z392 104),Z7315,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u37 (R u1 Z1666 1) 37),Z3155,(R Z4777 u8 8)⟩,⟨(R Z774 u80 80),(R u10 Z2126 10),Z3420,(R Z5798 u120 120)⟩,⟨(R u85 Z1131 85),Z2488,Z3810,Z6516⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6986 u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1493 85),(R u57 Z2929 57),Z4528⟩,⟨⟨(R u27 Z531 27),Z7522,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1773,(R Z3258 u128 128),(R Z4893 u8 8)⟩,⟨Z896,(R u108 Z2250 108),Z3528,(R Z6006 u110 110)⟩,⟨(R u88 Z1183 88),(R u116 Z2583 116),Z3861,Z6684⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7034,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1536,(R u121 Z2973 121),Z4612⟩,⟨⟨Z671,Z7724,Z671,Z671⟩,(R u101 Z1896 101),(R u64 Z3277 64),(R Z5053 u120 120)⟩,⟨Z989,(R u37 Z2291 37),Z3620,(R Z6080 u110 110)⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R u116 Z2695 116) u120 120),Z4120,Z6743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6843,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1378 91),Z2768,Z4320⟩,⟨⟨(R Z321 u8 8),Z7134,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u91 Z1586 91),(R u116 (R u108 Z3092 108) 116),(R Z4716 u120 120)⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R u101 Z2000 101),Z3378,(R (R Z5613 u100 100) u120 120)⟩,⟨Z1113,Z2407,Z3742,(R Z6269 u110 110)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6891,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1422 91),Z2815,(R Z4432 u100 100)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z7360,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u101 (R u65 Z1703 65) 101),(R u64 Z3173 64),(R Z4807 u8 8)⟩,⟨(R u16 Z796 16),(R u108 Z2145 108),Z3449,(R Z5870 u120 120)⟩,⟨(R u88 Z1136 88),Z2547,Z3817,(R Z6577 u110 110)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6992,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1507,(R u121 Z2939 121),Z4544⟩,⟨⟨(R u16 (R u10 Z577 10) 16),(R Z7533 u110 110),(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,(R Z1812 u100 100),Z3263,(R Z4917 u120 120)⟩,⟨Z924,(R u108 Z2259 108),Z3568,Z6011⟩,⟨(R u88 Z1230 88),Z2587,Z3875,Z6720⟩⟩,⟨⟨⟨(R Z193 u100 100),Z7065,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1540,(R u121 Z2977 121),Z4644⟩,⟨⟨(R u10 Z676 10),Z7736,(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R u64 Z3281 64),(R Z5069 u120 120)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z2325 u110 110),Z3637,Z6094⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2700,Z4164,Z6769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6851,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1385 91),(R Z2777 u38 38),Z4348⟩,⟨⟨Z326,Z7142,Z326,Z326⟩,(R u91 Z1597 91),(R u121 Z3132 121),Z4728⟩,⟨(R u16 Z729 16),(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120),Z3385,(R Z5749 u120 120)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z2430,Z3747,Z6364⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6898,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1426 91),Z2830,Z4464⟩,⟨⟨(R u10 Z475 10),(R Z7385 u110 110),(R u10 Z475 10),(R u10 Z475 10)⟩,(R Z1734 u38 38),Z3202,(R (R Z4867 u8 8) u100 100)⟩,⟨Z830,(R Z2193 u44 44),Z3475,Z5958⟩,⟨Z1148,(R u116 Z2568 116),Z3823,Z6590⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6999,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1524,(R u121 Z2944 121),(R Z4561 u100 100)⟩,⟨⟨Z640,Z7559,Z640,Z640⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u64 Z3268 64),(R Z5020 u100 100)⟩,⟨Z932,(R u108 Z2268 108),Z3577,Z6030⟩,⟨(R u88 Z1238 88),(R u116 Z2623 116),(R Z4028 u8 8),Z6726⟩⟩,⟨⟨⟨Z247,(R Z7089 u110 110),Z247,Z247⟩,Z1544,(R u121 Z2981 121),Z4664⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z7756 u110 110),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,(R u37 Z1971 37),Z3319,Z5120⟩,⟨(R u116 (R u88 Z1028 88) 116),(R Z2351 u38 38),Z3644,Z6132⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u101 Z2729 101),Z4188,Z6795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6803,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1355,(R u101 Z2740 101),(R Z4276 u100 100)⟩,⟨⟨Z287,(R Z7122 u110 110),Z287,Z287⟩,(R u27 Z1554 27),(R u57 (R u27 Z3015 27) 57),Z4688⟩,⟨⟨(R u10 Z688 10),(R Z7784 u110 110),(R u10 Z688 10),(R u10 Z688 10)⟩,(R u104 (R u101 Z1986 101) 104),Z3352,Z5177⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2388,Z3666,(R Z6148 u110 110)⟩⟩,⟨⟨⟨Z35,(R Z6872 u110 110),Z35,Z35⟩,(R u27 Z1396 27),(R (R Z2802 u102 102) u120 120),(R Z4384 u100 100)⟩,⟨⟨(R u88 Z385 88),Z7164,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u88 Z1634 88),(R u121 Z3143 121),(R Z4766 u8 8)⟩,⟨Z739,Z2112,Z3413,(R Z5772 u100 100)⟩,⟨(R u85 Z1127 85),(R u64 (R u16 Z2445 16) 64),Z3756,Z6496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6930,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1481 85),(R Z2856 u120 120),(R Z4516 u100 100)⟩,⟨⟨(R u10 Z484 10),(R Z7516 u110 110),(R u10 Z484 10),(R u10 Z484 10)⟩,(R (R Z1761 u100 100) u102 102),(R (R Z3210 u110 110) u128 128),(R Z4888 u8 8)⟩,⟨Z885,(R u108 Z2205 108),Z3509,Z5976⟩,⟨(R u88 (R u85 Z1176 85) 88),(R u116 Z2579 116),Z3854,(R Z6666 u110 110)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z7025 u110 110),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1532,(R u57 Z2952 57),(R Z4588 u100 100)⟩,⟨⟨(R Z668 u69 69),Z7702,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R u37 Z1888 37) u38 38),(R u64 Z3274 64),Z5035⟩,⟨(R u27 Z945 27),(R u37 Z2284 37),Z3603,Z6064⟩,⟨(R (R u88 Z1250 88) u120 120),(R u116 Z2682 116),(R Z4084 u100 100),Z6737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6836,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z1362 27),Z2753,Z4304⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z7128,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1580 91),(R u121 (R u91 Z3041 91) 121),Z4708⟩,⟨⟨Z705,(R Z7834 u110 110),Z705,Z705⟩,(R u101 Z1996 101),Z3373,(R Z5471 u100 100)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2403,Z3721,Z6158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6885,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1402 27),Z2807,Z4412⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z7348,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u37 (R u1 Z1672 1) 37),Z3158,(R (R Z4780 u8 8) u120 120)⟩,⟨(R Z775 u80 80),(R u10 Z2135 10),Z3441,(R Z5812 u120 120)⟩,⟨(R u88 Z1132 88),(R u57 Z2497 57),Z3811,Z6550⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6987,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1496,(R u121 Z2931 121),Z4532⟩,⟨⟨Z565,(R Z7525 u110 110),Z565,Z565⟩,Z1787,(R Z3259 u128 128),(R (R Z4899 u8 8) u120 120)⟩,⟨Z898,(R u108 Z2253 108),Z3539,(R Z6007 u110 110)⟩,⟨(R u85 Z1187 85),Z2584,Z3862,Z6713⟩⟩,⟨⟨⟨(R Z190 u100 100),Z7054,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1537,(R u121 Z2974 121),Z4616⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z7725,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,(R u101 Z1898 101),(R u64 Z3278 64),Z5058⟩,⟨Z992,(R u101 Z2317 101),Z3632,Z6082⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R u116 (R Z2696 u100 100) 116) u120 120),Z4140,Z6745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6845,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1380 91),Z2771,Z4328⟩,⟨⟨(R Z322 u8 8),Z7135,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1590 91),(R u116 (R u108 Z3098 108) 116),(R Z4717 u120 120)⟩,⟨Z724,(R u104 Z2046 104),Z3380,(R (R Z5713 u100 100) u120 120)⟩,⟨Z1114,Z2414,Z3743,(R Z6270 u110 110)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z6892,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u91 Z1423 91),Z2821,Z4436⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z7364 u110 110),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u101 (R u65 Z1704 65) 101),(R u64 Z3174 64),(R (R Z4862 u8 8) u100 100)⟩,⟨(R u16 (R Z799 u8 8) 16),(R u108 Z2157 108),Z3469,(R Z5871 u120 120)⟩,⟨(R u88 Z1137 88),Z2548,Z3818,(R Z6578 u110 110)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6995 u110 110),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1508,(R u121 Z2940 121),Z4548⟩,⟨⟨(R u108 Z600 108),Z7534,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1813 u100 100),(R u64 Z3265 64),Z4957⟩,⟨Z927,(R u108 Z2261 108),Z3572,Z6012⟩,⟨(R u88 Z1232 88),Z2592,Z3881,Z6721⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7066,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1541,(R u121 Z2978 121),Z4648⟩,⟨⟨(R u10 Z678 10),Z7738,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1958,(R u64 Z3282 64),Z5072⟩,⟨(R u116 (R u88 Z1022 88) 116),Z2335,Z3639,Z6096⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u37 Z2703 37),(R Z4176 u120 120),(R Z6773 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6853,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1387 91),(R Z2778 u38 38),(R Z4356 u120 120)⟩,⟨⟨(R Z347 u69 69),Z7143,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1598 91),(R u121 Z3136 121),Z4732⟩,⟨(R u16 Z731 16),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),Z3386,Z5750⟩,⟨(R u88 (R u85 Z1123 85) 88),Z2432,Z3749,Z6365⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6899,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1427 91),Z2850,Z4468⟩,⟨⟨(R u10 Z478 10),Z7389,(R u10 Z478 10),(R u10 Z478 10)⟩,(R Z1735 u38 38),(R (R Z3205 u110 110) u128 128),(R (R Z4872 u8 8) u120 120)⟩,⟨(R Z852 u21 21),(R Z2194 u44 44),Z3483,Z5966⟩,⟨Z1167,(R u116 Z2570 116),Z3824,(R Z6653 u110 110)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7003 u110 110),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1526,(R u121 Z2945 121),(R Z4564 u100 100)⟩,⟨⟨Z642,(R Z7691 u110 110),Z642,Z642⟩,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u64 Z3269 64),(R Z5025 u120 120)⟩,⟨Z933,(R u108 (R Z2273 u100 100) 108),Z3578,Z6032⟩,⟨(R u88 Z1239 88),(R u116 Z2626 116),(R (R Z4036 u8 8) u120 120),Z6728⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z7090,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1545,(R u121 Z2982 121),Z4668⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z7757 u110 110),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,(R u37 Z1972 37),Z3321,(R (R Z5153 u100 100) u120 120)⟩,⟨Z1029,(R Z2353 u38 38),Z3652,Z6134⟩,⟨Z1307,(R u101 Z2732 101),Z4248,Z6796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6804,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1356 u74 74),(R u101 (R u85 Z2742 85) 101),Z4280⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z7123,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u27 Z1558 27),(R u121 (R u91 Z3029 91) 121),Z4692⟩,⟨⟨(R u10 Z689 10),(R Z7785 u110 110),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u104 (R u101 Z1987 101) 104),Z3353,(R Z5188 u120 120)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2389,Z3670,Z6150⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6875,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z1398 27),(R (R Z2803 u102 102) u120 120),Z4388⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z7165,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u88 Z1643 88),(R u121 Z3144 121),(R Z4767 u8 8)⟩,⟨Z765,Z2117,Z3415,(R (R Z5784 u100 100) u120 120)⟩,⟨(R u85 Z1129 85),(R u64 (R u16 Z2451 16) 64),Z3757,(R Z6509 u110 110)⟩⟩,⟨⟨⟨Z88,Z6954,Z88,Z88⟩,(R u85 Z1482 85),(R Z2857 u120 120),Z4520⟩,⟨⟨(R u10 Z485 10),Z7517,(R u10 Z485 10),(R u10 Z485 10)⟩,(R Z1762 u100 100),Z3211,(R (R Z4890 u8 8) u120 120)⟩,⟨Z892,Z2211,Z3510,Z5994⟩,⟨(R u88 (R u85 Z1177 85) 88),(R u116 Z2580 116),Z3858,Z6678⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7028,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1533,(R u57 Z2953 57),Z4596⟩,⟨⟨(R Z669 u69 69),(R Z7718 u110 110),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 Z1894 101),(R u64 Z3275 64),(R Z5051 u120 120)⟩,⟨(R u27 Z954 27),(R u37 Z2285 37),Z3604,Z6066⟩,⟨(R (R u88 Z1251 88) u120 120),(R u116 Z2688 116),(R Z4108 u120 120),Z6738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6839,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u27 Z1368 27),Z2764,Z4308⟩,⟨⟨Z300,(R Z7131 u110 110),Z300,Z300⟩,(R u91 Z1584 91),Z3052,(R Z4712 u120 120)⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z7835 u110 110),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,(R u101 Z1997 101),Z3375,(R (R Z5547 u100 100) u120 120)⟩,⟨Z1095,Z2404,Z3722,Z6159⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z6887,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u27 Z1403 27),Z2811,Z4416⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z7353,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R u101 (R u65 Z1692 65) 101),(R u64 Z3161 64),(R Z4800 u8 8)⟩,⟨(R u16 Z783 16),(R u10 Z2136 10),Z3443,(R Z5848 u120 120)⟩,⟨(R u88 Z1134 88),(R u121 Z2516 121),Z3813,Z6551⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6989,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1500,(R u121 Z2934 121),Z4536⟩,⟨⟨(R u16 Z570 16),Z7526,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1788,(R Z3260 u128 128),(R (R Z4900 u8 8) u120 120)⟩,⟨Z901,(R u108 Z2255 108),Z3563,(R Z6008 u110 110)⟩,⟨(R u85 Z1189 85),Z2585,Z3866,Z6715⟩⟩,⟨⟨⟨(R Z191 u100 100),Z7058,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1538,(R u121 Z2975 121),Z4620⟩,⟨⟨(R u16 Z673 16),Z7730,(R u16 Z673 16),(R u16 Z673 16)⟩,(R u101 Z1899 101),(R u64 Z3279 64),Z5065⟩,⟨(R (R Z1011 u24 24) u52 52),(R u101 Z2320 101),Z3633,Z6084⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R u116 (R Z2698 u100 100) 116) u120 120),Z4148,Z6746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6846,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1383 91),(R Z2774 u38 38),(R Z4332 u100 100)⟩,⟨⟨(R Z323 u8 8),(R Z7139 u110 110),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1591 91),Z3105,(R Z4720 u120 120)⟩,⟨(R u16 Z726 16),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),Z3382,(R Z5747 u120 120)⟩,⟨Z1115,Z2418,Z3745,Z6274⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z6895 u110 110),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u91 Z1424 91),Z2827,Z4448⟩,⟨⟨(R u65 Z450 65),Z7365,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1712,Z3178,(R (R (R Z4864 u8 8) u100 100) u120 120)⟩,⟨(R u16 (R Z801 u8 8) 16),(R (R Z2168 u74 74) u110 110),Z3470,Z5872⟩,⟨Z1138,Z2558,Z3820,Z6582⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6996,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1511,(R u121 Z2941 121),Z4552⟩,⟨⟨(R u108 Z611 108),(R Z7552 u110 110),(R u108 Z611 108),(R u108 Z611 108)⟩,(R Z1814 u100 100),(R u64 Z3266 64),(R Z4969 u100 100)⟩,⟨Z930,(R u108 Z2262 108),Z3574,Z6018⟩,⟨(R u88 Z1233 88),Z2594,(R (R Z4012 u8 8) u100 100),Z6722⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7085,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1542,(R u121 Z2979 121),Z4652⟩,⟨⟨Z680,Z7739,Z680,Z680⟩,(R u37 Z1969 37),(R u64 Z3284 64),Z5089⟩,⟨(R u88 Z1026 88),Z2348,Z3641,Z6114⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u37 Z2712 37),Z4180,Z6774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1388 91),(R Z2779 u38 38),Z4360⟩,⟨⟨(R Z349 u69 69),(R Z7158 u110 110),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1606,(R u121 Z3137 121),(R Z4736 u8 8)⟩,⟨(R u16 Z732 16),(R u57 Z2067 57),Z3388,Z5751⟩,⟨(R u88 (R u85 Z1124 85) 88),Z2435,Z3750,(R Z6378 u110 110)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6922,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1447,(R Z2853 u120 120),(R Z4500 u120 120)⟩,⟨⟨(R u10 Z480 10),Z7390,(R u10 Z480 10),(R u10 Z480 10)⟩,(R Z1737 u38 38),(R Z3206 u128 128),(R Z4874 u8 8)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2195 u44 44),Z3491,Z5973⟩,⟨Z1168,Z2573,Z3830,(R Z6654 u110 110)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7004,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1527,(R u57 Z2947 57),(R (R Z4576 u100 100) u120 120)⟩,⟨⟨Z660,Z7692,Z660,Z660⟩,(R u37 Z1879 37),(R u64 Z3271 64),Z5027⟩,⟨Z934,Z2276,Z3579,Z6038⟩,⟨(R u88 Z1241 88),Z2646,(R Z4040 u8 8),Z6729⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z7092,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1546,(R u57 (R u27 Z3003 27) 57),Z4672⟩,⟨⟨(R u16 Z685 16),Z7760,(R u16 Z685 16),(R u16 Z685 16)⟩,(R u37 Z1973 37),Z3322,(R Z5161 u120 120)⟩,⟨(R u116 Z1031 116),(R Z2354 u38 38),Z3656,(R Z6145 u110 110)⟩,⟨(R u10 Z1324 10),(R u101 Z2734 101),Z4256,Z6797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6833 u110 110),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1357 u74 74),(R u101 (R u85 Z2745 85) 101),Z4292⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z7125,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u27 Z1560 27),(R u121 (R u91 Z3038 91) 121),(R Z4696 u120 120)⟩,⟨⟨(R u10 Z690 10),Z7788,(R u10 Z690 10),(R u10 Z690 10)⟩,(R u104 (R u101 Z1988 101) 104),Z3359,(R Z5466 u100 100)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2392,Z3716,Z6152⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z6876,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u27 Z1399 27),(R (R Z2805 u102 102) u120 120),Z4400⟩,⟨⟨(R u88 Z391 88),Z7170,(R u88 Z391 88),(R u88 Z391 88)⟩,(R (R Z1655 u80 80) u128 128),(R u121 Z3150 121),(R (R Z4774 u8 8) u100 100)⟩,⟨(R Z772 u80 80),Z2122,Z3417,Z5794⟩,⟨(R u85 Z1130 85),(R u108 (R u104 Z2466 104) 108),Z3763,Z6514⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6956,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1487 85),(R u64 Z2861 64),Z4524⟩,⟨⟨(R u27 Z522 27),Z7520,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1765,(R u64 Z3219 64),(R Z4892 u8 8)⟩,⟨Z894,Z2222,Z3512,(R Z6005 u110 110)⟩,⟨(R u88 (R u85 Z1178 85) 88),(R u116 Z2581 116),Z3859,Z6680⟩⟩,⟨⟨⟨(R Z164 u8 8),Z7029,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1534,(R u57 Z2955 57),(R Z4608 u120 120)⟩,⟨⟨(R Z670 u69 69),(R Z7720 u110 110),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 Z1895 101),(R u64 Z3276 64),(R Z5052 u120 120)⟩,⟨(R u91 Z980 91),(R u37 Z2290 37),Z3613,(R Z6078 u110 110)⟩,⟨(R (R u88 Z1252 88) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120),Z4116,(R Z6742 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6842 u110 110),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1377 27),Z2766,Z4312⟩,⟨⟨Z320,Z7132,Z320,Z320⟩,(R u91 Z1585 91),(R (R Z3076 u44 44) u52 52),(R Z4713 u120 120)⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z7846,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,(R u101 Z1998 101),Z3376,(R Z5610 u100 100)⟩,⟨Z1112,Z2406,Z3724,Z6160⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6890,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1421 91),Z2813,Z4428⟩,⟨⟨Z406,Z7357,Z406,Z406⟩,(R u101 (R u65 Z1698 65) 101),(R u64 Z3172 64),(R (R Z4803 u8 8) u100 100)⟩,⟨(R u16 Z784 16),(R u10 Z2137 10),Z3446,(R Z5869 u120 120)⟩,⟨(R u88 Z1135 88),Z2541,Z3816,Z6552⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6990,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1505,(R u121 Z2935 121),(R Z4540 u120 120)⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z7528,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,Z1791,(R Z3262 u128 128),Z4908⟩,⟨Z908,(R u108 Z2256 108),Z3564,Z6010⟩,⟨(R u85 Z1190 85),Z2586,Z3868,Z6717⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z7062 u110 110),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1539,(R u121 Z2976 121),(R Z4636 u120 120)⟩,⟨⟨(R u16 Z675 16),(R Z7735 u110 110),(R u16 Z675 16),(R u16 Z675 16)⟩,(R u101 Z1901 101),(R u64 Z3280 64),Z5066⟩,⟨(R Z1013 u52 52),(R u101 Z2322 101),Z3635,Z6090⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R u116 (R Z2699 u100 100) 116) u120 120),Z4156,Z6765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6850 u110 110),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1384 91),(R Z2776 u38 38),Z4336⟩,⟨⟨(R Z324 u8 8),Z7140,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1592 91),(R u57 Z3112 57),Z4724⟩,⟨(R u16 Z728 16),(R u104 (R (R Z2059 u100 100) u102 102) 104),Z3384,(R Z5748 u120 120)⟩,⟨(R (R Z1117 u21 21) u24 24),Z2429,Z3746,Z6276⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6896,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1425 91),Z2829,(R Z4456 u120 120)⟩,⟨⟨(R u10 Z471 10),(R Z7383 u110 110),(R u10 Z471 10),(R u10 Z471 10)⟩,Z1726,Z3193,(R (R Z4866 u8 8) u100 100)⟩,⟨(R u16 (R Z803 u8 8) 16),Z2170,Z3472,Z5954⟩,⟨Z1139,Z2560,Z3822,Z6584⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6998,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1516,(R u121 Z2943 121),(R Z4556 u100 100)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z7558,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1822,(R u64 Z3267 64),(R (R Z5017 u100 100) u120 120)⟩,⟨Z931,(R u108 Z2265 108),Z3575,Z6022⟩,⟨(R u88 Z1235 88),(R u116 Z2621 116),(R Z4016 u8 8),(R Z6725 u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7086,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1543,(R u121 Z2980 121),(R Z4660 u120 120)⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z7754 u110 110),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,(R u37 Z1970 37),Z3317,Z5116⟩,⟨(R u88 Z1027 88),(R Z2350 u38 38),Z3642,Z6130⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u37 Z2714 37),Z4184,Z6776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6869 u110 110),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1393 91),Z2784,Z4364⟩,⟨⟨(R Z350 u69 69),(R Z7160 u110 110),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u64 (R u16 Z1622 16) 64),(R u121 Z3138 121),(R Z4749 u8 8)⟩,⟨(R u16 Z733 16),(R u121 Z2093 121),Z3390,Z5752⟩,⟨(R u88 (R u85 Z1125 85) 88),(R u64 Z2438 64),Z3752,Z6382⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6926 u110 110),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1469 u21 21),(R Z2854 u120 120),Z4508⟩,⟨⟨(R u10 Z481 10),Z7512,(R u10 Z481 10),(R u10 Z481 10)⟩,(R (R Z1759 u100 100) u102 102),(R (R Z3207 u110 110) u128 128),(R Z4875 u8 8)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 Z2198 108),Z3495,Z5974⟩,⟨(R (R Z1169 u21 21) u24 24),Z2577,Z3835,(R Z6656 u110 110)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7022 u110 110),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1529,(R u57 Z2949 57),(R Z4580 u100 100)⟩,⟨⟨(R Z665 u69 69),(R Z7699 u110 110),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 Z1881 37),(R u64 Z3272 64),Z5033⟩,⟨Z935,(R u37 Z2278 37),Z3589,Z6040⟩,⟨(R u88 Z1244 88),(R u116 Z2675 116),Z4052,Z6732⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z7093,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1549,(R u57 (R u27 Z3012 27) 57),(R Z4680 u120 120)⟩,⟨⟨(R u16 Z686 16),Z7761,(R u16 Z686 16),(R u16 Z686 16)⟩,(R u37 Z1974 37),Z3341,Z5165⟩,⟨(R u116 (R u88 Z1033 88) 116),(R Z2355 u38 38),Z3661,(R Z6146 u110 110)⟩,⟨Z1329,(R u101 (R u85 Z2736 85) 101),Z4264,(R Z6800 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16278 ok16278)
