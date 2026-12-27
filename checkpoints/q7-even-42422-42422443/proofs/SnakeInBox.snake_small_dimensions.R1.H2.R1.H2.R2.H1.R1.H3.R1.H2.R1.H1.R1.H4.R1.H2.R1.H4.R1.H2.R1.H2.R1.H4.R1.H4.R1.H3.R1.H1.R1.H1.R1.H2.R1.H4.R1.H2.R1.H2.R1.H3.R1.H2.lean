import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s24059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456924848174) (lf 57349) (lf 57349)) (node (lf 7181131821) (lf 98418102403120) (lf 7181131821) (lf 7181131821)) (lf 1794187) (lf 70926889492541)) (node (node (lf 1155085) (lf 774706006990356510) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 1152996279988125704) (lf 106114751783081) (lf 106114751783081)) (lf 136354475966616) (lf 141304224555201)) (node (node (lf 1253527) (lf 136350717411356) (lf 1253527) (lf 1253527)) (node (lf 94905178124558541550665754) (lf 108857020432398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15772459235) (lf 3547567)) (node (node (lf 6510092319) (lf 9298023806540972556346) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 1153018270220582960) (lf 12819226783) (lf 12819226783)) (lf 909361) (lf 117657408987222))) (node (node (node (lf 1204359) (lf 136352327884864) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 16576544836) (lf 7315234829) (lf 7315234829)) (lf 14966972615) (lf 141304224653533)) (node (node (lf 1216014783430770703) (lf 16644374672) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466515) (lf 9445471633052583362572) (lf 1466515) (lf 1466515)) (lf 9224371956933029675162) (lf 3260685)) (node (node (lf 102815008776339) (lf 8265105201110486532124) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504349) (lf 846761396904886298) (lf 33539064504349) (lf 33539064504349)) (lf 1108012517094375590) (lf 3539287)) (node (node (lf 1315079681447600162) (lf 1144050659827368032) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 869299194305118384) (lf 1062952873400762428) (lf 869299194305118384) (lf 869299194305118384)) (lf 2007251) (lf 136349643530264))) (node (node (node (lf 9463472261) (lf 136354475827296) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 999920075568562268) (lf 103915460010125) (lf 103915460010125)) (lf 16443482325) (lf 115457138711704186634616894)) (node (node (lf 14161207443) (lf 1008908580776837178) (lf 14161207443) (lf 14161207443)) (node (lf 1564857) (lf 990868890010025996) (lf 1564857) (lf 1564857)) (lf 1826911) (lf 3178785)) (node (node (lf 51131384569869) (lf 9371954882630858309662) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 8191345245313766752282) (lf 139101174472891) (lf 139101174472891)) (lf 8389500973) (lf 3285391)) (node (node (lf 125906229436549) (lf 806234502648332300) (lf 125906229436549) (lf 125906229436549)) (node (lf 963883583311200390) (lf 130849266335812) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712114357) (lf 837756401438113822))) (node (node (node (lf 891803995751907463) (lf 139654621323390) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 131403519221927) (lf 8117360100739585015816) (lf 131403519221927) (lf 131403519221927)) (lf 9076798001593970114710) (lf 70927023841345)) (node (node (lf 954862087519273092) (lf 138553767100540) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3825639449) (lf 891797393312530446) (lf 3825639449) (lf 3825639449)) (lf 9371954918370892693662) (lf 3211569)) (node (node (lf 6375596059) (lf 6862999537914772619308) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401697948) (lf 999889283538616356) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8523735087) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 16576544782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745539) (lf 1062970465587003472) (lf 745539) (lf 745539)) (lf 1153058410315284664) (lf 123156577738848)))) (node (node (node (node (lf 286727) (lf 125356406300724) (lf 286727) (lf 286727)) (node (lf 1342130966965354530) (lf 1153018270220443696) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 14832738445) (lf 114852675792889672658288700)) (node (node (lf 1206988891270258692) (lf 963857191340261406) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 97318390276241) (lf 6493947545257412608012) (lf 97318390276241) (lf 97318390276241)) (lf 6376087579) (lf 9482770506747171569856)) (node (node (lf 12416393353) (lf 7084324429206577840156) (lf 12416393353) (lf 12416393353)) (node (lf 138001528610971) (lf 129749620490254) (lf 138001528610971) (lf 138001528610971)) (lf 8634112179769926238370) (lf 3342661)) (node (node (lf 1297071879068287000) (lf 9298167925027583557696) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1581121) (lf 990888681219424304) (lf 1581121) (lf 1581121)) (lf 892977) (lf 15302418576))) (node (node (node (lf 1335435) (lf 1008922874092453972) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 129754385449028) (lf 33538393350157) (lf 33538393350157)) (lf 5839167571) (lf 139104664527037)) (node (node (lf 9731932296) (lf 864785696119324716) (lf 9731932296) (lf 9731932296)) (node (lf 11363716799950764785700) (lf 8117360102938608271372) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 68725987057693) (lf 3211535)) (node (node (lf 8043618171440365453450) (lf 9371954881531346681884) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 8781496940485470027802) (lf 68723570860061) (lf 68723570860061)) (lf 7449976939) (lf 3342685)) (node (node (lf 1315079681447600132) (lf 98415417606152) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1153027620231119024) (lf 999902477678149692) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2056419) (lf 774704907143184412))) (node (node (node (lf 11074117765) (lf 15436906691) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 630578719991365640) (lf 846773498580074636) (lf 846773498580074636)) (lf 1761367) (lf 141304358887647)) (node (node (lf 12147990675) (lf 136352327925824) (lf 12147990675) (lf 12147990675)) (node (lf 1564851) (lf 1152998479011282956) (lf 1564851) (lf 1564851)) (lf 69825364418591) (lf 3326241)) (node (node (lf 103914386186381) (lf 1135002774884286510) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 8117360116132747804708) (lf 106115557138605) (lf 106115557138605)) (lf 139104127590573) (lf 3539315)) (node (node (lf 8412526037914533249156) (lf 98415686582284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436399685) (lf 1153042459476590660) (lf 5436399685) (lf 5436399685)) (lf 16443547861) (lf 963877533244899358))) (node (node (node (lf 92918464454791) (lf 774704907478728732) (lf 92918464454791) (lf 92918464454791)) (node (lf 130853696299174) (lf 74772159954952) (lf 130853696299174) (lf 130853696299174)) (lf 16711950551) (lf 8658067553)) (node (node (lf 10671562903) (lf 6346391615862070296604) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 96761587040270) (lf 12416622745) (lf 12416622745)) (lf 6510338141) (lf 3506485)) (node (node (lf 122608365592731) (lf 9297996777246626889772) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 8707854084876131860516) (lf 4362592303) (lf 4362592303)) (lf 1144045712696983758) (lf 86871083409438)) (node (node (lf 101716705222821) (lf 806234503587856410) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695949) (lf 1071978764487606352) (lf 1695949) (lf 1695949)) (lf 17114833147) (lf 16644374667)))) (node (node (node (node (lf 548899) (lf 1008908580441292858) (lf 548899) (lf 548899)) (node (lf 4094042157) (lf 103366106153020) (lf 4094042157) (lf 4094042157)) (lf 6376005711) (lf 141304224768221)) (node (node (lf 6346382602072256233604) (lf 1134993977180651550) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 797232803100295312) (lf 8117261023746805940236) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832853203) (lf 3195139)) (node (node (lf 50031738724379) (lf 7084333436405832597532) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 738675006653104154) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 129757741858980) (lf 3260747)) (node (node (lf 303139) (lf 1144050657679884352) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 1153018270220681264) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1056849) (lf 16644595856))) (node (node (node (lf 1597603) (lf 1008923973604081750) (lf 1597603) (lf 1597603)) (node (lf 59926403915789) (lf 120958292295760) (lf 59926403915789) (lf 59926403915789)) (lf 14698569875) (lf 9445872513900345000124)) (node (node (lf 96766755176584) (lf 1135001673762045996) (lf 96766755176584) (lf 96766755176584)) (node (lf 16443187381) (lf 846753700323491852) (lf 16443187381) (lf 16443187381)) (lf 139103322218709) (lf 3326223)) (node (node (lf 4093878299) (lf 6420241643651337650206) (lf 4093878299) (lf 4093878299)) (node (lf 35738221912093) (lf 1062934181703090202) (lf 35738221912093) (lf 35738221912093)) (lf 876643) (lf 3318163)) (node (node (lf 99517413499043) (lf 98415418048520) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630403) (lf 9445795918614033694780) (lf 1630403) (lf 1630403)) (lf 1728691) (lf 954848892238331932))) (node (node (node (lf 1543626759) (lf 138553767518332) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 693629114774667272) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14430134471) (lf 140204578824383)) (node (node (lf 12147957893) (lf 1135023663994601556) (lf 12147957893) (lf 12147957893)) (node (lf 1564823) (lf 999876089399083020) (lf 1564823) (lf 1564823)) (lf 123710025162911) (lf 3309861)) (node (node (lf 14832345229) (lf 136353670299732) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472877) (lf 891802890871013412) (lf 139101174472877) (lf 139101174472877)) (lf 1135037413930598572) (lf 3219847)) (node (node (lf 11745435815) (lf 98416625664014) (lf 11745435815) (lf 11745435815)) (node (lf 5436399625) (lf 1153051255569743940) (lf 5436399625) (lf 5436399625)) (lf 974935) (lf 136350046183454))) (node (node (node (lf 6198790635083801870468) (lf 864776900026302492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1450033) (lf 1152996279988027400) (lf 1450033) (lf 1450033)) (lf 15101239449) (lf 141304359002361)) (node (node (lf 14429642899) (lf 8264852999531353325596) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 103358656905230) (lf 16711688377) (lf 16711688377)) (lf 8657838173) (lf 3359035)) (node (node (lf 122058542669978) (lf 9371954890327439704108) (lf 122058542669978) (lf 122058542669978)) (node (lf 8523341871) (lf 8707709976285125509168) (lf 8523341871) (lf 8523341871)) (lf 1144045712428351662) (lf 94567664803884)) (node (node (lf 6789194545579406164104) (lf 98416626106394) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679499) (lf 1153052355081388112) (lf 1679499) (lf 1679499)) (lf 17114816747) (lf 139651064332414)))) (node (node (node (node (lf 1204357) (lf 1135014320964337722) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 1062952878165819452) (lf 3020201997) (lf 3020201997)) (lf 5302181903) (lf 139105067049149)) (node (node (lf 7527046286980775231620) (lf 102265856852026) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 483379) (lf 6936714439023520940044) (lf 483379) (lf 483379)) (lf 16846151899) (lf 3227913)) (node (node (lf 10404369013426366930962) (lf 8264979100320919928860) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026797) (lf 792718202181648410) (lf 35738222026797) (lf 35738222026797)) (lf 131407143526599) (lf 3490133)) (node (node (lf 15235063971) (lf 1144050659022061652) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 891816085010546748) (lf 106115557171377) (lf 106115557171377)) (lf 1007699) (lf 711652313336627224))) (node (node (node (lf 4630585349) (lf 1144031966183538774) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 130853897093200) (lf 130304007577765) (lf 130304007577765)) (lf 1531287651155091538) (lf 2089087)) (node (node (lf 1237139) (lf 864790094165835828) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424759972) (lf 8781496932788888633356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9298167940976811344028) (lf 3244315)) (node (node (lf 51131384569883) (lf 1026915283644022814) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 999883785980477466) (lf 68723570745373) (lf 68723570745373)) (lf 16040943843) (lf 3195245)) (node (node (lf 125906229469349) (lf 990890333439754248) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1153030364848504900) (lf 1630279) (lf 1630279)) (lf 7852433461) (lf 1134992877333479452))) (node (node (node (lf 11208302727) (lf 16644882627) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 738665111048454152) (lf 61026184060943) (lf 61026184060943)) (lf 14430036119) (lf 9445881521099733975230)) (node (node (lf 954848893111255172) (lf 136354475409504) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 2023575) (lf 8191345237617185357836) (lf 2023575) (lf 2023575)) (lf 9371954918371161194702) (lf 3260715)) (node (node (lf 1302559) (lf 138553901514876) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 1062939679261229092) (lf 139100905971869) (lf 139100905971869)) (lf 1135037413527748780) (lf 3539325)) (node (node (lf 15503515811) (lf 135802974158862) (lf 15503515811) (lf 15503515811)) (node (lf 565257) (lf 1071965570347958342) (lf 565257) (lf 565257)) (lf 2023639) (lf 1144021518340046878))) (node (node (node (lf 756688309946753158) (lf 125354795728924) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4362477613) (lf 990866690986868744) (lf 4362477613) (lf 4362477613)) (lf 123159665344664) (lf 141304358969537)) (node (node (lf 7895918115861830975622) (lf 783718704608559132) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 120952453627918) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 17248821471) (lf 3309885)) (node (node (lf 4362330141) (lf 1135033561612517422) (lf 4362330141) (lf 4362330141)) (node (lf 17114341567) (lf 990888681219326000) (lf 17114341567) (lf 17114341567)) (lf 7449976913) (lf 98965711314996)) (node (node (lf 828759099802173576) (lf 98417297096740) (lf 828759099802173576) (lf 828759099802173576)) (lf 1695883) (lf 16846119099) (lf 136352529481772))))) (node (node (node (node (node (lf 155653) (lf 136352529498158) (lf 155653) (lf 155653)) (node (lf 1342104577880981538) (lf 891811144321777712) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1925259) (lf 70926889361469)) (node (node (lf 147336437276676) (lf 783713206245113886) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318524493969) (lf 8191345235418162102280) (lf 97318524493969) (lf 97318524493969)) (lf 1794139) (lf 141303956119745)) (node (node (lf 12416393353) (lf 1134999475544096796) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 999907975236206606) (lf 105016045559963) (lf 105016045559963)) (lf 15772475619) (lf 3195205)) (node (node (lf 6509797401) (lf 1035951072080560186) (lf 6509797401) (lf 6509797401)) (node (lf 17114325167) (lf 891809488611885104) (lf 17114325167) (lf 17114325167)) (lf 8657952817) (lf 123154967126112))) (node (node (node (lf 1335431) (lf 136352529645632) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 120958292295748) (lf 33538393350181) (lf 33538393350181)) (lf 16040714439) (lf 141304224653501)) (node (node (lf 9961593105864873598982) (lf 783720902826508332) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482805) (lf 792710504794947596) (lf 1482805) (lf 1482805)) (lf 1810525) (lf 3293453)) (node (node (lf 120409073901723) (lf 9371909845535072895004) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 846761397710192666) (lf 68723570860085) (lf 68723570860085)) (lf 1108016365720617126) (lf 3178845)) (node (node (lf 1315075282931302404) (lf 16644882660) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 9445602264933595545776) (lf 1153024867290349628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2007219) (lf 136352529317912))) (node (node (node (lf 1122437) (lf 1135030260728823904) (lf 1122437) (lf 1122437)) (node (lf 130304812884133) (lf 1153057309057876060) (lf 130304812884133) (lf 130304812884133)) (lf 1810645) (lf 115457138711701987074490430)) (node (node (lf 14161240211) (lf 136351925272634) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 999876089398984716) (lf 1515687) (lf 1515687)) (lf 69825498701911) (lf 3211553)) (node (node (lf 10537361549) (lf 1135032461027147806) (lf 10537361549) (lf 10537361549)) (node (lf 103916399665325) (lf 8707854079378573721626) (lf 103916399665325) (lf 103916399665325)) (lf 1639378441399517228) (lf 3309935)) (node (node (lf 6641602578041397330052) (lf 846775145632071692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035941177349128326) (lf 140746078945348) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980549861) (lf 837756396606275614))) (node (node (node (lf 1122313) (lf 1144052856904466556) (lf 1122313) (lf 1122313)) (node (lf 131404458762415) (lf 846751501300236296) (lf 131404458762415) (lf 131404458762415)) (lf 15101255893) (lf 8658083937)) (node (node (lf 5838675991) (lf 138553901318268) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 84667764260878) (lf 4362543129) (lf 4362543129)) (lf 9371950412022486253726) (lf 3244337)) (node (node (lf 6375596047) (lf 7084360466799689891884) (lf 6375596047) (lf 6375596047)) (node (lf 9298010295745849426076) (lf 1062939679261327396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13503584176538449985582) (lf 83572548526104)) (node (node (lf 97318121824421) (lf 120958292295694) (lf 97318121824421) (lf 97318121824421)) (node (lf 876611) (lf 1071977664975962192) (lf 876611) (lf 876611)) (lf 8523849851) (lf 15302197387)))) (node (node (node (node (lf 548871) (lf 136352529547316) (lf 548871) (lf 548871)) (node (lf 1342130966965370914) (lf 1153018270221000752) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 15906480269) (lf 114852675792889672121417788)) (node (node (lf 95118293082253) (lf 1008893187614048286) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 6936669403027247153164) (lf 106114751766673) (lf 106114751766673)) (lf 6107586587) (lf 1157564759124213952)) (node (node (lf 1269787) (lf 1026915283509805084) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 130849266335758) (lf 855787295844221082) (lf 855787295844221082)) (lf 130307497681061) (lf 3162439)) (node (node (lf 1297089471254331416) (lf 9371954901322555981888) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362575921) (lf 999895880608383024) (lf 4362575921) (lf 4362575921)) (lf 8657936465) (lf 15436218507))) (node (node (node (lf 1597579) (lf 125358553784404) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 108863664291910) (lf 59926672416781) (lf 59926672416781)) (lf 14698586323) (lf 139104664395965)) (node (node (lf 96766755176584) (lf 1008900884195442732) (lf 96766755176584) (lf 96766755176584)) (node (lf 103916265447589) (lf 8707655913298387664908) (lf 103916265447589) (lf 103916265447589)) (lf 68725718556701) (lf 3244303)) (node (node (lf 8043618172539877081226) (lf 1135032460892930076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977645) (lf 84667764604954) (lf 35738221977645) (lf 35738221977645)) (lf 7315742819) (lf 3162463)) (node (node (lf 95119098552483) (lf 806229004821676040) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620096901296) (lf 1062952873400860732) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 2056371) (lf 837755301926486044))) (node (node (node (lf 1351813) (lf 16644866187) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025444) (lf 74772159512584) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 12618104422856248672278) (lf 141304358887615)) (node (node (lf 14295474323) (lf 1135012668878323776) (lf 14295474323) (lf 14295474323)) (node (lf 1466535) (lf 891789697402585100) (lf 1466535) (lf 1466535)) (lf 105784551419033653416149022) (lf 3178789)) (node (node (lf 121506572230797) (lf 954865386858905658) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 846766894463025188) (lf 106115557138589) (lf 106115557138589)) (lf 130307497500845) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 135799081926668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581701) (lf 1062971565098647620) (lf 581701) (lf 581701)) (lf 16443547829) (lf 1008893187278503966))) (node (node (node (lf 92919001325703) (lf 783712106733486108) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635831471) (lf 999873890375729160) (lf 130854635831471) (lf 130854635831471)) (lf 15101255833) (lf 8658067521)) (node (node (lf 10268893319) (lf 6420178592157042720796) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 96762392346638) (lf 16711622837) (lf 16711622837)) (lf 6510338129) (lf 3522869)) (node (node (lf 104464276209814) (lf 9298023798844391161900) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592287) (lf 9445795905419894161444) (lf 4362592287) (lf 4362592287)) (lf 1144045712696983726) (lf 86871082819614)) (node (node (lf 97318121808009) (lf 846775146571595802) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679555) (lf 1153043558988234832) (lf 1679555) (lf 1679555)) (lf 16980599019) (lf 16644595880)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356808953914) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288702989) (lf 103362079621180) (lf 3288702989) (lf 3288702989)) (lf 5436465167) (lf 141304224768189)) (node (node (lf 7526974222789667537028) (lf 1144001176435408926) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 8191048000041778364428) (lf 864788446912544912) (lf 864788446912544912)) (lf 16846135515) (lf 3318163)) (node (node (lf 10404224882845128286226) (lf 6862999529118679597084) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 8117306067439661121562) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 134155788370084) (lf 3293515)) (node (node (lf 319523) (lf 1026943874570649684) (lf 319523) (lf 319523)) (node (lf 106115691421873) (lf 8707854091473201627184) (lf 106115691421873) (lf 106115691421873)) (lf 1056817) (lf 138548129915004))) (node (node (node (lf 7158066364012550996100) (lf 1008923977362178134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 135804450734160) (lf 59927477723149) (lf 59927477723149)) (lf 8043744303020015894674) (lf 9445872513899808129212)) (node (node (lf 1204243) (lf 864786795630952494) (lf 1204243) (lf 1204243)) (node (lf 12685058213) (lf 7305757406889440149516) (lf 12685058213) (lf 12685058213)) (lf 139103322218653) (lf 3375385)) (node (node (lf 6241361947) (lf 6862963501421172195358) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311917) (lf 1153006175592677402) (lf 68723839311917) (lf 68723839311917)) (lf 16040960235) (lf 3342687)) (node (node (lf 125906229436579) (lf 891811141637423112) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 108857020432452) (lf 1728707) (lf 1728707)) (lf 9224480056518695862450) (lf 125354795687964))) (node (node (node (lf 2617368583) (lf 139653278687358) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 6493992579054663139336) (lf 1433647) (lf 1433647)) (lf 14430134423) (lf 140203773386943)) (node (node (lf 14295670937) (lf 1008923973939626070) (lf 14295670937) (lf 14295670937)) (node (lf 2023615) (lf 1062926485121794060) (lf 2023615) (lf 2023615)) (lf 123710025097375) (lf 3162411)) (node (node (lf 14832607389) (lf 15436906664) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 90165322743844) (lf 139101174472861) (lf 139101174472861)) (lf 1067481769849749676) (lf 3375485)) (node (node (lf 11342766215) (lf 98417296834574) (lf 11342766215) (lf 11342766215)) (node (lf 581641) (lf 990900775847329862) (lf 581641) (lf 581641)) (lf 2040055) (lf 136352529367070))) (node (node (node (lf 684626317392527492) (lf 954848892573876252) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737416622125) (lf 891787498379329544) (lf 35737416622125) (lf 35737416622125)) (lf 16711852185) (lf 141304359002337)) (node (node (lf 10671546503) (lf 1026907586928295964) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 103359462211598) (lf 12416524441) (lf 12416524441)) (lf 8657838161) (lf 3391803)) (node (node (lf 122058542669974) (lf 1135032461966671916) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575611) (lf 9445579739234849751088) (lf 12953575611) (lf 12953575611)) (lf 9372022478413690945710) (lf 107213927612460)) (node (node (lf 828759099802173604) (lf 990890334647713818) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695939) (lf 9445732885811436437596) (lf 1695939) (lf 1695939)) (lf 17114816731) (lf 837764098019508268)))) (node (node (node (node (lf 1335429) (lf 1008911878976176192) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 108863664209988) (lf 7315234853) (lf 7315234853)) (lf 7449862223) (lf 141304224719085)) (node (node (lf 1215997190170861574) (lf 105564391735360) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482931) (lf 738667309266403340) (lf 1482931) (lf 1482931)) (lf 14967070875) (lf 3178765)) (node (node (lf 10404369013426501148690) (lf 1116994972638724124) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026781) (lf 8117360110635189665818) (lf 35738222026781) (lf 35738222026781)) (lf 131407143297191) (lf 3359063)) (node (node (lf 1017911383462019235) (lf 1135032465456332896) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197728441) (lf 103359462277180) (lf 141300197728441) (lf 141300197728441)) (lf 111830139851395718072385586) (lf 864774700667502616))) (node (node (node (lf 2483134469) (lf 125359359090784) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 135805658841168) (lf 103915728511117) (lf 103915728511117)) (lf 14832804051) (lf 70927023726687)) (node (node (lf 1269907) (lf 1008905282241953844) (lf 1269907) (lf 1269907)) (node (lf 466967) (lf 9445579719443640451084) (lf 466967) (lf 466967)) (lf 9298167940976811278492) (lf 3277083)) (node (node (lf 4093878285) (lf 9371720695450234617886) (lf 4093878285) (lf 4093878285)) (node (lf 95509714830349899919622172) (lf 1062934181703188506) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16846282987) (lf 3309933)) (node (node (lf 125905424130181) (lf 999897532694511624) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512300269574) (lf 120952453726276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980582645) (lf 774706006654812190))) (node (node (node (lf 13355786375) (lf 139653413363838) (lf 13355786375) (lf 13355786375)) (node (lf 3154436111) (lf 8191093033839028895752) (lf 3154436111) (lf 3154436111)) (lf 122609976631495) (lf 2105473)) (node (node (lf 954862087519273106) (lf 1135030261064368224) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9076653869361316282518) (lf 9445795892225754628108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8265145767599913156766) (lf 3309867)) (node (node (lf 2080595991) (lf 138555109474428) (lf 2080595991) (lf 2080595991)) (node (lf 139100905906333) (lf 1071946878650187812) (lf 139100905906333) (lf 139100905906333)) (lf 1957999) (lf 3359103)) (node (node (lf 11745419399) (lf 5369126926) (lf 11745419399) (lf 11745419399)) (node (lf 663561) (lf 1153030364848586822) (lf 663561) (lf 663561)) (lf 17249018101) (lf 94569275416620))) (node (node (node (lf 756688309946753156) (lf 136349912006684) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1369129474381430828) (lf 999873890375827464) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1117015867253227672) (lf 141304358772929)) (node (node (lf 1253401) (lf 837761900137103388) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 122052099473422) (lf 1531963) (lf 1531963)) (lf 17248821469) (lf 3350935)) (node (node (lf 6509813789) (lf 7084387492795500675124) (lf 6509813789) (lf 6509813789)) (node (lf 12819325103) (lf 999895880608284720) (lf 12819325103) (lf 12819325103)) (lf 7449976881) (lf 102264246198330)) (node (node (lf 828759099802157192) (lf 98417297195044) (lf 828759099802157192) (lf 828759099802157192)) (lf 1794243) (lf 9372081034554964132026) (lf 1135014320024813612))))) (node (node (node (node (node (lf 286725) (lf 878304193998700596) (lf 286725) (lf 286725)) (node (lf 1342130966160048162) (lf 1112497971423395888) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 8634058124478226382986) (lf 68727329366077)) (node (node (lf 147337511018500) (lf 810734804009386014) (lf 147337511018500) (lf 147337511018500)) (node (lf 106114751783057) (lf 76970377461772) (lf 106114751783057) (lf 106114751783057)) (lf 6376104027) (lf 1157564759124410592)) (node (node (lf 1253513) (lf 6641602571436743295004) (lf 1253513) (lf 1253513)) (node (lf 138001528627387) (lf 120952453726222) (lf 138001528627387) (lf 138001528627387)) (lf 15504007331) (lf 3227973)) (node (node (lf 6510092317) (lf 1135043458022473786) (lf 6510092317) (lf 6510092317)) (node (lf 17114325151) (lf 8117459201921619902512) (lf 17114325151) (lf 17114325151)) (lf 1056877) (lf 123158389719136))) (node (node (node (lf 1597575) (lf 1135012668542779456) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 135804450734148) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 141304224522429)) (node (node (lf 97316510998665) (lf 810742500590780460) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593337380) (lf 7305703363693911605260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 68725987057749) (lf 3326221)) (node (node (lf 6862900449933387776138) (lf 1026943870812553244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 8117414153830718210074) (lf 33539064438813) (lf 33539064438813)) (lf 9076870067985174806694) (lf 3195229)) (node (node (lf 1315079680977813508) (lf 1144052860461236348) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1153027620231151800) (lf 891816085681651772) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2056439) (lf 92369446854684))) (node (node (node (lf 11074084997) (lf 1144037459983581280) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1062971569863491678) (lf 130303739076749) (lf 130303739076749)) (lf 2007253) (lf 141304358985967)) (node (node (lf 10537345171) (lf 1135009370343440442) (lf 10537345171) (lf 10537345171)) (node (lf 1515671) (lf 1062926485121695756) (lf 1515671) (lf 1515671)) (lf 53332690001951) (lf 3277089)) (node (node (lf 12684861595) (lf 125355869667372) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 792723698934480932) (lf 139100906021045) (lf 139100906021045)) (lf 139104127639781) (lf 3359091)) (node (node (lf 8412526040113757855906) (lf 98415686483980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 999920069864292420) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549845) (lf 864777999202385950))) (node (node (node (lf 1188963496369373188) (lf 711654512695427100) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 104465417232550) (lf 846751502105542664) (lf 104465417232550) (lf 104465417232550)) (lf 16711868629) (lf 8658083905)) (node (node (lf 5838725143) (lf 138555109277820) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 90164517175310) (lf 12953526453) (lf 12953526453)) (lf 1843297) (lf 3309873)) (node (node (lf 52228882915343) (lf 9297969755648862617644) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 1071946878650286116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 140203773485287) (lf 85771571781660)) (node (node (lf 92919941079177) (lf 122057803939854) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 1153042459476590672) (lf 876635) (lf 876635)) (lf 8523833403) (lf 15302418600)))) (node (node (node (node (lf 286739) (lf 864793392365174842) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 891816092325429308) (lf 1417261) (lf 1417261)) (lf 129757137707148) (lf 114852675792886373586534460)) (node (node (lf 112710479126669) (lf 125354929946654) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751733905) (lf 693631312992616460) (lf 106114751733905) (lf 106114751733905)) (lf 8255135771) (lf 1157564758855778496)) (node (node (lf 32437673631771) (lf 1035922482764546076) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 140746078945294) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 134706081079461) (lf 3162443)) (node (node (lf 1297089473536049180) (lf 1135032463308849216) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8657575997) (lf 1062946276331094064) (lf 8657575997) (lf 8657575997)) (lf 8657936433) (lf 15436636304))) (node (node (node (lf 1335443) (lf 136353670520916) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 135802974240838) (lf 33538124849165) (lf 33538124849165)) (lf 14698602707) (lf 139104127525053)) (node (node (lf 11812348044) (lf 125355869470764) (lf 11812348044) (lf 11812348044)) (node (lf 12685090997) (lf 8781442889593360089100) (lf 12685090997) (lf 12685090997)) (lf 12839366271999406669852) (lf 3260687)) (node (node (lf 1286173) (lf 136354878160924) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 990876586591420442) (lf 35738221977629) (lf 35738221977629)) (lf 893035) (lf 3211615)) (node (node (lf 99517145063587) (lf 806241099449761800) (lf 99517145063587) (lf 99517145063587)) (node (lf 565315) (lf 1071960072789819452) (lf 565315) (lf 565315)) (lf 1859795) (lf 864776899690758172))) (node (node (node (lf 1105927) (lf 16644866243) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 6051225685288554807304) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12618104419007622332438) (lf 141304358756543)) (node (node (lf 10537345157) (lf 1008922874427998292) (lf 10537345157) (lf 10537345157)) (node (lf 1466519) (lf 8781541968785162420236) (lf 1466519) (lf 1466519)) (lf 105785658228184424664121374) (lf 3195173)) (node (node (lf 121508719730843) (lf 136351925469242) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 846766895268331556) (lf 139101174472885) (lf 139101174472885)) (lf 139104127393965) (lf 3449251)) (node (node (lf 8412526040113757855876) (lf 990890333708189708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294601) (lf 1153043558988234820) (lf 4765294601) (lf 4765294601)) (lf 16443416757) (lf 1008913529518686238))) (node (node (node (lf 92919001325701) (lf 810733704497758236) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731410598) (lf 1062924286098440200) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16711868569) (lf 70926889394241)) (node (node (lf 14429659287) (lf 6862900449926877265948) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 999895880608120846) (lf 12953526441) (lf 12953526441)) (lf 8657838175) (lf 3424567)) (node (node (lf 122056462254230) (lf 8265105209906579554348) (lf 122056462254230) (lf 122056462254230)) (node (lf 8523358271) (lf 846773491532791856) (lf 8523358271) (lf 8523358271)) (lf 1076488969238724782) (lf 107212988088350)) (node (node (lf 101716168319113) (lf 98416626008090) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794253) (lf 1071986461069115472) (lf 1794253) (lf 1794253)) (lf 16980599003) (lf 138549740527740)))) (node (node (node (node (lf 1106053) (lf 125357413318714) (lf 1106053) (lf 1106053)) (node (lf 7315267629) (lf 135802303152188) (lf 7315267629) (lf 7315267629)) (lf 6375989319) (lf 139105067180253)) (node (node (lf 7527046280383705464964) (lf 94569275457580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446778294416) (lf 8707556834106585333772) (lf 864788446778294416) (lf 864788446778294416)) (lf 14832853147) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 7084360458003596869660) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1548349) (lf 792718201376342042) (lf 1548349) (lf 1548349)) (lf 1099008066820260004) (lf 3342667)) (node (node (lf 811043) (lf 1135032464651026516) (lf 811043) (lf 811043)) (node (lf 141300197744829) (lf 9445723854422925869104) (lf 141300197744829) (lf 141300197744829)) (lf 663601) (lf 139647641542782))) (node (node (node (lf 872488965) (lf 125358688002134) (lf 872488965) (lf 872488965)) (node (lf 103915728511141) (lf 122057803939920) (lf 103915728511141) (lf 103915728511141)) (lf 1744981) (lf 9335178535360133824700)) (node (node (lf 1812127763) (lf 1135002773273673774) (lf 1812127763) (lf 1812127763)) (node (lf 16443220149) (lf 846753701128798220) (lf 16443220149) (lf 16443220149)) (lf 9298167940976811344076) (lf 3162395)) (node (node (lf 33537051025421) (lf 7895981169550786134046) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 891797393983979546) (lf 33538661785629) (lf 33538661785629)) (lf 15906726115) (lf 3514795)) (node (node (lf 99517413531813) (lf 98415418146824) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 1062958370958917700) (lf 1859779) (lf 1859779)) (lf 8389566549) (lf 125357413072924))) (node (node (node (lf 4764852231) (lf 139653279146110) (lf 4764852231) (lf 4764852231)) (node (lf 3288719375) (lf 6936714436824497684488) (lf 3288719375) (lf 3288719375)) (lf 14967038151) (lf 9445881521099734106334)) (node (node (lf 14295670941) (lf 1144031962760986710) (lf 14295670941) (lf 14295670941)) (node (lf 1368215) (lf 1071933684510752780) (lf 1368215) (lf 1368215)) (lf 140202833862815) (lf 3195179)) (node (node (lf 121508719730829) (lf 16644866216) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 990882084149559332) (lf 103915996946589) (lf 103915996946589)) (lf 1135037413930401964) (lf 3391869)) (node (node (lf 15503532199) (lf 12013043726) (lf 15503532199) (lf 15503532199)) (node (lf 663621) (lf 999907975236288582) (lf 663621) (lf 663621)) (lf 2089207) (lf 1134993976845107230))) (node (node (node (lf 756683911430455428) (lf 963856091828633628) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719405) (lf 8191246156226359771144) (lf 3288719405) (lf 3288719405)) (lf 16711950489) (lf 141304359002305)) (node (node (lf 14429708439) (lf 9371657643955939688476) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 999902477677985806) (lf 16711622825) (lf 16711622825)) (lf 15101321437) (lf 3522875)) (node (node (lf 999903581552459926) (lf 1117009267498057774) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 891809487940780080) (lf 12953575599) (lf 12953575599)) (lf 909421) (lf 95667176431662)) (node (node (lf 792726454291169416) (lf 1062947928685772826) (lf 792726454291169416) (lf 792726454291169416)) (lf 1794255) (lf 17114816699) (lf 125355869429804)))) (node (node (node (node (lf 1597573) (lf 125357211607104) (lf 1597573) (lf 1597573)) (node (lf 4094009357) (lf 135802974158916) (lf 4094009357) (lf 4094009357)) (lf 6375989263) (lf 141304224719069)) (node (node (lf 1216014782356905990) (lf 123156577779808) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1532083) (lf 738667310071709708) (lf 1532083) (lf 1532083)) (lf 14698569883) (lf 3195149)) (node (node (lf 102815008792731) (lf 9298023790048298139676) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 8191147086930162090010) (lf 68723839311931) (lf 68723839311931)) (lf 1108016365720846534) (lf 3408215)) (node (node (lf 1351717) (lf 1135033564967960672) (lf 1351717) (lf 1351717)) (node (lf 141300197728433) (lf 990895278289092668) (lf 141300197728433) (lf 141300197728433)) (lf 2056437) (lf 1008889888743620632))) (node (node (node (lf 4630618117) (lf 125359359549536) (lf 4630618117) (lf 4630618117)) (node (lf 130304812916909) (lf 140749501890640) (lf 130304812916909) (lf 130304812916909)) (lf 1745107) (lf 115457138711704186634747998)) (node (node (lf 1728659) (lf 1135006071808557108) (lf 1728659) (lf 1728659)) (node (lf 93696104730989123072213014) (lf 891789696731480076) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9298154428528259072156) (lf 3293467)) (node (node (lf 6241361933) (lf 1026919681690599454) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187765) (lf 1071941381092147226) (lf 106115557187765) (lf 106115557187765)) (lf 1941613) (lf 3342701)) (node (node (lf 99517413499013) (lf 1062947927477813256) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 122052099571780) (lf 127008023044231) (lf 127008023044231)) (lf 16712114405) (lf 878296495940796446))) (node (node (node (lf 13355901063) (lf 138555109695612) (lf 13355901063) (lf 13355901063)) (node (lf 4228243471) (lf 792708305771692040) (lf 4228243471) (lf 4228243471)) (lf 118211661586583) (lf 8658083965)) (node (node (lf 954862087250788484) (lf 1144037460319125600) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1515577) (lf 792718200033984526) (lf 1515577) (lf 1515577)) (lf 9371954918371161194654) (lf 3326251)) (node (node (lf 2080595983) (lf 139654621102206) (lf 2080595983) (lf 2080595983)) (node (lf 7084401006900703232156) (lf 891802891542118436) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8523735147) (lf 3383707)) (node (node (lf 15503581351) (lf 12013142030) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 8191345269503022563398) (lf 745551) (lf 745551)) (lf 16712114361) (lf 105564391694400))) (node (node (node (lf 1155211) (lf 1134992877669023772) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1062924286098538504) (lf 106114751783085) (lf 106114751783085)) (lf 136353804877976) (lf 141304224751841)) (node (node (lf 1261038683667218440) (lf 125355601133596) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4094124059) (lf 129749620391950) (lf 4094124059) (lf 4094124059)) (lf 140752589668572) (lf 3375425)) (node (node (lf 4362330137) (lf 9297996781644673400884) (lf 4362330137) (lf 4362330137)) (node (lf 12819325087) (lf 1062946276330995760) (lf 12819325087) (lf 12819325087)) (lf 1056879) (lf 105562781081664)) (node (node (lf 3959808045) (lf 135800692539428) (lf 3959808045) (lf 3959808045)) (lf 1925315) (lf 2072701) (lf 125356003647534))))) (node (node (node (node (node (lf 155655) (lf 878307492533633076) (lf 155655) (lf 155655)) (node (lf 1342130966965370924) (lf 98418102501424) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 15906611405) (lf 68726792364093)) (node (node (lf 147337511141389) (lf 837756401773658142) (lf 147337511141389) (lf 147337511141389)) (node (lf 106114751766697) (lf 76971182768140) (lf 106114751766697) (lf 106114751766697)) (lf 6241869851) (lf 1157564759124410560)) (node (node (lf 1515673) (lf 6862963500321660567580) (lf 1515673) (lf 1515673)) (node (lf 138001394393243) (lf 122052099571726) (lf 138001394393243) (lf 138001394393243)) (lf 15772442787) (lf 3293509)) (node (node (lf 6510092313) (lf 1117015865775882304) (lf 6510092313) (lf 6510092313)) (node (lf 9371810785588751483038) (lf 8191246178216592326704) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 893009) (lf 15302000779))) (node (node (node (lf 1204363) (lf 1135014321366990912) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 122057803939908) (lf 59926672416805) (lf 59926672416805)) (lf 794705) (lf 139104664527069)) (node (node (lf 96766755176584) (lf 837764098355052588) (lf 96766755176584) (lf 96766755176584)) (node (lf 11363716799950966136882) (lf 792710505600253964) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 53332555767837) (lf 3162383)) (node (node (lf 8043492070650799079562) (lf 9298167905236374257692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860077) (lf 8707709964190497603610) (lf 68723570860077) (lf 68723570860077)) (lf 1925227) (lf 3277149)) (node (node (lf 10773132750418740527108) (lf 806221308240166920) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151792) (lf 990895278289190972) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2023603) (lf 107213659275292))) (node (node (node (lf 1155205) (lf 1144037463741677664) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 630578719186059272) (lf 130304812884109) (lf 130304812884109)) (lf 16443482325) (lf 141304358985919)) (node (node (lf 12147957907) (lf 1008911879311720512) (lf 12147957907) (lf 12147957907)) (node (lf 2023609) (lf 1071933684510654476) (lf 2023609) (lf 2023609)) (lf 69825498701855) (lf 3293473)) (node (node (lf 14832345243) (lf 126455381295148) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021021) (lf 792723699739787300) (lf 139100906021021) (lf 139100906021021)) (lf 139104127590605) (lf 3391859)) (node (node (lf 8412490009117514285188) (lf 891811141905858572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 1062970465587003460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980549813) (lf 963857191004717086))) (node (node (node (lf 84122371432583) (lf 92369446895644) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176731410598) (lf 891787497708224520) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14430150809) (lf 70927023611969)) (node (node (lf 10268893331) (lf 139654620905598) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 90165322481678) (lf 12416622761) (lf 12416622761)) (lf 70925010329693) (lf 3391797)) (node (node (lf 122606218076311) (lf 7084387488397454164012) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592315) (lf 1153011673150914596) (lf 4362592315) (lf 4362592315)) (lf 140203773452463) (lf 107212853870620)) (node (node (lf 97318121824393) (lf 129754385448974) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246157188972610) (lf 1062971565098647632) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8255266875) (lf 15436636328)))) (node (node (node (node (lf 548883) (lf 878307492936286266) (lf 548883) (lf 548883)) (node (lf 3288703013) (lf 103359462211635) (lf 3288703013) (lf 3288703013)) (lf 1695823) (lf 141304224768237)) (node (node (lf 112711552868493) (lf 136350046224414) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544936) (lf 693631313797922828) (lf 864788446912544936) (lf 864788446912544936)) (lf 14967087323) (lf 1157563659344150720)) (node (node (lf 32437539397651) (lf 9297933718055750565916) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 738675005847797786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134156258156770) (lf 3195211)) (node (node (lf 1335331) (lf 1135043458425126976) (lf 1335331) (lf 1335331)) (node (lf 8657575985) (lf 1071953475720052784) (lf 8657575985) (lf 8657575985)) (lf 7315529777) (lf 16644178059))) (node (node (node (lf 1597587) (lf 1135023663659057236) (lf 1597587) (lf 1597587)) (node (lf 59927477723173) (lf 990900781685899334) (lf 59927477723173) (lf 59927477723173)) (lf 14430134419) (lf 9445872513900345131196)) (node (node (lf 11812348040) (lf 136350985748524) (lf 11812348040) (lf 11812348040)) (node (lf 12416622757) (lf 9445525676248111906828) (lf 12416622757) (lf 12416622757)) (lf 12839492374438441861148) (lf 3293455)) (node (node (lf 1946378253) (lf 136350717427742) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311925) (lf 999883785980379162) (lf 68723839311925) (lf 68723839311925)) (lf 909419) (lf 3277151)) (node (node (lf 125905424130211) (lf 846775145363636232) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 1153024867290447932) (lf 581699) (lf 581699)) (lf 1859763) (lf 878307490923020316))) (node (node (node (lf 1006706695) (lf 138553767059580) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965025420) (lf 693629113969360904) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14967038163) (lf 140204578824415)) (node (node (lf 12147990681) (lf 125358553825364) (lf 12147990681) (lf 12147990681)) (node (lf 1564839) (lf 990868890010124300) (lf 1564839) (lf 1564839)) (lf 105785658223678075989245982) (lf 3227941)) (node (node (lf 12684861581) (lf 1135009371954053178) (lf 12684861581) (lf 12684861581)) (node (lf 106115557073053) (lf 8707709969688055742500) (lf 106115557073053) (lf 106115557073053)) (lf 1135037413930598604) (lf 3187075)) (node (node (lf 11342766243) (lf 1062947927746248716) (lf 11342766243) (lf 11342766243)) (node (lf 663623) (lf 1071986461069115460) (lf 663623) (lf 663623)) (lf 1040503) (lf 125354929905694))) (node (node (node (lf 92919001391241) (lf 837755302262030364) (lf 92919001391241) (lf 92919001391241)) (node (lf 130854635823270) (lf 1071931485487398920) (lf 130854635823270) (lf 130854635823270)) (lf 16711950549) (lf 8657838145)) (node (node (lf 10671546515) (lf 7895918118056491204636) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1153018270220419086) (lf 12953526425) (lf 12953526425)) (lf 6510321745) (lf 3522871)) (node (node (lf 999903581552459926) (lf 9371909854331165917228) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 846773492338098224) (lf 8523341883) (lf 8523341883)) (lf 1144045712696787118) (lf 11275468939)) (node (node (lf 101716705222793) (lf 891811142845382682) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925325) (lf 1153051255569743952) (lf 1925325) (lf 1925325)) (lf 16980598971) (lf 138551552704636)))) (node (node (node (node (lf 1138821) (lf 136352529596474) (lf 1138821) (lf 1138821)) (node (lf 4094009381) (lf 999902483382517820) (lf 4094009381) (lf 4094009381)) (lf 7449731143) (lf 139105067180221)) (node (node (lf 7527046286980976582794) (lf 95668787085358) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 434227) (lf 8781343810401557757964) (lf 434227) (lf 434227)) (lf 14967070931) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 7084387479601361141788) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026805) (lf 7305703371390492999706) (lf 35738222026805) (lf 35738222026805)) (lf 134156258156708) (lf 3391829)) (node (node (lf 11208532131) (lf 136354878619732) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 8707863098672456384560) (lf 141300197744817) (lf 141300197744817)) (lf 1007733) (lf 878287699444989976))) (node (node (node (lf 2483101701) (lf 1144031962425442390) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 129754385449040) (lf 97318390243469) (lf 97318390243469)) (lf 64327672045637) (lf 9445872510601273245884)) (node (node (lf 5570256915) (lf 837768496401563700) (lf 5570256915) (lf 5570256915)) (node (lf 16443154597) (lf 8117414146134136815628) (lf 16443154597) (lf 16443154597)) (lf 8265136760400524181660) (lf 3195163)) (node (node (lf 51129237069837) (lf 8264916051025648255006) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 990876586591518746) (lf 68723570810925) (lf 68723570810925)) (lf 16846266603) (lf 3178861)) (node (node (lf 125905692598437) (lf 135798813491208) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463387459588) (lf 1071965570347876420) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8389566517) (lf 136352529350684))) (node (node (node (lf 10134560903) (lf 16644882571) (lf 10134560903) (lf 10134560903)) (node (lf 7449485359) (lf 738665110243147784) (lf 7449485359) (lf 7449485359)) (lf 14967038103) (lf 9445881521099734106302)) (node (node (lf 810733705035399300) (lf 125359359131744) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 2023591) (lf 1152998479011381260) (lf 2023591) (lf 2023591)) (lf 140202699579551) (lf 3244331)) (node (node (lf 990895282651873420) (lf 16644882600) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905971885) (lf 999889283538518052) (lf 139100905971885) (lf 139100905971885)) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 11745419427) (lf 108863664209934) (lf 11745419427) (lf 11745419427)) (node (lf 5436383241) (lf 1062958370958999622) (lf 5436383241) (lf 5436383241)) (lf 2023655) (lf 1144001176099864606))) (node (node (node (lf 756688309476966532) (lf 1008892088102420508) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362477615) (lf 8707754990291166740488) (lf 4362477615) (lf 4362477615)) (lf 136354475983060) (lf 141304358969569)) (node (node (lf 14429642887) (lf 774711505353801756) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 5369266190) (lf 16711622809) (lf 16711622809)) (lf 141302345490653) (lf 3178813)) (node (node (lf 2080612377) (lf 9371954891426951331886) (lf 2080612377) (lf 2080612377)) (node (lf 12953575583) (lf 96762392510512) (lf 12953575583) (lf 12953575583)) (lf 8657952877) (lf 95667175841838)) (node (node (lf 828755251310133384) (lf 846775147242684452) (lf 828755251310133384) (lf 828755251310133384)) (lf 1925327) (lf 16846250171) (lf 125357413204012)))) (node (node (node (node (lf 1138823) (lf 125357413367872) (lf 1138823) (lf 1138823)) (node (lf 7315365933) (lf 12013142084) (lf 7315365933) (lf 7315365933)) (lf 7449731087) (lf 141304224719037)) (node (node (lf 1216014783430647814) (lf 15302197392) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466531) (lf 8117306059743079727116) (lf 1466531) (lf 1466531)) (lf 16846119067) (lf 3244301)) (node (node (lf 120407194837147) (lf 1026937273742688284) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504365) (lf 9445525683944693301274) (lf 33539064504365) (lf 33539064504365)) (lf 1108016365720846502) (lf 3424599)) (node (node (lf 10773132750418740527108) (lf 1135043460572610656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197695665) (lf 999902477678051388) (lf 141300197695665) (lf 141300197695665)) (lf 2007267) (lf 125354527252504))) (node (node (node (lf 4630814725) (lf 136354475368544) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 140754065293392) (lf 130304007577741) (lf 130304007577741)) (lf 14832804051) (lf 115457138711704186634747966)) (node (node (lf 10403111059) (lf 864793392700719162) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 76971183210508) (lf 1515699) (lf 1515699)) (lf 9298167940976408625308) (lf 3326235)) (node (node (lf 6241624093) (lf 1026922980225531934) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187741) (lf 1153006175592775706) (lf 106115557187741) (lf 106115557187741)) (lf 8389501035) (lf 3211631)) (node (node (lf 125906229502117) (lf 98415686041612) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442498) (lf 129749620490308) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16712114389) (lf 783713205909569566))) (node (node (node (lf 13356032135) (lf 139654620864638) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 792708306576998408) (lf 7449468943) (lf 7449468943)) (lf 122609976533143) (lf 70927023841377)) (node (node (lf 954862087519223940) (lf 16644866192) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4362543157) (lf 84666958954510) (lf 4362543157) (lf 4362543157)) (lf 9371954918371161129118) (lf 3178801)) (node (node (lf 4228112411) (lf 7084333445201925619756) (lf 4228112411) (lf 4228112411)) (node (lf 9298023808194401697964) (lf 990882084149657636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7449960495) (lf 3408255)) (node (node (lf 15503515783) (lf 7986610190) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 999920069864292432) (lf 876623) (lf 876623)) (lf 17249018041) (lf 107215269986368))) (node (node (node (lf 1269899) (lf 92369581113374) (lf 1269899) (lf 1269899)) (node (lf 97318524526737) (lf 1071931485487497224) (lf 97318524526737) (lf 97318524526737)) (lf 136354475983000) (lf 141304224751809)) (node (node (lf 10268893321) (lf 126455112761372) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 130849266237454) (lf 8254873627) (lf 8254873627)) (lf 15504023779) (lf 3408193)) (node (node (lf 6509813785) (lf 9298023803242437673012) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 1071953475719954480) (lf 17114325179) (lf 17114325179)) (lf 909393) (lf 116557897359444)) (node (node (lf 7181033517) (lf 1062947929356861476) (lf 7181033517) (lf 7181033517)) (lf 1925339) (lf 70926889492573) (lf 125357413220398))))))
set_option maxRecDepth 524288 in
private def p24059 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b43c185fd08020fc43368467096a1dfc2528c4f17122de41eb8a608cdb10041fc8c4306f2136231ec07f02da18f2321c07d015a05dc2fe840107e21d94180c4bb0eb9038e0bb807d015a1e0c2fe840100fe0fe43be866d183e31ac0c380e30d1205b43b1846d09b105de03e86430f02282417f83010f2a10041fc8a0b07520de42718add02ee0e9c03e80ad0eca118c620417780fa05dc056876295bb1e542008a0905fe0fe41808a0b07520de4557c46b09c5282e180825b05da1f72504c79509a10c06321807d06021e023aec07f00fa1d74544813d16350c06341807d015a1e3a14cc29906011e5603f816d09f2190c03e83550f0302b43be46ed858a0b040b5435580fe0d52321c07d0dda096c330864318da02b43ca46ed8dda01fc26884f902d91d76097813315511d6e3ae875a8ddb0564321c07d015a30fc62f463d85fe134603e863c85ff01fc17f8b1d02ba2bb217fc07f02c2058c56e42e18912059408a425d9912021212dc07d015a038e5778a0b141201fc5b9876905fe32143ba825d04b6097c557876518da05b43ca84c109a2190c3c0875b0ec21d743a686fd0dda2c7c3b180e3057a0b843c787450ef12c7e03f80e9019e05ac3bc837d06ee1dec5fa877c955f01fc58f807d025e2aba381c7510e0532165b98769172b01fc6434b7380fe321231ec0ad0ed10bfe03f871b05fe1df41aac37707520b140b542ff8e362e54577876500fe05b42608a0b163e10041fc8c1f0f2a13641b680f502d60df41c0877b0eea0bfc17e825f03fa18f45b987710eb60d543ae87790dfa2fd2646c6b50d352e5603f8b1f00fa2abc20083f1025a04dc5ca8c8b888612da644c6a50df61c22643c38104ca0b540b54c85963e05745774c77883201540438c739806027260fc07f005600a400b801f07f231ac0b684d7070a05ac60f8783030e1d8a635c76903021e0a62fc76902fa1d8a627c017003e312e08280728de31d74378479983021e6261ec17d030e1f2a42fc1d104ca0b040f9483f870209921a2c3450a3d208613987748fa30754290435186a21f7420183f1004e005c3d08c491042171423884b1107e18c431985ab0fa2035a42bc37519091f4617687d1057206d42a9483f989231aa410c7dd0f420bb41a88c4908060fe41f8802b004e007c00b8c7910420a6c2e3834d0fa20ae406c81b508d6154c1e083a7074a18bc0f182d30b52148442b48219892317a3e8c5c305da0a6c1a681b905711e863d087dd18f220823d0c3510fba20fc2ea8c7710ae075442b85d507f200ac00f8c6d0fa2217c1e0846b02fa1e8242fcc4f109520fe33287dd18f2217a1a8c7dd06a231e461e43518fba0bb41a885c30dd631cc41f834d06a6100c1fc8027002e17542f483790cb209ac642856d03aa313c22a8c4b01ad32160e8828104c90d4663987dd06a2005c1a6802903960bb464281f3051a1e3c626c5d31899321620183f9059e0b5c0e881d50ada09ac626883f90be198c41f4c8388aa136a640c2b3039531fe21d85b298fb07441324c7b820a11fa639c7dd18e631e62e98c7785ea31321c1c3830ad931ce3ee883f0cc631cc42f4c75859e0b040fc4c73987a0bb41bc83a3051a1e3a2f0c5d305ea1782375c5d30bc11a5634a86ea854f0a5c1534c718baa17a432a47178eae1c5a624c4b300fe01f46244c6f8bae313a636c07f09aa05b2635c34d002e009c06b4c698b8618c2633c17f0f89315603f829d18a931960748c63870a05aa630c44301bd05c61bb816a82db05b41688170989717546254c5f804e005c06f4c5d8ea21b0a62dc5c70c6131662e385e90c61315e27f850e98ab0dcc1854c538ba616f462782c30bc11d162e985c105d6178234bc6970e8a166a628c1871075313e27f8520988b1bfc373c7570dcd1fb616282c100fe05aa3f4c5f50cb11f8623780dc8fbb1fa400f80170fba1f8423a876f00ee31123eec5d30cde19a43ee87ed05e231362dd85e098970de42f48c430cb131261a98156988f16ac16d4c4580fa02a2621c40107f201fc0158029003e005c26d8c1f02d5310601380170696037261fc4750f1d30f6410866f107d30ee07c82da98730a742ea85f50b6530de14d82b8986b041403b471b80fa02b232bc75d0e3509ae2f4865684d309a4167826a9867065c0f04c31892a049a31bc29d061a169416d46338c6e1674319451f853a17bc1884517853a0c2a288c5d703b2141428f43ab8a22167c28b43a787560b041d34c2f8b92143a616c2f303f130ae03e8047012530a61cf839705b5309e22a83c0984b01f4122840b00920252382c74b0e09308e16783a298431024023815101250f0e1d883c283f708dc04a41f583ea0b0c0fd4c1f81d2039c26d840100651b4e3a786d2983b0b941d24c1b8d421c9e3a087268db707640eb856c8d271a4c36d4c198e0e1b4639886d0982f125c2d946d58ea21b5260ac259013d304e04f8bff97fe1b52608c49b08092ff601d8bfd0109303e29782570409303601f81a28e171d3c3854c0b8da61d3c34d4c0980aa027a603c09f180b0f7c1024c038d361a9e3a786a68d6b1d3c35a4c018d6e2ffe3a886a897fb068c34f86cf8e961b3a5fdc4a50b6a1822066c4290895031606280cd00652fe62eb81d505b506ee0d781bb006514962ea856703ba14925fbc1d50a3d2fd616f83170721) (q (ReplayFast.packedGroup 6 0x14cc2a94c15883e3052677c485095933b622f80f88e131c24675c6a5010533a622c80f899cf17143184ce5809208dc0484ce38c921362670c5f9061d337e07780f30065337635d86ad0139336e0518bff04093366010807299af06441024c11884a304266ac05b0065334e23383c099a308546664ccf88aa0efa666c25519961aa404f4ccb8daa14b412a870f00220812664c52d0e1d331e12a8c130f89330e6618204998b32540384cc38dba0d5260ac04f1829330612f8204997f12141aa4cbd832e00ca65dc487022d32e61f284ae993f327c16d4cb78d6a121c08a800f0d2132d602281eb00e132ce05d812699632994657c035010532b61ec8a64995714b43484ca994122dba653c04f0139329621183c099470f645cd4c6b809e097c04f4c27809e027a5fac0bb01b1282612a80a08f8b14b43cac255040d1d5e2fa837f06191d5612c8c088ea30594170874f800e02720f3c1e703de0b6a3a4c09f001208123a3c2551811190612a809e8c7f0a7463545d18842309a0fdc07d03f50ede1d683b68897174422540cd8ba20332226c5d10899173e2e786408777173c31f42a9875e0eea14bc29705510a9614b82a48e6b0d9c5fa4731853a2822380c05b0f291bee21287c48deb1c0437a46dd8df61b7235fc6fb0d7d1ac637d86b08e1f1d4438740138ea2004a366c7510d991c6639a87188e571d5c3a347138eae1d52379c7570de51be639886f88d231d3c34847118e9e1caa2cdc7490b350f9e38883e68e1f1c3c1f3470d8e260f9a348c70d07cd004e3488012986301fc0b64c098832302234cc3710d311f462eb87d084d717541354c2180fe30c2092c07f024904a603f8128825701fc09543c787620f1a1dfc3b1077d19562ea865486270a741894311853a0c42093c07f024d10ce1d98432812f01f404b409980fa0262048c07d012114862eb85208a3b175c28e4bf78bae2fda291c5d70a450f161d883c487830ec41e04509876a14220cdc29f0335025603e8094812701f404944618bb211823eec65b0fb91d0603e8c208e5f1d043974ca18a36078264fc2af01ad327621184049913124c6444c838842320a64dc3e907ea12da3a1c7310e85326602581c6992b015c64a4c978442021264ac05905b501ee110808880f301e400a807a9927181c2574c918b122eaa0e6c4f90d1907160e6801b0389323e1d082e505de035a645c2e701ad322624885b2990f16245f34c5d8d820632592c15710d11d3609d874c8ddf1a4c35e42bd857a1c043774a0b8d16282c34646b78ea21ada55bc2ed07411c9662e872495172c945458133156d2c96097813d16491a763a8869c990b06dc0fa4c6d87661012549cc6d15b204e45494c6d826a05045a045f38be60c2a635ca09097531261bb8c4902e50c3e14e837d061d319e09d8131027e2a4262fc4f1095d313e14e830e98930b141d04c4585460372621c4f519151d1e3a3859a8def0f7437b4c41823200341044c3f808e050c05d80de987b03a41c0816a983f04c409f8b3697e70bf45284b958046071a3a6c131151d1bde19d81170d6a1bda38fc74d0e3d2dce0e88266861b0a741864b1f85ee0b6a364c6fb0d9114e629d85390b652c761c5818c96371b6435d811695df0b941d04aed888612d256ec0fb01b12986324856e941716ec31a4a098bde0c32412c3b50b65206e17783a08fdb139c25747378da61cda352c6fb0d491fa609a80868d8b1d0436247d58ea21c923e2c48f0c9213dc26f47c180fe02ec61847a18276021a3cec03501091e6e2ec85d509c51e662ec85d509b11e561f583e9184d1e2e0f680768f0313cc5f947638166036235dc7410d751d7622a84d88c3f184c30f85b28ae709942b9474b87d60fc439dc2a1053e00ca372c7310dc91c6e013801908160262270c7310e75137627083f509b919662ea837f0fd10c2e2ea865885730a741a182b90616012c0d880bb00651c5617a81f88d33178c2e7865d0ac218fa333c07f06030a74180446f8d0e11bc345463d83222ff21aac71507cd0c061be830a85ff0bfc3df425b8e961a620bbc26503ba15a2071c0e30e361e4c12d817706a618f41d3425b84b61c6c0bb830106aa18f633381770cea05c431e43018cce038c20083f106021ee2333c71b01c61e4c12d871b02ee1a041aac3550ed10bfe3dd81fd0f81096e38d82ff0cce096c0bd875d09ea1e0a333c2ff0e3605dc071866702e21e4c1a98675074d199e38d817701c631243c9425b8e361d920bbc66702ee0fe45ca84030ade01fc333816d080205dc1fc825b09b2115407a816b059e1764291871b0f151ce63a8873886a3196c1a8425b80fa02b403f866702da038c3c984f906a2096a333c17701c61e0412d86670ec6096c071840107f21e5417f84e300fa02b42358c5e8f2b0d443ea46678f02096c0bb840107f2137c17f87cb0f8a199c3eb478182ee10041fc878109be18f23c0c0e300fa02b43c9867d0f1d1dfe62282a682ef038c03e8177015a1e4c33987a104b505de03e80ad02ed1d8e1a888248c8701fc1bb80f502d51346268881b187a1e72268c4d10f321e6a268c18718cd05de60f877c82e3100403f83f909be136422b817081c705dc03f807d015a1e0c07186430efe1d8c0bf84d10fda0ddc1d0816b069e0cfc16a87710ef609940fe87748eff18f4071817700fa) (ReplayFast.packedGroup 6 0x14407e8b9b08122e9c0238487022a02cc001810501b214ae21a83b6886f0234356872f0d521f5435b8d6515e614c402880fd17360eb42058bab08122e9c5078a1302862c8c2438115022e02dc34b8ba9083a13a467784cd0e1e12bc21b836f0bca14a429585ff0e561d7c1dd469780a22e6c1d6840b17561c045d284191991023602880fd17360eb42058bab08122e9c1f68af3008e02345918143017632cc094837d0d2e2ea40b9841d090a03a406c84351b0a33ba359c0550f2902366b28af30a62014407e8409174e042c0468697175205b42748d551a621acc00380a5011e0b845b788e90d6a09cc62e479588320272046caf300a203f46b2808d0d2e1ace5d48051008e35540268c4a8d2f1acc07e8d6515e614c404e84190d2d1ace07e8d6515e6015434bc701174918fe22c83c08a63057431f8b2281fb2bcc02880471736359407e8b23028602ec2988ba70c7e1acc34b86a90d5a1f543628795175213a4677818b0f2f10d456e479581fa2c8c35986970d521f5402880470286024c0528b6f013202ec24d8cb3025205a417d879507ca149c2978bad182204143cb80d901ae10d4256818715de1eba3cac6d5041a1e52359c0bb00a2050c20f8419083a2eb45d28ba90762126c6088cb3025214ec0b4830c8d2f18fc02880470286024c0528ca88c7f01440a1815902c632cc24d8ba88a633594028804715e62e6c07e8b230286024c0528b6f0132083405d8495184204a417d837d0d2e14c435486ad0daa1b1431f8173058a03a46918d370f8a2eaa31fcd411ace18fa34bc0fd164601440a18495008e024c0528b6f083e10645d68c91174914c602881431a82282207ec063075a283c509815d1b1a2ea420e84891b1e2e9c2748d330d521ab435b87d50e1e1b14170811719de062c0c680b5016e179c21b82e301fa1acc29886969a6705746c68ba91b1e2e9c2748489083a0eb402880471aaa0134003805508962e9435d86b707ce1cb46c584cb16de112469983c09b1f36345d48051008e05446c786a90d6e0b840598d4e9b1f01443a080a516de36345d482551a6136366bd83cb1749362e0288d750a5a2eaa6b3c4e509ee359a621c48f02a2310a6c4c1bf186d361e26584490781361665587229b0709640504d818a5a08541024d7f84aa35f629682049a7704a469d81269af7016c2e8c3b10ba13246028807d1a6a32426b3cd67031935e612f8c0884cf0b541334d7786fa04a26bac0a5047e02526b0c16309d235826b9ccef1aaa1ac43944d7182b202826b7c15d194d35b60ec8505033535ae27a84b4821304246564d6988361a426b3c38f175d353621f8d289a2f10d4677c4e919dd32c60a38ab5817604a2390c405025217dc186471d8166003406f82a3034d06ce0d980328e2f02cc08a444b82c210a6244811486e313ec25a405180a22bca06dc45905b5014e214844b08721c5c38e4051956a036c5d3813d1a9a2e940288083196200ec02d81051a2d014655a80db174e04f46a68ba50762283c509869b0d421a9c38886c50e4e359402d85d1175210740b184e9090a355426584cd0142062c0c684ad00a601441b882e308520af4390844c9acb328c5324d63890e057466e81149a7f040c64a4d3980460722692c5391821345e6ac8b4c992f041c08082da83df2ffc05040db992e101c0f7812d156a04bc5918495017630846a2812906fa110c25b84f502e60b1408080d901b6012c61b41ef956a2e6c01e80830d361ad43538c971a9a2e941d88d391a2e0134003804f0ba229945d48043020a0b8403980771ab22c8c05681ef028e349268bc4070762345c6aa809d175234fc00f85d09a6b0ec469a4d619aaa357e0c58d5d8d8a1ab26adc6a71aa934e60ae8d391a81325e55a8d4d174a2eac5cd8c97009e29946ad812d025e354c5914c35808630d26adcd4d174a0ec455a8bab1736325c02685d11752001c01e80830d361ad41708b230d3e1c140278a65076e10d4021810517eb051c5fa4d59808a01cc03b81eb015932b607f82da992f00f46568c969aaf017c16d4cad8d361a9c6aa8ba90762174402d8cac9aab10740b1809c9aa702ec6a8c0431a9f110c08280d89a9b0f2c5cd444f889e10ca6a5c055083205740978d49813a300c0414d4784be02826a2c4070c4e111c25e4d438a66304603f8c109a8305640ae87c1164534fe207841f080a14cc5d64d3d897a04a469dc37d0e61342668b809d02b205746844d39828e2c8a68ecd1d0d51301e12a8191180d34de20582450092026269ac533193934ce2118421175a2ea412c8d31883a05940504d2f80fe02ec06b81ad006534b606b85cd01b134ae1738c369a5314dc693c5350b65343e01e82551a1e3022692c0bb1a47035c06c85cd186d348610c8cc18a5e06446604d1f8e1e1cb268ec52f0e1d346e637856c9a3311442194d17891e12545d48b231a0b10746824d1588a2344e05e84329a2300b40e340e181c2006406d4d0f8d521a7410980849a1b00245fe4d0b893a16ca636c6270c2a322463685b29a1332cc5914d078a6608e42a94d0582ca0272681c2e1164534062038cff8c42153a3a4c6a30d361a4c353874899fb002404f4cfb8e8e33e6354869d010d309e34d8088980b30146134cf78ce218c2635c41f18d533d61f483f70aa5302e605820499e71b3c34f808899e3))) (q (ReplayFast.packedGroup 6 0x1efa369c6d30d6a081c10183e5001a04620f7c41f03de330270dc6151bad190e03f816d08020fe432186810cea136270cc2d504dd385e2f285ce9c2b0d241274e138bca131c2e743dd87ba0452708c3770749301634d86a70d461a4c6024e0f8c921a1a268cc3109a1383617585c1186d33ee1ab84bc9087100c1f882390aa90f761ee809c9053100c1f8807d05ce06d41288c370b96171c2a747b18f62210c2558828905f0dec28b47c78c5a15523dcc21319f51ec63d884a7095220ba3d8c7b1094a1ee23c2c4c3098e1f1a3c1c7850f0600ca625c0431895382e2de85e09bcf379c2654e098d621cca703c1d503e538161a783a69a9f010c0878d4e9c0704f40434e01829e03626ffc045055607b40e14dfd82aa37da607c191181d37ce30e8df28c5718ac2d94dfb88b2146c16d4df9828630aa4b3c41d12cd37de0248df68a7316cc29c83b51a6537de12080989beb0bcc0f84df38c2216ca621c4091885333e2108cce9be311546e54def843202226f6cac5043a2e826f5c2f718992e5600a8b949bd3016c1e14de78e661ac404e4de58d461a4c6904de1890e057408b43e3843202121f0c3e1001e0f8c6f082fd1bc71af434982089bc30bf409c8118813705740c686c30d821adc35380a101360f7400381149bbf04fc58e4ddd8566070a6edc1e5032e070a6ecc0b901fe037260dcc1b010d375e286850b0b6533361f68ccc8e1b14b410f82fd07ce1c3435d8693023200346c540978816091c04b4dd5890e04cc08a4dd3827e13a42428c929b0f121438886a709d235540b1804d1b0d33ae09e84af19d61ca26e8cc8d0105366e6cd8086942b101c50a4d5780ba355a6e7c2d503f137363a8869a9b97123c21084d89b9304d43a84dc7805a006c06e4c9d876232726e2c12f1b11370e17783a49a7301040494c61802a34e24b5c02d039125a618c88b892cf05946534963845a0222484c15301c12416204815501310cd61988335064a25ea196c32d0642241418b890886430cb418d832112c5259611c8d6492c30a6c1508c60865b241c4b0832d12cd03ae075896b12ca0c5c4b440eb81d6259c191896281d70c74197896081cf03ac07380329b8300f40424dbf8826027a6dec3d507b626c24a1c93f128629a26ddc62509711d4635a86a7083a1d4235cc6cf0d7136e607880329b6f14641e34db58b1236ce2ca8bbe9b63013c04d40cd89860332533c4130141028e02a84190145250e1ec83d3176524fe1ea83cf07b6299a49ec943127e0c8c49e4daf87fe0fb42a74dad8d2a1d626d5c3ff07ea36a62eb85d50ad1369e02580d69b4b34c4170cc0105c1282602580e101b20a6c5044da3992a01da29fc53f0d2136860278c729b3f1d3c08a4d9d826e121c08a4d9b983612b26ccc48508221c3a25fc465078112e625c83ed097d365e01e8ba89aeb01046ba4d958c7613326c9c40b185536460818d8f855a035a6c6c6a30d5e0214000809c9b1714b41044d89807a020a6c2c22110d135d62058d748ab31d140e145518aa20fbc2ac45ed80661cec0eb82da8bd717ac2f684049aef005401181ca8533179414c4d678b6a12ac304430f823a0c3a6b2c5330aa935062f4830a8fdb12143f64d33891e10942024d27807608c40424d098002020a681c2370131285627d8a1499c710cc69441fb809207ea66dcd77196533361ff855299970ffc25b4cc789ee2e9a654c04702a20262651c49b189f050c6594bab806a2ea609e8082974f10946714b9b8ab2154c2f58d2696df300c6354b4d82ba0272591c64909b92bce10c863c94cb08645fe4a158c4212d2508c73102551e2e2c380508dbf121c38740fd9a5a16ca046c6a70dbd01466518a650026016c1d8805100820234096807d1422285407e83e907da10241e083c3174e04cc5918cb3017603d401981290a0a07641be819b05b6040c3c540fd811a04b402880fd175634dc5a68191194629940208093014a2dbc5798255013208345cd8013181a1b2c6bd86a717522e9620e8163014103f66518a6500a2023409680410126029407e45318d4e1aca087c02100ed004e5798531174a106402a805119462994020808d025a313c5a68191020a004c204840b174e2eac099821b0a5a2c8c66d80bb04aa035c6918b6f05ce029403c4013994629945d28b9b020a2bcc20c8055189e2d3401f81910a620ebc0288041011a04b40498099014a083404e8b6f0d52095436a8013040602cc08782fb1a462c8c0948125058a0b0462ec49b02e5313e6518a65011a04b40288d371756313c59180bb19222dbc10a8c5c992302946724c5d998e333417d84830251313e046812d00a234dc5d58ca314ca01040998ba708121d0404c80a5041a34245b786a9198e04446654bad842a013c3e282550d261abc04d4aef8a6615ba56ec41d0912355435883549427172c6c44a0f8322068a504c0b905b51ebe18685f708091e5668f84ca8e5717bc627470381f6037234bc6cd181910de27f85b281fb16245b7408d80a2011c57980fd08122e9c6b2808d0d521adc3ea84370d2e2ea46778435020a036405980bb1a051a5e21b808d0d521c0c6b280fd17360fb41f58697164602ec659812906fa059c0828051008e01f45088a1501b2035c21a8701169a0abc64a8cbd05b51c0601f83b68d2f10dc04686a90e061adc6b28af30a62) (q (ReplayFast.packedGroup 6 0x374a715c2410df938a615781c29c4f058424484ca9c4b04c43864e218176050c06c4e19817605146d34795890a13a43ca4273893609ca70bc377074138561e583d914e5384e1e58aca9bfb050c0bb4de7827e13a46e9872516391ff620487fc9bc30f645244ddd82760632658c4951961376e27881c1871a06320d9c1c10365344600c8d109bb30a6c14f81ca9b6f07a415781c49b2309cc0ab4d8f87da0ffc2aa4d6b89aa135c23d4d698bae0f1a6b1c13d19dd20a61f488289ab710446a9c4890d21353e242852f1ad134f60f48c509a5f12240b081169a170a6c14e836299e70a8414e812881df03bc0748da68f0313ac3c04ced83da01c2670c03d044a33cc6064cbd8176051402582b301bd32a624f8d0a98cf11442d94c65803a00c40e14c51855607121fbc3e907ee155a600c5cb186d2fee2ce85a90a252fde2ec80f505b52ec61af811d06c92ebe614828e9747170c2894b6b8dae1b3c0d34af58266358a19ac04b1a5d07be12f81ee86430cd41904adb826637823d8c12d0f610f8600883e08fd308cc3f44aa180863642545c38102e5214e02e8cec8f8b08543e2409588160252427c0431bb1212e0228dda9077108c6db429986de0a62227c497089d20d62048ca8905f10246fe482b869a3892414c3f70aa920963168407047a155240ec2b30389204e2978208901334c4600811a8f8f101c3e347fd892a32723fac25f02c607ba3f1c1471aa51f8607481728f9f1b4460646e38c5a1b8a3e0c6931b151ece24284ca8f3f1a6c38884cc8f0f158426644e789ce3652083c1071b1d1d6e0828d5887070e0c2b44753808a3882389c4ff17ed1bfe34d8d968dfb012c6ee46f1828e1f02373c48f1ad51b8e24a814d0979025612380948ccf2ebc1ea8ba28cbf042403b4657820a353a309c4210809178e06380328b9f013c6aa4571890a12ba2b5c3b31049134620481510176125469e8c4e86db09142ab435b8d9e1b8a1a0c0851ab61a6a171c3af090a105434842bb883a361a091c12319c10a5e0b1841d09d212146f34273817604aa126c41d0139061e0238098830b15c41fb856a82f3102c04c4177817604920b8c3b100be32f2066c07f00fa029e6338a8a802701fc32f80a7109e004c18a851f102603343fa831902e10336053884f0cbe03340b8c81d0cfe212a066c0a7109e004c18a807f0a3e204c18b880906361ecc067879f18a201fc053884f00260c5428f8813063638a43d94013814e213c32f81850cbe029c42780130c2605c440e807f019a204c1a383130f660df40bc40cd82e220741b6865f0026196c03f80cd0bca1bf4378875b0532385c1dd84c10ab605dc3fe81610f9e0e0470c817482ef179432f865b02e220741b68013019a1bf43ad85610775004e5b58171103a09c400986fd0eb601fc053884f0a3e204c1b3865f1c4e13ec41d8177030b214c338884a82ef197c32d8e170982131c61887ce82e3029c427865f0d0219d441d8853030a204c1b7818702ee190c0b8875f0f9e1bcc263829902ba2bd20c3c65f00fa0e7456d418580fe0d0428f40cd86ce033441d8187014e213c0c2824d0f661ff41ad82730fe9061e053884f0cbe196c1b38735019a202441d8359030a1eca009c07f014e213c28f88130cbe196c1b38391019a0b8c42580130f3d05de053884f0cbe196c34086750c8620ec42987cf06de384a053c65f014e05dc40e8679109505de0bb883b052e061c3cf429782ee20ec053807f030231943e7424d830e06043cf8c3d0f9d05de053865f0cee212a009c83b003e0fe423683c1084e004a053c177103a029c3fe824d062a0c74417424d82ee17f432f868b10a605dc40e836d0cbe13e461887cf019a1bf43ad85cf099220d4234884a819b197c14b865b00fa0aea053c85302ee20741b6865f0cb601f43f180cd014e0a5c12682bb872209c456d429785c6212c23a879e819b0ccc26887f4814f197c0bb85fd0d1220ec40e88530bc6196c05382bb05c61e7c239846d105620d45fd80cd0cae1d4a053c83b0fc605dc40e829704e21e1c03e8187014e01bc3cf44d1862a0cbc4148808852f197c0bb85fd0d1220ec429881d06da196c14b882b0cce0e440c084d08ccf214c0bb881d06da178c32f865b0dfa1bfc3ad87130b9e2fec26384d1862a0c743e7866710250a5e20083f908ca11cc26c84d0849b1bf43ad869882ef05dc12687fc82ef0dd40bb82850f0d05de20183f902ee09a2126c8530bfa100c1f8807d0a9e1a643af86e70fc61f8407182750f0e1fd470a824f049a202418a819d0b6e0a5a3f0c65f050e0e743fa8c551c5d197e00b802715420d444278bb110a6197c425883b0e8a11d43f04bb195421f745d882ed06f20ea455087dd17620a343c34bb195420d44427866b103920be417881282f305e43e74aa195422dae03e8adb815a1e1a55dc47301ad2a8655087f51c561e1a550c20d08060fc42a9820d00fa00a400b8b6b1542072c55d8adb043a0acc5d84e2f83fa204a55dc029002e08340e5807d0442087c1598aba96d7086410d8ada954301f45b58221154138b61bd82649c2b01f41458e149c570a243f14e2986b612cc713c07f00fa055c3d9831b151538961728e238b8e30da61ec07f187938860f581c6905f01fc41745cf8cc2178c2e74e1f86f615ba70ec4131b43368465747bf82ca) (ReplayFast.packedGroup 6 0x44c0fe87bd1e1d26e60418087007608744fb85e782a6179a3a7c12f02ba387425682c9059a042c0b5829d0152219444382fd02a626ba256c12f095a104c0ae8e1d13aa020c4e9869b13721a9c35a874e93ab0004001803d15ea288a4e9c413025e352c041869b0d4e1ad43a8874f148235ec51744ad825e278c2778487095a10d44e98e551351274e1ec89d4895b12b46cd8729041a086435289d317561c7c4d44531944e14c44d649d985920b3414e82a1024a317467949d1843a3a322d8c2390e3d14c6298829d196227b41eb8a01135514c62d883d50a6226c44e28a2313e604f470e453187aa27144f68a2313e601fc50189d1143614c434d49d1827a380c041820d00761c7c4fc45b193aa0f5c2d785ab0b4616c44d489d1008601fc1e48cd513b1289e4d68d751b7927ce14e82a102b205740b189ed0b4e289a3b0c29d054227cc2d38a408e3f07ac77745e78c5a342a226c4071a690d9e32484f90d1502de2c389ce816b12240b084eb082200d46ad8dd1025e003c05b80b5195e1a6c35086b50e22354c3628d2f1c4e13342f3818d06ce19941dd83d10ec21c7c22643e1843e0f8266ac29f05420ec466a4ed382963c42501c3b1053e0a840218cd49403110c72a473585be0c5c3bf87348b4f126c095436185960b2415f85a7053a0a6c0a983611da52586023815112c126b650189ad07ae2802501c0e31e2e2804787805b0792280a72ac043020a395278bc3b114060f245004f1580b6312a463c8c111760c5c4634f13848e05e2788c49519e53c3e021873a94d70f545354e47825e2c82183c0bb060e391a71ac2351c693c362e585b29e172f942748bea8877114421d4f09992e371a783c0bb02ad2cb60978b2c9e0b0fd425e4f03808e394221dc0c308753bae775869e9e0318842a84eff85f604aa409c21710253bf605d8e4690270bf44094c5f890e04cc62f4ee18c023b82712c00d04150f8624383e11c493bee2bf8575177d356e2448161025e106c6e88083001e1a6c3888d5b0aba13324b1c03b12c53be665b8722902706444094b4b843a08645a54e518476394277bc3d507962d72754c21f1d513bd637781129d0b0f547424ef38e4e374a778c3d507962f5a5d1c3b507d60ff42aa8ba30aa53bbe0228eb09ddb085c4e14eeb8e0a0eda774c5550aa214d42894ee781d2348a772c1531aa13b2610c89fe942b04bc09e8ec88c57110c50a46198c3218aa3c0c4ef0f013b8e2788bde988f16946234b4f84422d3a08bc113022e00341f28208964f04bc09d8b269dc30e3419d4edf9db2344276ecc5d02512d3e10e8b4e887710ec2194edb891e320a76cc1e903c60b6a3a7c15d0e9e37526ddc4431b751d8e21a8762834b0a8c0d24ed78bda076c16d4ed5843a0142748c15d1d213b4e0218e4d01be0a8416d47ed8c061fb2768c16705b527664eb89d90b653b3e1ff84bc9d1b14bc7464b4f84322d3a766c15d1ba93b2e39885509d9308645894ec784322da2762c10509613b0e08280d69d8318b420385569b2b107c24481651b293abe3538eae9d7f07ac75ec05b186934fe03a8d3f00f13aee1bc856e9d730df40b94eb78276014275ace0d01b93ab61308eac9d6705146594e8d807a3a32758c29b053e070a757c6f102b21aca756c26305b539ee14d8e7a974f13e45d34e9980960acc74c86fd005a066461780de9d5708d437e4ea985fa362c00681129d4f0e741474cfb87aa33ea752c4a108093a8e2fe835e9a7b08d469e4ea187b22a0274fc235051d398e1598e629d3b00b400d80de9cc7398c37e4e9b855e355a74cc23510393a5e2e985d50d193a56110879c9bf7108c347868b0bbe192c6ab83c11bf60f0a749cd570ba13a4617e8cba9d1f18e42b14e8d883e3a2e12f87498e920212744cca9025533f604286a30d361a4c3538cfd1af93a06131864b0309386617e81350da6309a63fc44118fd317e2ff8c5e8e073a040b0870289630acc70c436189620d822b8c4e90ae13a1e17e86d29b77054c6dd4dd1825e37447404b2389f22c8a742c3cb17b13a0e24a812a9d0304bc225453f8a7e12ba73fc2ab05f11876082861c9cfb041422184809cf70b9416d4e79888a0adc06e4e77855e038273ac2570a5e06446614e738c0e04e42574e718cea09aa737c375074539960988e3b0d861adc7324e6d829e0acc7158e63805a369a71ec43d1cc518762218e3c8c23121466445398c22187429c4e6b8bee0c42734c51b078d399e0988e6585fa34ba731c0bd089d398610688349cbf0bf409889169ca701247294e5d8c9e17ea72dc40902a212f2721c02d03952ad60a18ab48e07062c05987028e1b122438641038206390a68fc4891a3e389a133c2d104cd396636a8d7c9caf0a6c14f81c89cab0a8414d80dc839b19240e64e53848239460a780909c9f0a6c14f85a30b5e143c0e44e4d808603fc05c80d8855b040c15689089c9707b40f282da9c930bec1054e47828a04a2722c0e905b5390e1578da69c77058471d4cd78a5a086c66b4e41890e3892344c4d70d1138a602281ed1c5138fe01681c29c7b0acc4844e3b82622c7271cc3d5079628b2709c3d51c2538ce2438e3299f70f2c51544d1987e050c2048495106a33ec2684e3784820acc0a783629c6b0acc1af4e33826612b2718c38f09da0632717c0bb028a0362171c2e30e46)))) (q (q (ReplayFast.packedGroup 6 0x17c62f8865494830acc4254a37875a353a517c78b13c9289e31084b8943313d424784550ba2320c6e5805d18c5285e326838109bd06a61f78cca834306a400281a08ddf0bf473381910dde362a506c5ad0b521282501c037141d1cde29681910a861cdc10449ff8b3a16a428a45078062066c2d685a90a0e3a920c3c14f030d25ee28b830d0176127c3904971859e0b040f8496f908a2e42448c6dd0e511ebe24d8c4f156a05a444887ae92db15bc2b481dd0a4124ee10c8a0e926f107409e89e2817f1bc46588147017e3ae241bc12f106d21161ea8b80906f1d4434d8dc49063086c660444188821b9a0c3c40b048e061a3e1c7c3026e3732306c1431a6d182e1738e228b2f182c2cb860c8faf06d470647cb866e0c9c4bd47858f0a211441884c90f951e163c28837098a1f5a49ac93512da24dc2648970926b25bc49a84c3127525be26284c712dd25f618c8333065625f24fcc9e5169e086c54c49f7815e30924e2c21d138927d60258e7893df0f5470a47fd80fe1ff24f6c20f181d1426285850893d702ec66d48b9881622e221dc49d087527a60748a8a93cf026c51b472180fe1c8238ec0030e39279602883d51741278e6c382970d3634224ebc6a7110d275601e8d4a93a7126c0ac8126939f10743538691001635524e6c079135a348c0da80d6938f04dc20f815d196e1a6c5d4800100062bd24e2c22104262dc24e1cb9f13830f5402849bf82860242284c1990a3214224dec081016126ee122855293730e0c13245f38ad20e0c2f9438f871e199a4d9c41f1b0526be1108e8a817f017405f83c101ea30824d6c01919b126ae2f7831293532c545bd816515d1269e011801b00e9263e332865d131d09b61c0826c934319ac4d2491785020bb47374915807a3bac0444709807a1c241db408d84aa023432044b7892a051c25b46a59ac604f46b9872900021a945d44307893e0c1a489c4250ad923b6115825519f9184e24d807f0762184a475cbff041523a61238904886f125c24c83ff084a19246b285530ad2186c21b48b9848e226e3118d64912305246fb450583b21414290488782ba1aca442c0870d461a8427087271972150a196c20f1ce90c861968321110a244c18c8914910b0cac18f89168cc7198c4c386651341198e331866f132114d60258c808a1314d428448839cb21aa2440c4070c4235923e1c13701051ef609a822901111eee0248d02849b013c12647a1913609dc44b46dd8d7e1b74620476d8136287a3b5c37906e617ea2d3c2cb057e07e42d34761888603823a7c2390a251cee2128a608e3f0a7c14d804b0391169e14f829b009209140e1453f8a66101c69943e785960afc14f83e68a6304bc3dc408d811a09ea257c14f013112b62a4851487cf0a6c0fc81c287a323ac045888286c32ffc66b42ff917222fc19188ca8137165404d40b58646362a04dc9ad013602d20c5c07d05fd02d605a858713cd02d605a836102ba04bc70e818b07ce0f446c489b087cf083438f83e7044227fa1f3c2311d91062e05a8361025e021c1e8841302ba1a6c353809d009a1a8436282c9059a042c0b5804307ce12b4144807701f6109c0c544ad8eda1da439d43e78f7a1eec39d43d186c2057405a812f0d36104c353809d009a1acc3a88e1d136617444dd4361816a0d841d7805507ce12bc1e889ab095a26f2257c3e706c2015405a84130a621a6c35384af013914c62988087025a2762257c361079227ca256c413053a0a844ec812d010e1a6c35086a70e4e02746aa8159095e04ac29f876087cf0d8405a820d07a208844de871f1d910d861b083e706c202d44ec812d0b4e1a6c3538587095914fe24184ef0a7d12b64de804f1c3a35540ac84ac8b4f04b46578087137a051411989ae8a6327d469389e90e3e08d410687a113d512be14e82a11d0512b614e82a113ea169c522436184de0d840098a0286c316bc2d1850e84df33ec50d40b7846e1c7a05ac0b7016a09bc1b089d907cf0f6c4d543618286161c4fa426f816e02d4137814313b109be03e804119aa27bc1e489ec816b02d405b82c9059a042c0b5826e85ff010466a426f8b0e057413780a507b626f2137c0470b56168c14e829b110e22147288a190c6a0c8c44840b592c202d2088c0a50e8102d616482cd021605ac0ae829d139e02d44e18a0105fa02a444340b585920b34085816b02ba104c14e80b5140202a44d3876b110e329c08881ff99921aa205ac15305920b34085816b02ba219405480b505160d8421388f0816b1c7c474821b1381026e4d682c9059a289c298810b02d602d44df826f140216c44e0815d0826042c14e89cd09de04cc04d81ff05fa270c11e87bb1406271c1e489c483ff24cc476823d02ad026e243815d053a3bb404d8adb0f861aec35683e703fe028204dc20d090e04cc0ae829d053608040fe8cb701361c8c1c48ea3095d09be05a89bf02ba104c16482cd0596042c0b5829d0152269c3b58887194e0bf435889c3047a220410081fd110609bc29987c7139a121c1aa40b585920b34085816b095a0bfc50089a9016a279424783d113ae13d464142ff895a04bc16482cd021605ac209815d0e9e0bfc106823d010e1a6c35386b50ea21acc04e800702260bf450b8d7b14190bfe38f815d082604bc14e89b90d361a9c35a80a1013a094c026800705fe) (q (ReplayFast.packedGroup 6 0x11d44aa458b80360d2c113834d10f2233c25588e0844f0414113887b0b160f6453c458b87aa089e068801b0566031c449887b0c6e0d241a582e915822f1c04c83eb17760414113839d0b162f22113cb5500262de41138945039e07c2468cb8d041e2d8a456c0410121224e456801b0566224c466c06f051a07d2449c89312a922b600d834b115a04f443c48ad9126006c1a488af044221ec31b801b05663b1a449c01b069a0d2c23a88cd0b1e0d24456801b0566034443d86371d8e08c444948cd8036230c08289bc91870e743a2489380360acc06383490696024443d8637067a2da454f88a1162604bc6c244a7815e163a036c4a700d9223e020890490f7041443d488d839e39ec1c981f290f7006c41582e908ea0a6c15984fb12aa21ec1c98bf9134521ee4b883a89057006c1a5834d01a612e23dac1e511991a0e020817883a70acc0cd81d28c6f006c1a683490aa1169655784fc8b1f163c46841f790f6230c086888e83532aa41078a9e82432b640978b4080db24ac48f84a51249006e17481f700360b3c1d0406b87e20fac0e7406788060ff40e7401b83ee048406982e911f626bc1bb801b00ce06a4067806b0e8a11b4341867f020a248c25c81f900da284c2d2406d83f223f2035c01b018e033c0fb863705d207cc616806d00d606e40d687b5002600ca31bc0cf00362402125c24b013106a606882e9135e033c00d837711f607dc0828c2d12021704706847508da34dc26e88ef11fa284c62b809907d20efc490417b93ca08445554067819e04844d7837702ed006e4d78377024204b40bb817b03ee0e9c340812d133a23ec06982e9035201f431b83fd07de019c04c80150036074a033c0d302f607dc1d38681025a18dc1f783fd05d223ec4ce81a900fa26bc50988931856260c1d3868300ce25c44aa463785d2034c0fb88fb133a05ec1d3868103521a0c41586371426235427d888c91ab102c2a74637818e18da415c2e901a607dc47d899d02f60e9c34081a9018e1a0c415863785d204b403e86370092026404883eb015e01bc03385e312a918de03e82e9186e03442cf80990122066c1f58636905707dc415889385d2284c0fb817b074e1a0c0da8954905714f412541a9825a029c19c81a90ade20ac6808a13080e15520d4c3e91e0905ee09689af06ee267447d81f70242034c1d3817702f6029c25c81a9193618842b7882b9056224c09888d50af604ec54448d582762a5a449ca610af62ca40978ab8905720ac4f2417b935e0ddc0fb810502f52236446813f13c9129e44984a709522652449c9930956266a0bdc12d05d203440578091142605ec46b488d93ca04c45a1417b82f6223231bc1d300ce02ba2c7c12d0c6e163a444c3e907da137a3d3c7a711aa224c261888891ab131426388d4935f0ba40fb83a0933b07dc17483750741260e1748c3703a6167c0cd497b843a38624a9c37702dd076e1ba81db1cf5234e02f84231cd123360cb81c690572c9c41548b1883e14a44d748a1925205da19cc3ef1d9d0ca619488c5064a22c2194c3390652229a445c74d00a11e9e46e88d30992222a3d2c5d30baa1a120fbc12101a60a6c0fb88a10ba61d1423a80cf072e30a433f84b9018e3b644668ce50f4a1e9c2fb80a68f4f1e9c09188fe8f4b03343d248cd83ee0ba445085c101a2174c14d87451852065c1cb8ed90516071c090846d08ea033c33f867901a612e40638105119a13fc4a9850e919b0a1476c8c331aae24a42fb84dd015234dc51788cd11de24864f7893f1779233660f8921027e04c42758b409143228446681f7056e255462b8956914322844a9c0cf051603440bc81050151253e2aa8d8f19c524a61bb88de9247137447789c292432674194898292070efc03048fb8baa0de473d48f186ea175c0ee8e7a9143233445048df8bee05aa466c1f7051a06e446f482b82622a5240ac21f156116962d288fb12060c9c47b45a589ba2a4c49a8339064a253a0fbc2e91802004c1748e0d180216944aa82e9186e167c7068c0113460ba40fb806b0a420ec46b681d28b4b0ba4067882b1c1a300409085a50246268a2fbcedd0249048e0ec81228b4b0fac1fe87eb051a0a1c2a78c2b102a1fdc3da832513f10486174837302422a6461b412383be074a090c37305d20a6c6e183a1019e23c409187310eae0c342d28c471db224840908c9503be17dc545478b8c0e1e2a31bc4ab095223322fbc4f90d0a11b426c83e90f7602a414881bf12a504864908c5505d20dcc1868c470742033c4788517024203440b8829b0b4a3b642fb85a90eae18dc0e981e107e615bc28e492185d20dcc1868c470b3a0a6c1d085a51db217dc2d487310c6e315413e81db1932074c1f588f58aaa143a442c2330c0e2212478c37311e232cc28b48f187ea0fec4bd48ef91de23c449084c9125123c626384c5124523be47888ef098623d254cc59d061923462c78877094a21ca2c7c87d11a2129c46d45798b1e2dfc2bc8b768b1f163c2bd8bc095170dcc0b94637832e18da2f1c1b31801074e06885e2839f074c0e7426d83a209b24e6c079135a322c4e6478782c6121420984ef0d521cb43c380a094c327045b6497b87da25ea522c0810159278e20e89e293671ac42e74341807a0d02008c6d51992095c0088d808cab058c4d9460b836a182a0e7c1cf0065) (ReplayFast.packedGroup 6 0x18d620e848519a116c61d6835485e70bcc2d8462f8bd216ec338862e8bdf17bc31a460b8b7a143a2cbce29005a040a174c1ed008a01e44d382e903850df633f85b4854b165c6d682a4868f04741be834686af0d5c30548a180862732446c2ed050e0e8a43bc2ed050e0e821b4c36907210d26172834907410f1e6ab83c690eb0b941a483a290e71bb470b41dd8ad207742b7482b807608b404247878a0a14841da80328abb121420984ef0f0e36642af855d099b028470484cc840b08ac12a88ed0a5a0014000820517fe19023d9c03f141d16c60e885b08be317c452841a98c5a06a22f8c3d5149d06a63e385f1035112f624984bc8f631a8c3688a0e8f0b14646f443bf8bb2175c1df4773858a0b040b9476785e60bd423f45458a8a151c202475f829e37da3aec72b0aa91d6612185348e9f11d403b461b8c1e186c2b5472b8c2e18a42b547198816011c0a18df90dd202ba389c21903dd1bd62768d948de7142468a85b28dd308fc0bc469983d6269c03c80cf03851a560a384950de227ac0b9466d899a094c31c856e8c6f0b844b3443f817a012c0a982b3087e037a304c7510e4517c61ff8d451a9917b602f851b0785179629988248b6b0bc437545b1870239122ccc49909b10d661ac8c5a887304740b640f781ee36e21a3c3470e550a9e2da82a70dd21a5438c87590872166430445af8be231c42aa45ab800a022204bc155012d169606c80dd0566055a2c7c74f0a9d105e297841706a912e6294841f06a9129e05b809b067b0f644da40d184323a3205bc76d016e35ec67d40b7816e026c06889c9031628aa068c09b067a03442d881eb008a393a19ecaf313f502de04d8a35075e0b3406882c902e6026c2d785ab0b460a7414d8415094e27740b189c9016e35d428a89fb13ce086c49c823b00a224f419e8ed30c69129e04d89dd05360a8402a8d550d521a740218a011caa041421a80d70d4a04b46c48a228777300c126436f8c920d8627c875c869704bc0ae8864867b27c4720896114610ce616582bf03f2393a14cc18700a109766908bff18d507de04d8a3883a713a43d9417781362772069c09b1391034604d8a06818f026c4da406d84aa2772033c8bd062e2312029c25506c21d1a00dc01b0566034403683490696019c08280a900a5019e0bc83aa80a7074c033805300360d241a5833d069a034406980c7012205dc1ce858f0532228412e892903ee2a4214cca43146613cc46c425d85d2006c19e834b0692014c0e980d1018e22bc15988a1142a0d2c43387650ece22320bbc01b06920d2c06880910566034c0e9806700a60d342c78177115d074e033882a824700f412e83b6821b17ec2b5406780ce01b409181b90755019e00d8349067a0d346c78efd00360d341a5834908e2043409181a91b1e20a406380d100ce01ac31b84fd11f611ac0b584e280cf006c1a6834900da048c41480c701a215546b2840307fa1404033871308d6041448181d283e3126c77e412380360cf41a580c71252006c159806d0b960d241a683ab1dd2006c1a4834d1b1e20a41a5806d08e20acc14c810d07e20fac2d288fb024607c214cc3390f8e0eaa113c3eb0aaa14520f8c05312ad06a619c87c6821b089c08681a903e212ac33d801b08e2014c19e83150266252c4cc8299132e1bcc478875f0d3225d2113c01b073a01b40dc810503e907c600d8053067a0d344c2867b0036014c1a689a50352043400d8395073a196c18a836f0bca07c41dd875f0de604cc14c41f18ac201b400d834d05d2089c4bc8959037207440f8806f11c5089e14d88f117f225220d4c29b05d2006c1a58349072a06a447b8bf9121906a600d833d0696014c48d8227035223c447f422785360ba400d834b00a60e545fc892c835307f447c410d821a06a4029801b06962402086c1a908e2014c0868950835306a400d839d00da0d241a582e90372034406384fb094e01bc11344a783e201ac04c8176821b006c029833d069a0c540864227915a05da086c67b0cb613e44a68227021604344a9892e844f257414c85e50dea1d646b3895a8353006c03682b301ca006c15980c701a20e741a482e90352233408281f10ee21dcc0e741a980360e741a4810501622252029c47500a505de0d4821304322d22029c01b01a60d2c1a6810500a6230c25340538036031c1a5833d1252014a090cb2d1581014e2f680530536006c1a6834900da172c2e980d3018e0acc23688d7020a0d2c25c80d1067a0ba40bb866d07d20fc41f684db0242089c0bc80a90f4e23ec43d81cf0521089e036801b05660eaa090c3e902422a0c0488bc5044e0f345ee466d869a172c2e983490536253c1d5430b86f20c2a2f6c0530536006c1a6834900da172c2e980d3018e0acc23688d7069612e406882e906ea17b403e807f07e219b43d88c3d0242253c3c289ff0cf20c2a029c01b00da034c2368105119e235402982b3015203960c383aa80a70d2c1a6886510e621f443a887701ca13142da805291ab006c1a6834b01a623542c745ed86ea076c2f648d7876a0fac4a7851491ab006c08288c3015d233e00d833d0696031c494489396ca086456a487b86f219e41d4406d81a601b23dac0450f6918de1bb8379072a16922c5c9ef1285089e1df83c10bae02bc1c98d5680db162c113801b05660d2c1a688cd00da))) (q (ReplayFast.packedGroup 6 0x3640da84351dee068460c870086d3307c028432382923c4a153c025186905f60be885310b109de15f82c9124506fe0df8847098a1f620dfc1bf0f9a130c3e441bf898e1324419418383060f341e48a7c830729dc1eb8bd682fb21340be894f094e09c416482bf0306168c2e183b504f21fac25687f88307253c14e88170baa17a43e5880b0b860ed433986751082208c2138279062e01443f587f90c4614520bec3fb076a0ecc0c183230fbe12a40df8823105a172461c84710f4613e40be8efd02da1f4a0dfc1830646208c0df8183064612a442e892504ee0b7c2dc8315054e1e8c3bf83690722200c1b587d309aa27a2153c2df0b720a8c1538735095605f43db87d309aa10e213bc18306461e34138827704f21fe440187eb03a206dc257806f1be912be21a87a302fa1f4c344847c86d309dc1b444a9837e060c19184a9104e270418b8757103112a619182a30ae62702191c67b012621720c1c85d108206fc213818300a20c8c4614183884e24a4403868f07f60fac1d8839d095e0d3c25d87b709522f4c1e6818314f204143d144af8f1a0fac00e84af015906fe40583b50b9623d40df851291eb172c1fe83eb076a23d24adc07712a70784084495187960f545c1494f8b8615624a6c1b70aa9248e2538271075114560db8514895b06dc256487b86562982431c5e90b7633da430c2fd163100ae1a983fd07f60fac1da802b07e60b4c1b9837718da364242dc5c50ab121561e68a7a90a70ed41d888390a3915862b0885a90730ff400e802b004a0fcc01783b103ba1e1c2b4422787fa0ed43f881b90b96089a3e5c3b507660a6c78645738eae1f2c2b948058ba61754343425784ae097c57542c5858a373a3fbcbb7079e2f02344c7df07660ec407a846109f21a223f7c0930fde218a17ac3fd07d60ed417a85bd036e23d23f8c7f70a831504428478d87620ed43f887d10f191fc647f801d004a01d2262c4c510711f2e197831d10091cd640b873510150bd61da82f4821b0de408643dd825e0f723c8c0b910a5105e1d7841686db102c1b6478986661f2a3c2c66513411dae21187848ebb0bc443d474f89ea3b6a381c0471c4109b6141826c8bfb129c3b6437d8b760df22f6c4230bd917d61bc8e70812717f40494525825e1c0a21bce971bf50c9e1f6843683fb04fc6ed4093900e024c49487df0fde024c430837903fa0ea416183b50762148442c41fd81261e44049852510061fbc43087df07fa0fac14587f90aaa150419385f503f9149604987ef10c20ec41da852510b117d61bc85f506260cfc4a943278eae2794193881681271f7c17885d30fde024c3b583a505920de42b585bd10a9024e3f7809310aa382c3f840938fbe0bc443d874f029e024a3a7c7df12460bc443d85d3050e09c4253875d129a1d3c054860b0f111d3e00e80250e9d2536705828d0f11248e40387df05e21fbc4a7887b0ba60de41d2828704e2129c3ae80311246253411a8e0b0df9248e403866910791f7e4a88923103e382c3ef494f8cd2211a3f7c8070fde253a086c3fd07f60b4c1b9810c929f197442e47ef929e1fbc428494f8cba201a491c923129e256c3f7ce0b0fdd256e4a7885092b300740178abb01bd254e1fd802f0252250c0934951924a201a305c3b50c15253e33588069247248c403494d876a16f428a494b869a30724a4c3751d75024e1f5801d01260a2c04c494389aa1962143c287100e24b62c28591177d20566f682211029233e02882fd1655230e3ab881690930ff41f583b50aaa153c12182f484d70e1413547e7919e097c12b8ae88bbb0b0c61145a38752208a2c7c3b5076221243e887e4850f201c14385930b222dda2acc5d50bd215aa0fec1fd102d0bd62de8512850f0bd414383b5076214744244287900e0bd41438ba30b1e00c400e85588b1f0bd41d883b50a3a2162143c3b1076a147446185490b7a249414387e685eb24b41f983fd1b520fac1da83b10e8a168c4a182c305ea1774290856b129215a42f4858e92930fac1da83b318ca144c5cd494387fa0fac62686eb0b7a153a2d1c2bf0b461baa496c3b1125a1db41f983fd1b5225244a5894311c5252e1da83b110b21f444aa4949900e0ff41f58555124a0a2c3c8494387fa0fac1da802b07e631b42f48c68925b24b449ec5d30bae2162497c109196924b63b6875c925713c42798bba8ed70ff41fd82f10ed60e92494c8410cd22172492c823124719ac42e492182c63522102c4190409247e35486b70daa3aa248dc2fd022d243610e8e02920301541a04807900e24041d8890387aa2ee2480c3cf100d203e2ca896e900f2f0c1d889008ae7201c191880e85af175c16982d70baa15ca3aec3fd07d608f43ae490187962f6a369c6d30d9523fe1d8858a91f7170c28748f9807a08a4639808487bb003400486b50d4e0f7247bc043014a26fa429c0ff10a5079e0f38bae837b06c40de803291e301fc24a844c813b105402a8163013a23be6ae8b1c8ab3382c2ac48ed8886101c71e8e1b0dcd0f760ae83dc81870a840618dd6908b164442248e383ba31bc2b448c58bae2312470c4971bad235e24c8dd691ab375c227cc7f089d233e5bf825515fd23362e98476918b174c4ab4523859e14841c145038a42148c2818653084a15ba461c5130472143a45ec05b03be148233fc2630e75) (q (ReplayFast.packedGroup 6 0x53c72982b300de03822c7ce7714110dc621283708af3011c37480af1b2514ee212853a8ae712641fd456b848620722b0c5d501763a243ab8c39197a10ac759455d870a2bba0edc02300ae076c0e14559831e00ca2a2c49b174d14ee24c853b07f50b660c78e4885a70b64169816b0f3502d610d80b48a8313d426d453f8d6e1b5408b451d8a6633fa28ac0a51a71143e02088e889bf054432b44d989d639921c7c38f12de0e3453044418c4e1102269c4d307da37e2269c143017634ec43e4149814a0522267c2650309052611d81491159109e0a180bb13d6109a264c4251b561e62262c0fb0989043e00c810e898f109423484c2898b10d4381438f87160e3a261c4251b52305c1fd44bb846a3a9a0dec23d0c2e359200ec01d037912be00e8544895b007466f44ab803a3b5a07bc01d01ed12a600e87ae839f00740e740e7803a039a252c01d0bc511ce00e8d4288e3007429f41b3803a06ca234c01d0bd510e600e8d32884f00743904405803a34921fec01d18210cd600e8334837700740dd43fb803a1012062c01d018900ce00e803280370b5400d884a87e7085c66043eb814e2c92170c2e11a09080e12a811b85fa12240b28d310d521adc36a820302350f2608287028407003410143b599ba32ea0d0c32f03410c462fc831087671b544f643b18862375a1c8c23b12090dc632488e286d7123c66342f58282324a05ac52d03221ce436686d50a8602d40d342b98eb2075437e42a7815221a20e3c1c7038a06642e685b283ab0754637428789120594267872d0e661adc358811b000e341213fc151106a01f424a8277803a02ec0238ab5024e27ac0b9877301d203cc69682b901ad09b633088e483bf05446a8400380aa106457a80031a95076600e8147092a02ec69d89eb0de2102402387210976134c3b98ee702e5043617381b9180100c600e81d903be00ca017c95518de255a015c12f19f2221a012c64b0add007608683b3006200ac143878d07fa0fec00e8025005e0ec42e985db0bbe11d423486770cfa15ac2c58853107217ec03b839106d60744136837b1875099e01a81bf827a2482086c3b5076221643e887ea812700ec6a4403184ee00ac14382f70766024c0df85db0ad600c4323810d0d1500c61da83b104ee0bdc1d9809300560a1c0df85db0ad6099c28e83910b160074012827f006201dc17a82a706e21f9c3ff437180561e3414487f10afe2efa018c78d00620094037895284ff09dc17b83b300560a1c0df85db0ad6099c1d8858b0f1a0074012827f021201dc1418b7284ff0ec42c5802503a230d20dfc3eb00560a1c13b83fb05ee0ecc0498371005609fc42081bf17750ece01583b114360f3c50f42f78bb22332049c0930ad6170c2c74093876600ac14383b50c360fcc13b878d07f6007401283b10b3a17a42c5850f1072214c17b847900ee0e441b5826d0506024a1c8c02b07621fda1b5c56110010bde1d8858b0f1a01bc3f2427785ee0ec40158277143624f41da801d004a11c42c7858b00ee172461782a70ad50bde1d8802b04ee286c49e801d004a2ecc2c5827f0b7e11cc2b58077054e161c5da427f884e210213bc78d076a0ec413f84730b1601bc13b82670a3a255a13bc93d00561db413b856a84ff0ec42c583cf04fd0a9e015828707fa0fac1da860f0aaa153c0db851284ff0074012807707d624f4015828707fa0ed450f84450ad609fc61785130c1e253213fc02b143e24f4222856b003a009403b828704fe216c30d8bbf107200ac2ba8bc084ff0fac015878d07fa153c5df87f1051215e4133c02b04ce0a1a13bc5c90b1d099e3228838844f058c2ae41bf905a129442e418386f20bc433c83a482fb07442b6409389be099c230402b82fa1e341fe83eb003a00941d8827f012600ac0df87ef0fbe0a9c3ae87fb051a01dc2aa81830c1615020dfc17d0b7600ac13f801d004a178403b88fe805709fc0498807044e05f417b836b037e09dc23a846d054e1524015883d0cde207a153c78d0fde1f7c145875c84ef05f42dd85bd10a106fe1b5817d07fa0fac15385bb0b7a155a015c27707f60fcc1d883530ab20e9470883a709b200ac0df8d7507220f241eb8a74872321545ea436b84fe05f41b583910fbe16ec153439182fa024c2e983b5076609dc2d9860b0b7621421b5c59d054f05f417b86eb04ff0ec40be8cfb0ba600944f7827f0c360a9c61a82f502f90a9e1d8817d19f6174c13f861b07fa0fac2a7427f82fa174c1d88cfb076a0ecc2ed85b313de089c3c68031003a0094778850f054e0dac32286470fe2147404580ad051209fc4ad436b854e0ed40be83b10bb6143c77882270f1a20e442987f11d0a022c2b080ad04fe1ffa153c3b113de1e341da817d0bb6143c01286711072214c7428561054e02b461a82830ffd0a9e3c680a504d21ffa113c22712b205f2113c3b10b1605f42e9829b076a0ecc1758391044e187c626422786d60a9c082878d015a007401283b100ee0a241138ef087230dac0be85c105d600943ad8c36854f05f42e9829b076a0ecc2e085b305d60ff41f58391087230dc15381b90e8a183c2ab443982fa174c14d83b5076617042d983fd07d600c4395855717f606e437e439182fa174c14d83910e5621221c8c0250fae30d21b5c01d07d6026410682a3004a00bc1d8810500ee) (ReplayFast.packedGroup 6 0x18f615d869a833f048c6bd819e89df094c577419f8826067c5608b9d178a2d54116813b02c600ec6868d48833f048c211805b033e32942248a9b027a278c5ab419f8246108c0cf813d0076020c34d82bb138608b431e419f89de048c211805b194a11245588ac3027e058c15d82970d821b2c3918009000206342b88333065e067a2a0c4671949083e3b98e10824702342a086e316ba2c045c1820f04aa048c370859304f62f6c1c588b900a11b860c8820f0dc21b346068bb2824702345ae81911596048c3c68b35025e33845d946e3811a15042dcc3d50dc515060468d750f462d745798aca82472d74565803b0432014409d80890d461a6c34986b50b722cd45ae8acb00760864028813b01121a8c36881911766048c0d384350a811e8e04687a307aa2d423d1caf30f451f9e77b8b508f6f00ec48a81a7086a31123d1c08d1aea1e667098abc8f1b0644107808d06462ff4565432380820c8a385c6a30d361a4c35a85b88a0f141c250842d11a5178e28b85e28dc716545ba45bf8b2a2a922ddcc6f030910462088413160515360f5804503b624ba1fdc533084a0c9c1fd41f3807a25ea060cc95018200ca0e7c1cf03e50ff61218c5081d315342348c5a813b15446668a10811b0274074823f106a0232074c3cf01d21e8a154c3b91c2503a604e85330b761e6404e80e9055209c42fe808d080e0ff468340e9879e0144154808d01d20f3c3f3874d0d521a7435b8d891656399c5de42a9813a14cc15485bb904a0232154c2a90119150605d810500863112154c2a9079e15041e987e31491070627681c08a830aa41e78ed51d6e1e641e780d91d5e1a6a154c08d079e01442dd8a8f162208b401d874d01121a6c571870b0d4e106402a87e70d6610942478159055211242a042b98832015415c45bb879e01442df8a9d150e085c2dd45bf879e014409a8ed5079e036434d89d70f3103666e0808900762d4a04ec0d9013a023421cc2451069027604e87ae81b3023404e83cf01b210e42038a8708e609fa21cc0d9079e2bac21c809d0f1a14c6057874088730364203809d079e14cc3d7807d008210e44748ae7160e01441088ae315ee064473386b918190366203809d079e14cc06c8aa700fa10e413f83cf01b214cc203809d154e01f421c8b8b00aa2c6468286a90d6e1fc402088e91cce0142287c2110dc503661dc80d90fc6162a06cc4070a66143c0fa80d9087201f4055876e81b3143c0fa816d015e21fc0b180d88a1f101c04e83cf0a66143c21c807d153a2afc10785308a1f02741e7850f16722b4402087e711d21aa402886b70daa16fa287c3cf0a66058c35986ad0d8a143c10688810f6e1f1c02847b784462c445b381311c61143e04e87b70a1e0f3c54e8531157d1ede1e781630d661aa435b80510f6e2cac46781311a5d1ede1e785310dc7080c5884531807e1eda04ec09d0dc602341e583cf15ee14c43f18b2a8fef101c299862d048615523f9cc8d1ccd0ac622282b101b91f966aa8bbc898714ec261408d879e02343f247f1879e0f4c52f47ef85fa0ed206cc3cf07a629ea046c3b90b1602343cc804300aa10641e783cb00062cac08280d900a2243434d86a718121acc6aa825302b22ef42e6c5cd04e5036605d813d028a12c406c8b53086a00ec6b98d4913a62ef23f5c165076902361dc808d0b151f9e02a83cf1aaa221c59c408d811a0f3c6ba87a2811b023404e42b982ba0ed209bc505057102761e783cb16ed02560578094811b1e6404687af079e02746878bba813b1e6404687af013a343c1e78b53007608943db409d8f3202343d783cf013a01440a087b8813b1e6404687af079e0ee42c583cb0f7204dc7628b2a811b02743cc83cf07962d4c0c380510446015420c838b011902761e7809d0fcb0f2c5dd464198ea31f204ec245081614cc2a9850b0a1a359469b812d00fa1e6402a8419079e0f2c50f84c70c822ef435684e902c61b1404e8e3100a222e45e147df84860e9a3eccbfb0a25141e2508507086200ca2d0c18719cd144e50684a10b42144a3e9c3510fba32146b247cd98de1e6a3e5c0bd017612823e4c07f017600ca3dbc0550832190435486cd141d1ebe1e787a38772384c55f479b937215b23ccc3cf07962bda3c6c3cf07a629222c7c04b01ba3c1c2c7434986920e841788787839214144d1477f84222e223aec64f1c7a375a3acc2cf18de0e0a29bc53718fd1cee21784608e73161c53647358afe29ba395c59514c11c862ca8a5c8dc70ee42c546198c3216cc16d830506c51a2613880b703d6011411a839d1d3e094c13082631afa063c0848dff1b4519ee11a8e988cf330bc74e4677860a17ea1fbc23507ed19ce74e86fc8353054c0d443fd87fa123c21282d311d90ff6299840707fa03a2337c5951089198622785b28caf101c37143f78dfa054c1598e9c81e718b40a9824305660d8c1b28373062503a6299840700fe12540a386f101760fec4f5817301e603a407784b1003a06cc69d83f68c8f090c760451d880e147230fc4871ce5186e00c896a8ae714dc2b9460b89fa11ea2f5c0310f0d178e17e87f28bc313ec51345cd8eae109457745cb895a05ca2e4c5330e7517061ff873a83f702940fd45bf842216e2170c05505c116ee098815d110e0bf429f86a88b73057417e8131022d168e2ca8ae88b3b))))) (q (q (q (ReplayFast.packedGroup 6 0x162a100c7571c3e0c32092c025024a0802133c5c9107e2c8a0bcc047028605e2092c0d901360436086807d084614cc6d4840b047e34d46c784690aa6170c31883fb0286144a086c07d084614cc6d4840b047e34d46c784690aa6170c31883fb0dd21c6c00a85130b86108c6d48ca909fe20ec1c187310bee03d409240d981b204345a98025021a03641ec8a5881b30434012808d01b2092653983d9176507f66548d34833f22944538317115103660868267050e04340fe88f1165604bc143810d03fa067c2f28b77044a009453480d90d461b44501419f807607f44788287021a0094028822d033e07d41248b2b15ee2ddc5de81351b9a1ef20cfc2710bfa07f40868051045a23c4143802514d22cac57b81350322036434d8c050ea2094c0cf8bbc83fb04340fe8267850e2afa0fec02503fa04341438b7714d208943ce86a30d361a4c3538af7009e301a0fec287021a2afc143810d004a29a410c810d050e009414c8af717761e74351869b0d421be436285d104ce00845e181fd16560f745fe41fd893604f40fe8051047a05141534299821a0a1c01d80850d361a9c57b804f0fc90a1e08680251bc2086401f87b11b8107f630181fd071a056477f833a84cf174402e84550a6619fc2a2816b1645092623882490fb508061ed81a587aa1c820d0c595170d067e2388027084614cc6d4840715de15b4327851908821982086c025021a0f6c1ea8a56831b013c133410d95e60432091c0b109fa2272086c3db004a0f5452340e3927e00960918025031a23c4071807d1aea0104474847100a204345738b610a1e2d1a086c19f004a038c020818d11d2014409188f1034204c40918025031a23c4071807d08e2067c0d0803f008223a40288d75021a2c1c57582230347283c35c8e66821b067c0918025031a23c4071807d08e206840b6804111d205740a881051d7a23cc0868760834300fc02088e900a235d45718b1904460e2c12a8a0f06b609ea0cfc123031a23c4071807d08e2009402088e900a235d45bb8bbd16a62bdc59582230405038e091818d004a038c478819f1115038e0918d7b01c6048c0c688f1004a06845888a9d15ce20dc5b041a181c6048c0c688f1004a00fc0d08a8715c62c1c0d180510bca2bac6e8800d19c1068e5718b07150e1fcc4b141a1824606340cf8123004a0634071805111e2108c02d8ca5089206846c48ed50d461b443d941a1951e2b4420e82fd042e0a1c08d863909dd038e0718123031a23c40128b2b025e2afa071c0e3004a2bda071c18d034211c40d185e5015a038c3b7825510be1dd20d1c123031a23c4012805116562afc5a5870b01b106860128b5302460634478802515ee2cac55f8bbd00761d4434d8dee831b048c6bd81a1024614cc0c6807d08163274211805b0fb2329421684a108d236ba0c6c18d004a048c0d081a3160a2b3c59b88371af62f7a0d1c1a1031a009409181a3034a2c4457388371af62d820d2cd7b027a00f42118ba90d461a6c34f86a10da21ad438286c5076e10d41008ae3160e112c2748043001a0694292420197521a6c35a86a30da20aec59c815d07ba367402181050166069406e41a3834206341d680250246108c02d8533153a2a3c543803f1d7a3c546bd80ad05062b4465282bb0ade107427484490d9618e468f8297050e002410081a28337066c07e41a18246108c02d853301fa1b6c3b5819a831b009409184230a660ccc03e840b1aea32745bb8b5315ee2eec241818d16560a640d083238266057420e84e9010638ea0c6cd7516ee102c299832308e601445de813f04460e2c0b1841d09d2063436386c10dca1c44336827a866700945a981230846009455f8bbb15ee00ec5d4863d034335ec5de4115820a1eda041c6c30d821adc3538d9e804b0f5401280831aea168a041c123004a020c299840b00fa3274238804111d223c42418d7500b63294224859516f626a45308b15022a04c439686b702a21c5c6a8408382460094205807d0082016c0418247064635ec2998c9d08461f642ab84690a0d020e09180250a66102c03e8c9d090635d402d8d7b194a11240418163022a1cb439987d50d9a1b242ca84eb168a29845bc813f0ae2063419981a0822b104c0b184eb0995020e2ca8b7a804b0f540918d7b022a009404185e50b45020e3718115024600944788ae515be2bec57880830076374411686a3001a1b440d146e3822a2a120f3c4fb086d04561ea81231af6048c012805b0dc6048c01281e711e204540418b0f025e2d2c043411588261a6c35086a70d6a1b142c8878d02ba04bc3a88b4d179a001c08a84830c551e36478809b16422cbc599816309d6188427d8ddd071210da041c03b1056391c04141e7824635ec091802500b6079c371c5e5015a312a0f3c123004a23c45468ac31562057409887511e2a3af436080ad051207044408ac8833f1794090c0ad1e2900961ea8025150a2b940f38af8804b0f5401240fd80861f22012c123033e35ec04d805b004a2f145608b55144a1dac65284510dc604b40908043020a02ec18380fc8dc700ec0b184131a92002453240258846016c652844908b2009409e89e316ae079e01d8ba90d461b4449d402580b632942248423077e17b4209809b0a662b0c0b181d30e66164435885951592299c5518253047a00940f346e19752) (q (ReplayFast.packedGroup 6 0x3246ab8157056e01fc744801d1d95047e04e80370172055c01280cf084614cc6d482af1aae035406482b7009601fc08f8171003a154413286f30bd22bba067c2cb019d04860ee80cd84ca15ba033c2ff00ce0c7419788b6817300940258037084614cc6d4809d02ae01fc05d8171019e02e40668c9701b903360ab80bb009601fc0b885090846099457787570ac236442e28dae8173009404e803702ae02ec025807f02e2033c21185331b52325c2118533006e055c03f8025013a02ec0258171019e36a42c780cd0171033e15f81f90e3d033638a8c61097d02e62118025006e055c04e80bb009601fc0b8826515de02e4162817309aa135c23f40b9804a027413284230a6636a40e280b91c0a172462440b985f2036201bc09d0242027401b853308460a9c01280cd056e36a428480b1036202c414d84d9019d00de01280cd084614cc6d480371d7a0abc14d8d57009606b472581b501fe154c1f880b9095a33a201bc53308460274066829b004a0abc0be80b1006d05f6162817d03f100de01280cd084614cc6d48509006e06c605d80cf814e21e201bc2af0536355c02580cf036200dc086c0a710cd033e3e48033014e1d92066c249004a108c2998da9019a012c06781e503da043416d82a11d85043602d810c819f012c72b81c9005a065c06b81031959033621185331b520094066804b1cae033a124c2c1059e009404e812104910a9e1c283810add092602581f918c207240168e9d0a82035a0becbf902f9043605c845901fe03bc07c40cd804a012c04e80b110f2029c06680bb01ae05c461640cf839200b40cb83d6813b108c2998da904e217f401282390a120694265815700fe02ec0258171021a035406782b7055e32a46ab84a50aa202741c18bf71a2616cc30787450c15043601284cb02ae01fc05d81a5084614cc6d482710bfa04341998ebd004a132c025823904e217f421185331b52055c05d81a500fe043419981c302e23c24012823904e217f421185331b52132c0ab80bb034a01fc0868333049204b405482910096070c01181710a1a17442848ca9095e12fc2398025086a0694028823908460f0c19d8567062e13fc34282a689ff1c246f0410d804a132c0ab807f009602ec0b881a504e217f411c8db7021a02720d2c423034913ae054829489b332a409344cb88460694012824900a2108c2998da904e217f411c850909de132c26c8037055e1d3428b8d570366210c3d587a906321eb44a586750c86077423344d9804a012c11c82710bfa108c2998da909de035c2f68c968997009411c82710bfa108c2998da909de012c6838db707e2132a239c43d1bad036e6ab85ed01b63292237c02903850fee1318aef0c96316216ac04b1c860fea124c249004a108c0d2851702ae029c2998da904e217f411c847309de13ac16a84d900b607ac2cb879108de119c756802919410b56012823904e217f421185331b52069427786ed11be0b5408644eb82da13aa277c04b004200b405c8ed903860abc16d8ead194113ae75f84d984e217f4054876508de0ccc157829505de369a239c0250096108c0d285331b5209c42fe82391a0e36dc1f88473099705c4086846e88e702e476f446f809605c423341a5804a08e40d2829303d602a2233c2db1aae116464b80f887f7012c6d38d7719a6037a1dbc45509c509260128249076e01fc21185331b5209c42fe804b017605c41c18203004a09c42fe84230a6636a403f8249076e02ec025817107060ccc11c81c30623008c2e840eb862203ac3c4897f063e26021eec07f0176012c0b8803707af325c06b4383817608e46db8382876f098c0b485cc87073b4404e435b87b60f545384337931e1e144c8433383d2355c0dd4249804a3afc124429384c60a4a188c38912fa03aa124c3db004a01fc02580bb02e2092421185331b5209c42fe82390a1202a40d28311066e108c01282390152069402585331b5209c42fe8509192e03744fa843d0b6629ac199833b884614cc6d482710bfa13f4231860f0c8a0f04237805d18510cde15780cf01aa355c16d87c9036606b42a8809d052a03d44a5837d0d0211ea199c4eb062f22ec4558337063e236c39888c0862302ec02582710bfa08e401b80df01ae119c1e0802300ba3b640e14249804a0f6c75f824885272bbc1bc828e84930f5453142039d3606ca0d2c26315de0de4149410d884614cc6d480d904c6157206ccbf71aae329201bc0bb00fe0adc1578ca913d634ec6ab81b30aa1009601b808d01b2009412440d9804a036408681510af10436086818701b1043601b8051004a06945258a7914b229a40868a5f0446080c5288bf30272095436987b2834b03640c381a4854f24ac5e141a581b201f42058d35040600940d28311006e07d4057889907b2233a101c0250e3203620d2c0d9030e043606c82710bfa0432071c23f02f100de01b80e2834708fc41a403781b2061c01b41258422080a01bc03701b2026c09282a70a661ff403e8471004a0f6c52d8a4d14a6136452a403781b20494012803701360a9c0d2403781b2061c06c812501360a9c33780d900fa14cc09287fd006e026c1538471110208341eb859514c22c540d18b7a854f01f42058d35084611c4299823f1aca36a44408c6d0a3217ca14cc6290aad0a1e2fc830c824b03640c38125004a) (ReplayFast.packedGroup 6 0x36c21185331b5200740d2815707323a4a0abc1a5084614cc6d482710bfa009412184ef02ad036e21185331b5201f42058d350a76238468340cb884617b41df80ec806f009400e80db0196090c01b889b084614cc0be86170616048e4a4812081b7032c00e84230a6609c41c983990bfa36a406d40cb804a00741218037113613f4065409d813a1f72065c0cb004a00741218037113606c40fe84230a6609d40be8617009612842f984310856146c0c382b301ba30b409182798f023c2a13ac025003a090c01b889b019625bc2998c9d005201f4055877d0ee21bf432088208363009400e82430a1214cc03f8d350362127424f82031952375c14c420384860a7c15f82cb03f21bf20fec025003a090c01b85330aa60094065801d048600dc44d8423077e05f430b804b07ce375c3e98d35085a10ac23b8deb08f105f6012801d048600dc6b240cb803a061c01284230a6636a413885fd006e341c00e81bd1bae02f421185331b5209c42fe80250486069427581571db2100422e80ca82af108c2998da904e217f40128243034a0ccc275411f94be0f645bb40ed9aae18fc16d4037803a009402583ed0486142421185331b5200dc31486170a8e14d46ec802d0b661144065c43d086500de012801d0486154421185331b520acc02585ed02ae0f9c065894906b61bf401183c1006e371c17780ed05b500de2118025003a090c29983ed006e15440ab804b07ce032c1ad86fd00460f0c1e0833f081602c46d4812d086a119423984630bf6159c322811f112a09d444b411f881602c44b788d9125613cc27f40cb803a00dc01283ed023e090c2a8815700960f9c2f6850d05661424211853306be07f463a817d0e2a30b410180bd019630e4240868709f9080e012850d0096102c1f88509084614cc0dd85a504061a3c32c8569077a1d9a101c4fd0d0e10f461c41fd803a0094159824306be00dc1f6811f0aa2055c02583e70bda108c2998da901921bf401183c103fa11b4235868f0cb238b42b741fd8566012c20585a508ca11cc17c830508b2311a0abc5ed004a108c2998da908160fc41218271034a17f427783330dfa008c1e084eb0732036416d80ed19d100de012801d04860acc0ab836307e20fb408f804b0a12108c2998551006e14340ee8171017a30e20abc01d004a0acc12184230a8e0b5201bc4230a6636a400e80250566090c685836502ae0d6c01b4157803a009412182b306ca0d8c1b98d0b09de0e640b68466823f108c0a28eb313d633cc1df877301b1007600e811f004a062c205807d048a055c6b2842300b6092469a84691bae10b46524157848a102c678411f804a007461280af004a047c286801d081601f428484230a6609c44b285fd1b5211a42d98c69017a055c15781b307f6355a0abc02500fa0124286840b0846259423482710bfa14242998da90b6602f40b88d350856091406e815703760a4c64b4157884614cc6d48049048a3094011805d03863b64141864b15dd047e00e840b004a0914678410d8846016c124804519aa00cc1d88d3480ef0424211805b0492011403b8ca5035e03dc72540cd808a0e8440d8cec803b047c00e40a78642014201bc10d006d0276705878e806f012c06f8da70bda30b40e180230a81007604e80370a66108c4a4881b06360074012804b07ce0d6c0538319038600a418e40a7804a029c18d85330846027401b804b07ce0d6c06489491b5200746b283f104060094053831b0a66108c04e803700960f9c1ad80c91aca0fc40b88949103636a400e80dd08e625241d3864501990326064810c823b1d5c09040378636029c012809d00960f9c08e8037013a108c18d802507ce14cc6d480a70a1200742868156806f032401282af084614cc6d4801d0a1a14246b283f1036600dc6ab411d823a0c6c04e802500960f9c0fe80a684031df413c877083fb0094284801d0a1a108c2998da902af151c0fe411d86360c940758d6507e2363c04e80250096029c2998157017604741004325813a02e218ec0250096108c2998da90a1a14242a384af098e11a43e5847301b90c6e05384230a6636a4012801d0a1a14242a5833b03fb07f40ab410d803238fa053c09d004a029c0868319855e14cc211894907410436012801d014e043404e804b07ce0cf4195831d068a02e418c831b06620c9445f431b914e0c6c454431990de21a418c8870863b0074012810d013a012c1f3833d0656108c299832f01720ca44378871063a21f2053c10d013a009402583e7084614cc053835b038600b40118e9d19a6369a1adcc7505da05f2053c025003a043404e804b07ce0cf419580a707d621c4436827910f50cf621185331b5214342848ca913d60f72086c32b0a66108c0128509003a14346d4854b067607f40db810c83fb01fc0fe433b81360cf43b6419f9192199447340cf819e067a06cc5ed01b10c26345868f0c962c7a100c42302e204ac3ab82010ade0c24132432f8eae387c28b432b813a02c218fc99f0cd619a44c3431786b63a845e1426d91ce09b446442ff89323972162c44501c109262ec8d688363108c16b401d803a047e78a809d0159033e067831f12d1033e45b832b117d02e63958050806f055c1538da91d120c24100401d813a00740558c75113d0076012809d019e00dc21185331b52142408f80b9055e))) (q (ReplayFast.packedGroup 6 0x1b40db824500ae142c0128045002e023406680ad00ea34fc45e837906ea061202bc01d100a030c01281b700da011411c8245015a01d403c8d3f00b2015c184864b08ea1a1a061c025003a15446b283f10a6620a46d480170eb202ac3228dd700da0304061401b80360422060c04503da06bc0608e4a8187009403680c30a6620a46d48551002e35943ac840b01f302b4022807505d23252061c025003a14cc4148da90aa2005c6b280ab0c8a375c3ac83f100da0114061839f016232542b680bd0bd5030e0128017003a15446b280ab01861d5c29988291b5201b43228dd70eb20fc4046807701d602f415780f8834b0bac05e80f9992a06ca061c025003a14cc4148da900da07ac0228551002e359405586451bae1d641f8839d1d4e09840d280c3037a07ac7538261073a042473f8c951d5a06cc2298bb101f106f608485df1b4506961898e34831716545e9417d97060f545ba41758a66153c19b83e90ad204840ee85210582167c375415782ae29841098ab2803b0074086c017011a02742c9810c82df011416181e5020a33120abc211043a2a92086c66f170503de2178036819b38e450e40ab8a660fa4471409d901e2f6a00ec017004a0234299823912ca20a42a884071b5214343ac88e30cb201b427e80db003a027405880ab0ad902c6012823904c20a142a640ab8a16148416181370749027618f809592062f6a00ec7450b6a00741af807793822e62036c0170b1500de07b8460803b1d142da80ea802f005c6bd8036802f009401b8045002e23c400e8077059a0b24165809b016e335451a89f113ba01b40ba82650f7d01de03b801d006e016c00b8423004a14cc04a88811292091412180ad01990256012816f002d01de00e801700ee025403e809d0c42055a04ec01703ce0254200807d00ee007400b80ad0219025629980250846142400b8037080e016c1248c6d193a124c2488dd70a9d01de01287f7002d00de00b803708e201f404e80ab00ee0afc16482cb013617f403681f904ca225a03bc095002e00dc238809d0846007c1248027004a142429980770162315417f86610a1a14741d340b1880e14cc0d28646812b005c01b84070882027404a8017006e11c401280b100ee108c00f8249004e23c428485330cc20bfc180874e812b009400b803708e20274058807700fa02ac20384a30a6614f418a82430c8e226c04a40b180fa02ac15f82cb03f21dba03bc423002e00dc238801f0492009c01285090c4e01da04ec423002e00dc238801f0492009c20380250a1209c468389650bfa143403bc6150cc100de00b80250a6600dc03b809d057e0b2405883a0813b009400b803700ee1424211853302fa14746d4835b015e143404e417d804a005c01b807702df14cc1d380b184861f1a03bc407084614cc11c85e51a0e36a44a488810a1a0e940f48076806f005c4788025003a00dc16682bf05920b2c2d3809b146a27c40b781f90162058443f4037803a005c0128509006e14744408621100a02bc28681b7013b32243b7844c806f007400b8407004a14242118533013a00dc0c5817d18d9062e00b809d003a14cc0c584070a9d0436086844c8317009401b85090a1a3224226817d80fa055e056810d871e1df204ec01d002e128c01285090a6614f418a86470c5a20bc28680b1013a322404a844c813b174c2ea826d101e28fa04ac19d0ede1e4c3be809d03721de42db82df0549007600b8407004a108c2998d071b52007203bc509057e0b94644817d089900de21185331b510076012850d080e1424211853304e225942fe861518da32246eb8c7f004e346200bc025003a00dc00b842300b601141218dd90492142465285510c52185c6334037802e35ec0128017006e0074121889b084614cc03b809503d607b44a483a8812b14cc21180771292025206dc27909e613b47714095804a00741218017008a3ac4211805b049217b432f4077804a00741218037113613f400b805b008a02540f581b9035e01dc06d810d004e01f461880ad0f061da40c0877c81b7185c182835e80ef009412181eb01b607940f6842300ed036e022818b016e33540568200812b3af400b407780b609240764037804a005c00e8037008a016c3a5854707da108c12485330bda03b465284511bae194433b4037802e009416082c3008a016c3a583f10846092403b4017804a007406d8017006e025422a88d303f215aa04ac025003a005c01b8243055635dc2e84017803a00dc06d81bd012a009410180ab0486226c28685090a66005c375815683fb00a437e41578f1e130a00bc2430a660b1c16182ab02ae327400b802903861c543c741bd837a14cc2118025003a036c101835b006e090c18886fc837b108c012840b0a8e0fb42868037037a11541b78025003a036c10184230a6600dc13a88d3016207e437581b112de07f43d04275854e194c27141fd884636a41e38567024106f606d801d0a8e009412182ab06be0b0421185330a1a00dc2848e3d187204820d8c8c90cd623920d2c50d04861424211853306b61554261834d02fb012c2374095804a012404a4157892e235a06dc037003a009428484230a6609c42fe8da901b606f46838dd70a1a116c261801f0781036e012803704e217f406d84230a6636a400e81571a7a0694749415787e2009401b82710bfa) (q (ReplayFast.packedGroup 6 0x6bc01480ac805f00a4046801704de007400d860f004a00bc03e8c2500ae01dc4fb806900ea06ea02bc025005e01f400b801b011a09bc00e804b0052183c4fb805700e101de5028595145901d605e8dd680af005c299801b011a09bc00e867111c60fd4012860f0ba6375c69b807d06e2012c2a480290c46188403b8057059e31bc03a80d5186a344c0268449128e16e45ea8b01052e1dfa03ac1c3004630d202bc5d3037a0694425402f802e00bc0ea80250372006c046826f003a1524014860f0c46033403b858b03ca015c1fc80c10c9606141bd80ad019d015e299879a805f01b4046801704de007400d80250052188c066854901f20b3c6378157128d00a60128239011a005c137801d003614cc0148675005e33d42b48aef0a0a0a0464c402f803600a4046801704de007433a837d004a183c299804b11c602741fc807480530094046801704de012c11c801b00da07ac147826304c203340de802e8037023400b826f003a009402b837d0036102c6128d3706a60e9c683828d00b204741d2401b811a005c137801d005218b42038057004a006c0558471004e1094046801704de007430a80250a66142c6d488d48037023400b826f003a00a4316840700ae009400d80ab9a0e0e9a03ac26f00e3231401789571bae02f4018402980ae023400b826f003a009403880ab00da011405880c3016210940228533129205d443a807500520722058c4250a66152402c88e30162193c0148c691bfe0ea2058c5330a1614342a384c2815701c42128057011a005c137801d004a14cc11c89491b5201b402281eb0162252c2b68505038501c6046801704de007401280570156162c022801b00e2030e0f282ed0186090c48b888d06f2036c0c240c38a6606dc67a834d12920e8a038c01b004a023400b826f003a015c055858b008a0df40ba82430bba268c3c385210b52316a00dc08d004a005c137801d00ae02ac2c58059019a006c17681970c2e0e8a00dc08d002e09bc00e805700b2350405580cd0a9200942c58045003602b40b7807118de076c0c240ab80ae023400b826f003a0094299823900da07ac0558cf5038a25244a540ab804a07ac022823900ae023400b826f003a01646a0894b038614140c280cd016102760ea82810309015e055809d0816109403e808d002e09bc00e857308e21684012804900ae091469b8359039600b40e28c25018601bc06e40c3804a027402b840b1a0e27da04ec0ab00ae023400b826f003a0094061840708e2341c1a8809c81b71f442cf85a90c61030e012806d01d207940f6808d002e09bc00e80570156109406180db0a6636a404a80ad01ce067a074c025011a005c137801d00ae02ac21280c300da01140ba809d0fba01d6121853301d201d206dc533189a31e416083fd10c60482061c057002e009411c806d03d61d4c0e285050e8a268a055c057004a14cc0d78057004a02ac2038d07021902ae055808d002e09bc00e813709fa31e406d80c2836f33d429981cb0a0a1e6a09bc0170156009402b8239011a09bc00e8c7913461f442cf85a9026e18c2055c533004a015c0d780ab036702b444f41af881626ea0bac0450a6633d42a98d11172a0fc43da85eb0f3502ae02b808d002e09bc00e80250a6608e4683828f19ea34445ca83f10816098c6a0856909d601142f54057802e00942998057084a02ac0ea856d03a21e6c0f5858a81570094046801704de00742a485330a8e142c286805709861094471864f1b52375c01381fd089e18c202bc08d002e09bc00e802500ae01b40558175037206bc63c804b0a92025403b83510366309469b806900de06ec07b847f096613f20d9c0ad019e19640cf4175811a005c137801d0c5a036c27e80ab18f2015c0ba41978a66350406083f911c503060608dd682eb061c061c0ad11b102ae0128017011a09bc00e8057015601b40ba826f019a030c02585491a7e20d4056417589fa02743318d4101870b3c01740ab989a314c16182c11a82133a02bc08d002e09bc00e80250a9201b40f5828f04c609842a481eb1aea012c13788c50212356401181c30e8a00ba00ec017004a14cc00e84250186015c324894911c6065c0904057804a14cc055805712ca05d406140ab804a015c061801d084a005c4b285330aaa090c2ee87cc80af009400b801d084a030c02b804507e202ac0cb85331292154443a8243111a01d2055c025003a005c05585d50eb9065e11c855082eb1f7c2ab4057818600742128017004a05d401280c3003a1094299894900ae154411c824307460bc44aa40578a6610946d4801700ae00920bac53306b608e414081e31a361542061c01d06ce030a073c653021232546ac40c3804a030c2a882390a66153c1f8801d084a36a41b6806d02ea194c022819703da06ac7258c9501ce35620cbc045032d05d601285510472005c04681750139065e0568d3e823b0b0c01740c3804a007421280170a6636a402bc75d11c5007600b80250a66030c11c824300da011402b854f07d200744a48877069101d6630861b039217ac0cb879a803b030c01282390486007429980570a9e02e41f4806d004a08e412280ad0a6601d4325868b0d0e15bc23a837b00f206d40334075804a08e412280ad0a6636a40228243023a019c0da8d3e80b30b3c1bc83750b75015e01280c30472) (ReplayFast.packedGroup 6 0xf5403741af86ee1a2a0d4c48f080e06243a7862b088606a20d6c04700fa050c6fc809107da09da0d5c6211e0213ec2aa8d8f0f4a12d42808536835309ac37341618a5a05820d2c5110959068610f8932833f085c0f741979106027a0c6c04f0262057448f8b4c831705746af8d6e831313d46f840f18bb203c20b0c133090e058206dc23301b5061622a84f908ed05ee24d842682eb0fb455a416f890a273a0b0c61f05fa087c4484157807637941f1406f87b61cd4009873880830acc0a7859d0ce500b61208041029e0acc7298535038a00b403780d681df0acc2cb8eb313d6212c07782da82430484759408b92be244404588b2829b04fc274814c82ab0dcc1bb8272829b058c477865480f732ac34d807a829718043018b92828308544e2817a826f0ebc20c8e40821b0ad41624109879e2b32051c6b101450276039809d01f32e341ea8b7c8163051c086409d816201cc4b7809d01f2161c084411f8892048a084c109171214c408ec4fb02a202e40828ebd106a39f43eb87608213161c5c48b7715d62e0c02a83ad0a5a2b7413f8b1881f302c403980f90b0e2bac0b1841d16ee0eb42428109089204745c7811f0247016c652411d95d612e43588257014104260b1841d0a5a1e5207cc58700e602c45bb8b83075a2bac0b18415090a07fc359409d80e602742c38b7681e3175c1e2409d80e602c42c380ad154e2bac1108163120202745c18f1514bd01ce0398db4810b047437840738b2a03c40588589161201cc0428b3b0a6203e4417825500a204c46d280b303bd03e65b18085167601cc5848109111e083412a819101f234c2084c07302a20422042c27f00e72c240b18ad3015a20dc59d812316c602140288229013a29f40228072810b12540a681210de101ce01e8163083a08a41c588f90276021402686a10d8a062407d807282472b4c0b1841d044a0d046c680090f9d04864f587e10961047624a807f0096051c4f585ca821b32cc4f58e4d02e504260208409049503c62c48db30b1203c41ea8be081e316542c480b1161210742748163021203c412a80a10d5a1b143978ddf03a627942248e53015e053c6fb83e9021a2f5c02d83c0821b0acc08284b11b4e2cec059813305c103c6569803d01e1042605885891612058c20e8b631612234412a8191014203e634b86a881ef345c38140f19612107456980ad031a06fc53e80551e2a2f5a074c6a90141039e20e818c81b7050460d82f481ab058c6f340a786ba029a067c72519dd033620e84850c6a0024005852d042a095466140cb883a06fa00cc02d003102c605880cb0b0e2e5a065c5950161030e2c380b0818318940f3839b072a032a05cc4fb1b7502c66438b8a811b087448d405980b21644009857d17d101de0a58d3703b1016602c865b002601da02cc0b10346004c2c880b1011a0164028857d071a13b456a813b1b121a843628ddd02b205843788b3c80b315f411e801314760162046c59100260232058c4ed0b22196c00984fd018201441c680b1074e02e409f86030fda26243948c710d92262c31d8b0b02c6070205ccbe30b062e22058c0b10b220304028838d0cb613f427680130172102c11f85af01862f8c31d898b160a058c1078940818708fc32d8013081616bc1d68051071a13b4242813f0fda1c8c061863b0836262c348855f12ee0a1446e40c3827e35d40098a7f1616058c2e78d5d038103060c380b9816216442be80b8817b28dc37f40b9802602e42768be315aa121409e8b0b083a058c3cf8d88817313b431d865d17c62b54242803d19d502c62c88013177612145e0863b09da106c57b816304be133204bc09702aa091c34180ae815708f402c409d87761e7203bc66f00ed02362be8bc080ef15f42c98b8e80eb39ac197407187ea17ca036c133057101a6243832280b3179c0d44019803203da02bc42106c100de2038440805f011434c4029859e140a012c21b0e6d007603f84a88037086c377401788222f5420e8b00802700940468017003609bc00e802900260df4340802f0a66162c022867500ae048c42b83f9084a33d40c281ab0fa216b401b8c7a80af0094014809c805f006c046801704de007400980290c46016455b808d004a005c137801d0036183c009837d0a6619d447183f9009601c2009c01b00ea0734046801704de007400d86230a66009401781af0052055c03a805700da004c27286210c4601dc0348485015a01144578105114206d44d6812d01ba10d46cd8798802701b400d8e9700ae00940f6808d002e09bc03a868d0c963254725802f03ca0114084801308fe268c07885ea80eb0094046801704de007400d8623005e01b402b86710cfa174c0f28533035e00a405584250b92099c090825308da119450b832709361f5c070812d00ea000405c80b10b7e16544bd8b1681632b2c4bd8b348157023400b826f003a006c31080290a66009401781af0c4601b402b81e5015602e403b80690ce219f402280bd036e02b408280b1114211943d3834709d2231a05ec533036a06b42a98cf507e2048429182a70b5a00dc49a40b188f2213c39d80dc815714cc0d78156813b14cc0d781b280ef062c5c2407582ae02e403a80770d36021c2df40778d4e36fc7438ae080eb2b2c5d981f31669015e0368057020a01e2034c1a117a9015e2998025005e)))) (q (q (ReplayFast.packedGroup 6 0x14409f80cf1bbd069e07c8143020a011c05d80d7054612c41778321007e064412a8ba50d521b340d3405381860f2421a8143020a011c05d80d700fa014c02881b51d7a016c19a82e7039d06d60da813f01aa35cc02a817c836b0f2c12340538286041402380bb00fa12c408381cf1d7a014c066895081c3038417882450586058c20e83ad0c221aa43968d550d66074c026824908923292070c0a51e2a02940d68f0306523bc40528f0300a20384136824b026e0b22070c0a51e0601441d6841d0e1a038208fc237037d0386132826b0a5a0b8a058c071060a0b4c1638485083a0c441d68cc902c61074354872d0d66074c08f879880e3110c05882050e82054402382a9015e027432d8151020a110c070883509be06d417383571cb6381c03842a9881202943dd839105e206be0d78050840b0c14188820506da07e2102c0d303e60c4415487990ed6048c228845906e6161417f40b184fe02c418241dd840a0ad20e6c649084a15bc0ee8ead1852177c0e641bf83d606fa029c05305a90dde0b18e3086eb0eac0fa889e86e717b427d8c291be610da1b8c245014a0b4a1b7c1911afd0db62c6809c8597180430382ca86d70f64155436985560a0420e83e086cf025409b826686c7161416543618c0e150a1afc22d1b92309a1adc31904e60a5c41b829482ab011c05d81550286323a03bc27100ed093e296814080a70b34029824683af0f64122405380a6083a095c49b1ada244c0eb812a80ef093c03b88a880570a0401582b4854f0c4415c8d0f05d9070e17e8050825720fc716812a83830c7414a820100a2006c13941af8586084c00d85f081ff07ac0e040f582a60fdc15982351cc6111c2cb884b01fe070a014c42506d61bec07a816b054e00a420183ef035d058617e806c811f014409f860702c2087c140849b02f6050c05d84d31a76023a0bdc42502f50d6635486d50f890d4e0578e5304250cce12b80a081fb325407e42d98f720ad2143c0af0e8209120cbc15d0665049e0a180bb024e0a1c6fe4085810a0b64658400584ba0bba000c41f04be22c411080050002065a1a8cd4b05010d360b18c7683c72744028406183c601821a4cd5f194d062e099818a868f052402843458266057477c8e32867f1b6435d8e6682831b7c3548b4c82430514090408d826a023203bc271028101c61ff8070804f061c03b4019804e00620e3ce57038d0cf620e87ea84eb109413a4331883e0cc213dc2330111088e1c5822304f50cee47580a0801300241404337862a057409881d110e6022a199c16304d906361378213031a0bba198c25f182620c2004c131001102c624a80b0814f0ecc354406f80de029a197c06f10c10cae0378bf284af01bc12b432980de0da2193c06f119d0c96037888a864701bc449432180de234218fc06f1da90c760378bec863701bc4db405180de014218cc06f15a90c460378ad2861701bc51e430980de277a182c06f14910c060378a8e85ff01bc56b42f980de28ea17ac06f13c10bc60378a7c85df01bc5b142ed80de2f5a174c06f17cd0b960378bee85c301bc5bb42df80de2e3a16ac06f17110b4e0378ace859b01bc5f042cb80de2f92164c06f17bd0b1e0378ad0858b01bc5f542c380de29ea15fc06f14d10ae60378bbe856b01bc5d942af80de2eea155c06f17790a960378bc2853f01bc57b429980de288214bc06f17810a560378be8852701bc53f429180de2f8a147c06f17e10a160378b8a850301bc595427980de2b8a13bc06f167509ce0378b3c84df01bc588426d80de2ce2135c06f166d099e0378b3e84cb01bc59a426380de2c62130c06f17b1092e0378bd4849301bc539424780de2f4a122c06f14f1090e0378a80847b01bc52f422980de2d4a113c06f16c108960378b46842701bc52c420f80de2d7a101c06f153908060378b6483ff01bc4fe41fd80de2afa0fcc06f154d07ce03789ca83e301bc58541ed80de2c1a0f3c06f15cd07960378b0483bf01bc4ed41db80de2c020ecc06f149507560378a86839701bc584410980de2c3204dcaeb00df042404081cb00de026c02d875a81370f3c2bf809b00260f545db41098b2a15fc037809b002604246ba83d516fd04262bf81cb0136004c0378aad03d63af408441d187a224c20e5c3d5039615fc04d80130b2a2dfa0e5c3d5039615fc04d801315e62d6a0e5c06f013635d42bf801307aa2b1a0d5c407035507160ae8d4883870acc21f81530c3106fe14881c50529026e1ea809a81830294781409b8b2a161c0378b7d079e2ed404d8ebf16b1026e2c381c3158a01bc57e83cf176a35ec5e584130076026c5e386e1037e108c0058227179d026e2c383cf176a026c4968bd103962794060857f179d072e2c381c3158a01bc57e83cf176a35ec5e5882b0d3637243f18b30838716540378587079e2ed40e18b7c829729840a5896e81df051407741c584c609842a641c3814a3c52017c0a5192208dc017404184820102014c26300523a020e0c1530cf506f67018749000a302a0ddc2411c56053c15981990cf20712039c27100e503b62e8805f002a008421083bf03e20514181810701d906e63e08706836f19240c4400985fa057429f86a9169a00240038ef5041106be247842505a613dc1b586fb0c92117c22d816b0a7206ba047c08f121d06ce712811280df) (q (ReplayFast.packedGroup 6 0x163425340899c7a02ec20282db192e0ac2041c01b000601b403a807b8846075c6cb869b05760f641614075828e12544f589d90de2110c21183bf0bda02fc06c8c97031235ac175876080db01d4036807780260ae203ac003003601b409184491af6108c00982e9126e20dc16687e304ed01b600d800300da291478a406d8a7a000c2f6876b00b63af478a8d7b003607ac14483ab033605b40cb82211271014e09d8ee0806318cc1c783a7119601dc0a5402b9dca014a014cbf502021a52001c0130005005e09d8da08007000c00b802914360f4c4d8402993de005e00d800305360a840218105016e395406b8435025a1c245148a1b045627cc63b4003802e000c041801a80330f4c17840178006006c018806c8007162c01480171c7a006c0408043020a0ae414c82b5005610341578003050202ec035840500321e2c22289f501ba0eac12885c712e500ae00d82b90fc600ac118801901fe08a2014c58b0036005c014803d020a3bc471c807500a204ec11980890d4613841e582470f162214384854309ca13c421a852708f2025422b81cc80eb38e401e83cb048e365c11086a30b0a1b443498095141e1a243f34029884a13d4221858b008604143f18e7d00521d1448480dd00a2043c4d68289051a31e403a80ea802f005c2c540198102205200bc0190036005c028813b00f60ae415a82ab04660d3203dc13b007a3bc4119808907961a841258ef3048d005e08280430032006c00b82b505560abc00186a5050210d47174017802e0eb401e8ef10796092c123813d090a01ea00cc01b0032162c04087e300a2065c192808f05720ad41198c76811f065c01e8ef104f61a6c35386b3049620dc13240198b1602e40a98443020a3b94156810d00321bac23e408385720774170406d81020a9c07c406b9c7a0514086840480a7041402184f508863ad473e402d8102065c1928d48802f106400b401d858617c40b288088037004c00d802d1b6a0b8200dc02d057207f400d8c43055e0074114805305020574099806b00a208bc303806d057e013c1938adb076a1af41ef84e10a8501b6028828118860abc6bd8137056901ae00d8c43055e014c140813304520ae40a7823b0756086c48540538452310c15784250eda0a6415c81431946126c0b48167156a014c028817b045e04fc30383ef039a0a94319892b071a2474487892704fa250c2b740538176050c11480470eda0a6415c823b020e026416d83ab043601ac4a2401d805a07f400d8c43055e10943b682b90a5a0074140815d0266014c0288327011e087c303800900da139449586f7056a0a941c484550c9201be2cc8a0a80a708dc212814f1e061d7c15983ef0cf601bc146828303d2115c1ae856f0ada0dfc5fc401d98860abc212876d05320ae4651801d02d2059c1f78ed9039a0a9449581bb011d006e02382b905561074041822900a60afc02785cf0d521f5436a80b50502006c15784e91ba6062c57a8e3300a203ec05984351c01006e02383910036014205ac2ab008e09fc0a182af1ba6064410d80511b1608ec17d81750131014e15c80a50e823c0c0d68053055d020e155841d046e20d429682af090a020c15f85cf02de1aa439186b71992374c00780511d9a1d7c14083ed0241020e11b8835055e041447b81eb1cda014e1b48050805b004c0298083016a0f6401680e11af63bc46bd80318b122542016c031033a00b417882870be20d4c2438133019d00b60188c431af600b40288329018609dc16682ed02ba106402a87ee818735ec62180510b12098c0be82d5065e01b2016c42504821d7c0168a4107de1f32018c0310756030c070c0af06e9030e24d80bb028604a44ec80471886041469680d70186055402885ef1c1a34ac70780e1059a04fc47e40e180a20e3c165898c8187328c0b4849b0176050c0948047084a2a841a1809907de04ac16b80fc8063050c4ec8031047a16241784031884a00741f78ca302ce05a405d8143008e01f40818da91c960b6c64a84ab00621b6c0f040b581060c442c481f881070f64041406f808e08ec0a7809907de0fb478182b303760a34037836504ea26aa058cc97193d020e0418053188602d405882f104ee0b346bd80a505da3c0c0b080508163030c62182450be204cc24383cb049202c4067c0510c0e17c4195852d043e1b7439e854281631154023814f047602641f68ba70161030e0528f031af601446218271094e030c26480cf07961f9c13282470c0e035617e8024819f029408f40c380a213e41b1858506cd02d60298083016a030c17840b58936050c4f580bb016a04a2061c0c30936050c4f580bb025202d412484550a8a02c205ac4251af602d2061c1430772126c4f580bb025210944f780b58a2a05241f7830d0eae16a44b640b18b0a090a041c3d900a60c146bd8e128073173c354841d0072018c41a8237016a0632038c3ad197d014e1ec801300e202c4070805305e20b0c14380af047a058c06a81ad00a205b42f8814f02662192029c053032e030c174827701f20b3420e84890266020c1bb809c8187030c02980cf00a20ca409280d51ba61824131412580a20b54092826a819f014c0cb8105008e0eb40a780cf090a13a420e852d019a0d5413186bf02660d143b18428819f0db416a4053879210d402982e901f20b340b184e9034e) (ReplayFast.packedGroup 6 0x63c106821f0f92024402880ed020e006476286fd00c202ba00cc1ff04521f9c64a83cd0425005e00b805f05da007c13b80770031007e001801f063901de00b805f05da000c18e803d1af21aa436a807705de00bc03cc58101f101de0ce83f319820d1c190405f802e35ec1788003063a107c12f804f013e1abc3a1852f00be126c2b1857d0c72015c172405f809e000c18e841f04ee2bd40078078802f01dc00b805f1af616044a882e080bf017c00b825f083e000c134803d015e08f46128777042627b419686d5090601ea02fc01704be000c134806300be00f200bc00304d200f414b82df04aa005c6bd805e80ef000c03b8297000600f4014cd75005102060c8821705fa378c56d4077807a35d411f841f04be14bc03b82bf075a01e40bc85f080f714bc12f841f0d521cfc6bc80a104920564747802c80f3057436f80e880ef097c20f803d047e013c04f86a90d6e05e40c383d905020c9c56d406587e6014202fc0af184a07d444b404d830e014201ec00103fa00d43cc8d7b07b20c1201ac0010f5d00560018001063207e460a8755002900ae17f8001000615f418c401f890e057400f40238002000c0114015860a35ec3cc4005800208e41f9820280030004015841f0ab600540028035007a09140d4840709ea110c12484b700aa17c402682be807b00d400a8005000200ac2ad803d0352012e1ec82ae807b00542c54035802a00f401a85f1005614bc4e34035802a00f4063831b000a38f4000802b083e020424d80a9027a097c2978157037a084c106821d009601441838145096232f47598dd710d60bcc0e3402d88420eda000c02d0002005400282f10572279c1e6803505d901360978076806b13d422182f7091e11542e88c83031211e402f8385192d0006000803500550006015803d00020054178403d80562dbc5d5402d800200ae00a800300ce00a61ec8292802b000c014801500563af40f58af3040100ae0018029052e000c7428029805200ac0ab820f0452365c05e869b044e1a9c6bd8d790fcd00ae0158029005a09ac08284b100a22744157402d805a3afc00a402d805a00ac20f8265020a097c29784b1063e06f2016c105027a00ac20f825f0a5e35e40de86a9043a1a740288d8909620a02015c52f138e005420f802903d63af41238055025e01dc1574029805618740f1861d00a200540f58ebd0fc60ad4140888702ba1aa434e86b70daa0194014402b80560054016805b1af603c475e8289007a08a477d803b009900f60168d7b0fc600f41378837044d00f63f18015005a3af46bd803d00560a2402d80f10aea0134174883704ed013600a87e304e202dc04080ab00b206ac028832504ce0d7c162402d8fc600b401d80d106a20ad2016c2290fce2754137402b80f2107c03d803d0fc6041462589ad009a3b94015802c80f701e478a87e3083e0ad4140822900aa04bc0ae809280f3041400a81eb00f101de01e81c4803f097c0518416802b005404080ad1e2a000c1e582610b0205f200bc0031d0900561708015025e04f414087e3055d005604080ad1e2a0b62002c01700f600140b28077083e007a002c015000a01ec03b825d04dd00a63f481351b120ae200ac017000a01ec03b8029002900d600082cc802b00d420f801512ce12243e186b1055e14bc2d8401584d600541404029800a01dc2218085000209dc01481e30501021600b800500f602044b381650d521adc36a808d00a2054c054816d069501962218029011a0142014c40702a603cc31684bc800b001400bc36b00f5001603d8077083e019422181630052093402586a90d3a005c32b8004802f005c02840059d2a0012032c08500f600d40278077083e173c0b186ab04b6005c028825d041e12c407d8064810b039c03d4083890a139a03dc0770a5e097c1618163174a1c4c35482130d3a1b5415f88371b2e17c40428244802b107c297801518d501de033800300f60a4403b8003009e0a54221808106b60d04014804b064501ee03b8003006a013c065829480ef000c1494037806e34a203ac25f174901b612a8ba480d72e9460482e91af60bb2033c003052d0176382852a80630c7413b82ef090e0bf458d8812804715d418c4021883a04e43f5401f825e368200dc41d136601c200ac6b100e1000e001806d002a007c15f845511a6006c040801305321db403b80a9004210341578bab00461a6c35080510d4e1c9c018828102ba317c6d882a504a617045d3403189363bf40358303192d0086009845511a6110c27a81b703121d3c3278653192e11ec3a289090ec201440c1862f061e019a00fc01b002a008400f402397561a7c12d86a309c204f401a804f04660d841ef83e51b42036c0bf806480430aac03b85cf0d521a7474a401f80da0afc00ac06d002a004c1ec82f0802b0174036801b010202a4009800308460efc2f68075081a01ec71e8ccf0ba214640108015003e008c29d808f06ea0ce42d9844513ea0adc0418c2d01be00c40e486fd069e0c5c47d85bd0361023e71e803d04e2075c2538ba90b661a84222872701060c5c62f808987b217c2041c5db030901ee03a806d003601ec001407580ba006c036800314320f6416188370be10176009801b0102000c03a840d08460efc2f68083093611543098ccf0ba215142b2801500ba138c0b480890616))) (q (q (ReplayFast.packedGroup 6 0x354405740118006002c00382cd063a004435486d51cc23302008c01105e2000c635831c8023001c166801105d2058c0888003063a002c0ce832103dd00460038c430599002e005801100020c4400382cd106a000c0058011063a0004188823700f100460088001002e07e400080030b020c6200bc0110002034c00382d3047206ac0154011809a001c21c8c25000200441b8801705a9006603a8747059235ec12340178006001c2c082908023000c003829104be107c027809f0d521b5435b80631a6e04b438c826b02ba0bf412f852f0365003e0ae800304d20bf408986bb0d5a004416f838b04aa003a008c41f0665003e10883368017002c00380010406310c107400b85de001c1078227000608040008203001e089412c86550d5a1cbc13f826f0dea002a007c007041e00040d18202801705440c38443106a1784106811b0ccd001e0008007007a0b1c242801f083e002c68e8001000e00f41638163003e107c6a3400b8002001c1d681fc800f004403e8047000e003c028814f04763c0c04c80a507da006c00580bb0252313c4f582fb002e05cc02380111e0602940a780190015005e0ac801f083e12b40c7825f0a5e0cea005c01f002e002c13785f1009e0cc200bc01f083e0bc413b8017009e04cc1748af51ac235cc05987968037003c02880111e060294003801f083e006c00e827705e20ae402783ad0a5e050200ec01f00160a0400f80111e06002c0528088803700440078051008e053c11d809907da048400cc019003d003e09f8029001e001c0088003002e0ba40b1801b05e2029464881ad0061006e003801705d213a40b1801f083e173c1a486a901f61f5407b801705d2173c35486b71d2209da007c007028600a400f852f083e09dc00b8e9105d21afc024400b807e002c20f800f007d001e02380110a7a061c11f8d750dd201440bc812d000e013c29e801f083e097c297809f0d521adc74880170035001e00f841f0be20cac0ae8017090e097c00e80070769006e136801b050100460208011002e06b4057801f0042096420f802d05d201ac29786b1009301c415c402d8022005c0d680af0286008400f81871a6e01440168051028602ec023819f02b2049c16081051a4500460208017002201040018269003e008412c82e904da065c0b681870266014410881d08083162401040118042007c20f84850caa1aa40208049002209da024c0410982007c01086550d5a1cbc20f816501060272020c021003e061c0a680508043007c12b802901f2005c0c3828500a20104131832f027200840038da4808300a400b828501f2007c0a181791a6e08343fa8224807f121c294841f028212e400386bf1d9900b600f814d002e089a007c00f15e900a62ba801f8006000418c802d063a061c0288003003e0a540b184e900520b7c6ef86c10d4e01b2014c003005a0c7401482730002038c18c402d8006007c14a802904e6000418c852d005a00fc0a4829300360a5a01fc52d0006007c14a848500a2374c4e78722805b000c00f803f0529007e00f8003005209cc016841d052a010402482de8083000c0148273005a107414a841904c235ec24d801700020c641388255042a163413480af051e228c02b824100a2181c1c5813f116a19d4045402d800600a41398001063200b4020829500ba0b7c12a849b19462ad40ac82fb06b2028202ec003005209cc02082950093000c0008319046e126c024807d05f207dc65180bb028623dc4f5816705260a5c1e6826102e202c2020c02d000600a413980010632130402e812d00821eec1f6813f0242014202ec02d00ba0104001802904e6000418c814319c901760168003005209cc000831900820294149816309d2013c1a484c51ae50106001803f819a0b7a016c00300020c6401482730c1a0c72014c00300020c640148049021601f417c81f7007e103c20c841d04c20a546bd805d05f60bf40288e5305661d7c0a782411c6e02bc1f6835d072617d4020802c80bb000c01f841d052a10641308d7b0526005c22a840f02ba00a408582f903ee000418c8adb175a1ad416f8723046e317c14784f900ba136c26e83ed093219343af83130342014202ec4f90a7a1154024807d094601041cb838500ae0fb43af806e80831bb422a816b034a0f1a01fc003090e00fc14a801700820a4c0278d6f0d522bd40078cc88083000c01f8295002e35ec1308055075e093a01fc003026600a40008319007e0a4c02e840b063a182467784351ba60104028405d800600a400083190ebe07ec028806905bd00fe00181330052000418c804f0c6e0cf4007803f0ebe070a01fc00300020c642058add0a5a0c72014c067000600a400f829502ca042c000831902da04cc01f8051029e0eac479403f80060c540e040298006007c14a80010632061c028806900520b7a00fc0670006080401f8017007a011c296821b003e09cc099815d010201440a780610dae017402f4061829e000c100821b06de0b7c11d80e51215017e36b86d90d9e1aec38e8dd4803f005c00182010436064401f803d0936007c55a8c3f05f60a8c5b58d8a803f005c00182010436064424d803d086a2ad414b82fb03721c0200cc03d083e097c00c86a91ae2328a00cc25f002e14a401e86d519ae126c0238ca3156a02ec0a1816902ce0a7417d820b040e) (ReplayFast.packedGroup 5 0x7ac00581d500323aac00d8050801b14b4006401b9cce0bf4001400d80021a4c00b82790022079c00c80010036054c0288693002e09e437c84e10022079c00a81eb0016075417a830903be05dc00e851705fa000c697820900a6045c0f6800d03260654084815b02be13dc08c848b091a007c0108c9505ba0af42cd86050a850086000801103ce002c0628d58803f20440c0880d05161dea00ec00100a209e402282f502ee03247148c950bc600ca00dc0010d26005c13c86f90022079c00a81eb0016075429680191d56014428b82fd0006241c6978053022e07b408484f71232060472f828b10dd006600081eb05ea05dc0c78199041203d40e14017800200440f380450016075417a817700fe12540a38cb1017627ac17d8103192a14b4110855904110056000800b03aa0bd40bb812f027604f413c805103ca125411a80ee80230044000800b03aa1a8c693401180021b4400581d5007608c4507400f8002002c0ea844b0166003402181148017000401781e71aea072c0608051014a00043a081e50c0e0354012827905f605d46fc40098fc609e2003c0011af60eb40f281ed03e208646a7869b1b81001600081d880071af435d86930d4216ac6c54001800a000c00083190012000c14a8c430006001c14880058aea0012004c011001209c400780630006001c005853105210046008800b801215ec00240098002002400581fc8023000c000831880170f6400740098012003c003804a8013002c22184d102a2102402384c1000a000c29e83910f76070422184d1008e0e440288835041a107400285290012110c268800f000a14f401c400f800a000c003800f0aea0a42007c011008e003c20e84c1000a000c0a8874104fe005405282df04c60b842948489075a1c3c56e872d00aa1bd40be811d12dd0056204823d07221eec0d7401180460012007c005098214f4039400b8982001400182df0aee001429e809c800b002c0008003001e0c64188800503f200440538014802300041638003063200140fc80a70ca900160008005006a1e62002c00700020b4c0f980d3002201440028017058e058c001819f0631005e21d8407006e184a002c01100a20004001800705a60c040d4800100060c64069800705a60b1c02c82ff03560cfc0024011800e000416981f30155003e0058011030e003c00380170d521b5400180650521005e003800f002e35d4122800318d60a4200bc007001e000c14882d5002e091400c800f000e0b5400180a70521005e0018007001e0a4412c8c150d5e1b940c3822300a1003e01381a3012e01440a88003001e09cc2c08262801f04c400787410166)) (q (ReplayFast.packedGroup 3 0x1ad40ed805b0ba207b40078008802b000417a80030156072a008c001001607540978008801b000414f81eb00020f2c75e81da80070034000801103ce000c35180150016021c0ea400d8002002c11081d48007000434984e10022079c29681eb00160754110800303ca003402882350dfa063c2a18d7d0bfe094c25d8108801b0004270800b03aa088400181e50a5a0d82001c0010d26005c13c86f90022079c296801503d6002c0ea82f502ee003416882cf003a006400d8eab03da014417e8003040e014c08b82530212056461484f70c9a0e1c444851f15d90076000848f03da006e000801704f200440f3852d002a) (ReplayFast.packedGroup 2 0x600141ec8001053d000e00080030136001c2c481ca800f000400981f10006160404d40038002002c0ea80090006072c009829f001a079c1e5800703b50026000829f001a079c00581d500220054028822d12c61a8c34d83cb0da2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24059 : (runProg 6 (evenMask 217) (s24059,get4 s24059 0) p24059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4404 u51 51),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1051 21),(R Z6454 u98 98),(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u101 Z1902 101),Z3173⟩,⟨⟨Z247,(R Z4769 u8 8),Z247,Z247⟩,⟨Z1232,(R Z6862 u104 104),Z1232,Z1232⟩,(R u108 (R Z2275 u100 100) 108),Z3306⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z5085 u20 20) u60 60),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1470,(R (R Z7137 u71 71) u104 104),Z1470,Z1470⟩,(R u121 Z2519 121),Z3620⟩,⟨⟨(R u16 Z787 16),Z5661,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1596 91),(R Z7651 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 (R u52 Z2866 52) 56),(R Z4018 u8 8)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4542 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1105 21),(R (R Z6540 u98 98) u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u101 Z1995 101),Z3198⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z4796 u8 8) u20 20) u60 60),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6958,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2325,Z3376⟩,⟨⟨Z656,Z5165,Z656,Z656⟩,⟨Z1506,(R Z7343 u98 98),Z1506,Z1506⟩,(R Z2644 u116 116),Z3724⟩,⟨⟨(R (R Z905 u20 20) u50 50),(R Z5851 u60 60),(R (R Z905 u20 20) u50 50),(R (R Z905 u20 20) u50 50)⟩,⟨(R Z1653 u80 80),(R Z7694 u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z2933 121),(R Z4110 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4664 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z6654,Z1138,Z1138⟩,(R u108 Z2155 108),Z3234⟩,⟨⟨(R u65 Z447 65),(R Z4842 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1379 91),(R Z6995 u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2382,Z3469⟩,⟨⟨Z691,Z5297,Z691,Z691⟩,⟨Z1530,Z7383,Z1530,Z1530⟩,(R u56 Z2768 56),Z3823⟩,⟨⟨Z929,Z6046,Z929,Z929⟩,⟨(R Z1813 u100 100),(R (R Z7746 u98 98) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2976 121),Z4206⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4728 u60 60),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1181,Z6823,Z1181,Z1181⟩,Z2222,Z3268⟩,⟨⟨(R u74 Z511 74),(R (R Z4892 u8 8) u50 50),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1397 27),(R Z7059 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2433,Z3546⟩,⟨⟨(R u16 Z728 16),Z5431,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1549,(R Z7541 u104 104),Z1549,Z1549⟩,(R u56 Z2815 56),Z3883⟩,⟨⟨Z985,(R (R Z6140 u71 71) u104 104),Z985,Z985⟩,⟨(R u37 Z1882 37),(R Z7805 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z3100 u116 116),(R Z4286 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4446 u50 50),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6489,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z1940 101),Z3181⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4776 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1239,Z6920,Z1239,Z1239⟩,(R u37 Z2291 37),Z3313⟩,⟨⟨(R u108 Z611 108),Z5091,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1489,(R (R Z7149 u71 71) u104 104),Z1489,Z1489⟩,Z2537,Z3641⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5736,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1606,(R Z7661 u104 104),Z1606,Z1606⟩,(R u56 (R u52 Z2872 52) 56),(R (R Z4028 u8 8) u50 50)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,(R Z6558 u98 98),Z1109,Z1109⟩,(R u57 Z2067 57),Z3202⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z4802 u8 8),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R Z1332 u10 10),Z6976,(R Z1332 u10 10),(R Z1332 u10 10)⟩,Z2345,Z3384⟩,⟨⟨Z669,Z5177,Z669,Z669⟩,⟨Z1510,Z7351,Z1510,Z1510⟩,(R u37 Z2703 37),Z3749⟩,⟨⟨(R (R Z909 u20 20) u50 50),(R Z5958 u71 71),(R (R Z909 u20 20) u50 50),(R (R Z909 u20 20) u50 50)⟩,⟨(R Z1657 u80 80),(R Z7707 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 Z2939 121),Z4130⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4676 u50 50) u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),(R Z6723 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2170,Z3245⟩,⟨⟨(R u74 Z491 74),(R (R Z4856 u8 8) u60 60),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1383 91),(R Z7000 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2401,Z3475⟩,⟨⟨Z705,(R Z5338 u20 20),Z705,Z705⟩,⟨Z1537,Z7506,Z1537,Z1537⟩,Z2797,Z3841⟩,⟨⟨Z933,(R Z6070 u104 104),Z933,Z933⟩,⟨(R u36 Z1819 36),(R Z7758 u98 98),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2980 121),Z4224⟩⟩,⟨⟨⟨Z173,(R Z4753 u8 8),Z173,Z173⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z6840 u98 98) u104 104),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,(R u108 Z2255 108),(R u56 Z3278 56)⟩,⟨⟨(R u91 Z544 91),Z5058,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),(R (R Z7108 u71 71) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u16 Z2439 16),Z3569⟩,⟨⟨Z766,Z5452,Z766,Z766⟩,⟨(R u27 Z1558 27),Z7554,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2853 u120 120),(R Z3982 u8 8)⟩,⟨⟨Z1026,Z6238,Z1026,Z1026⟩,⟨(R u101 Z1889 101),(R Z7810 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3132 121),(R (R Z4302 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4486,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1097 21),(R Z6502 u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u37 Z1960 37),Z3187⟩,⟨⟨Z294,(R Z4782 u8 8),Z294,Z294⟩,⟨(R Z1250 u120 120),Z6926,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u101 Z2307 101),Z3319⟩,⟨⟨Z628,Z5104,Z628,Z628⟩,⟨(R Z1498 u85 85),(R Z7312 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R Z2590 u98 98) u116 116),Z3666⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5751 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1628,(R Z7666 u104 104),Z1628,Z1628⟩,(R u56 (R u52 Z2876 52) 56),(R (R Z4040 u8 8) u60 60)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4622,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z6606 u104 104),Z1114,Z1114⟩,(R u121 Z2109 121),Z3207⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4811 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u74 Z1349 74),(R Z6982 u98 98),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2367,Z3390⟩,⟨⟨(R u16 Z674 16),Z5208,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1514,(R Z7359 u98 98),Z1514,Z1514⟩,(R u37 (R u21 Z2719 21) 37),Z3756⟩,⟨⟨Z914,(R Z5990 u98 98),Z914,Z914⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7731,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2944 121),Z4154⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4688 u50 50),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1146 u85 85),(R Z6771 u104 104),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u108 Z2198 108),Z3252⟩,⟨⟨(R u74 Z499 74),(R Z4874 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1388 91),(R Z7011 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2415,Z3495⟩,⟨⟨(R u74 Z715 74),(R (R Z5387 u20 20) u60 60),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1541,(R Z7522 u98 98),Z1541,Z1541⟩,(R Z2801 u120 120),Z3868⟩,⟨⟨(R u91 Z967 91),(R Z6106 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1825 36),(R Z7767 u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4242 u60 60)⟩⟩,⟨⟨⟨Z188,(R Z4757 u8 8),Z188,Z188⟩,⟨Z1201,(R Z6847 u98 98),Z1201,Z1201⟩,(R u108 Z2262 108),Z3291⟩,⟨⟨(R u91 Z554 91),Z5066,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R (R Z7118 u71 71) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u16 Z2451 16),Z3589⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5493,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u27 Z1571 27),Z7640,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2857 u120 120),(R Z3990 u8 8)⟩,⟨⟨Z1036,(R Z6262 u104 104),Z1036,Z1036⟩,⟨(R u101 Z1893 101),(R Z7817 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3142 121),(R Z4312 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1101 21),Z6522,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u37 Z1971 37),Z3194⟩,⟨⟨Z298,(R (R Z4787 u8 8) u20 20),Z298,Z298⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6948,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2316 101),Z3353⟩,⟨⟨(R Z643 u5 5),Z5131,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1502,(R Z7335 u104 104),Z1502,Z1502⟩,Z2632,Z3713⟩,⟨⟨(R u65 Z866 65),(R Z5815 u60 60),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1643,(R Z7688 u98 98),Z1643,Z1643⟩,(R u57 Z2924 57),Z4054⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R Z6622 u104 104),Z1134,Z1134⟩,(R (R Z2140 u10 10) u44 44),Z3211⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4827 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1355,Z6990,Z1355,Z1355⟩,Z2378,Z3445⟩,⟨⟨Z681,(R Z5216 u50 50),Z681,Z681⟩,⟨Z1520,(R Z7372 u104 104),Z1520,Z1520⟩,(R u101 Z2738 101),Z3811⟩,⟨⟨Z924,Z6006,Z924,Z924⟩,⟨Z1765,(R Z7740 u98 98),Z1765,Z1765⟩,(R u57 Z2956 57),Z4182⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4700 u51 51) u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R Z6798 u104 104),Z1158,Z1158⟩,(R u108 Z2205 108),Z3260⟩,⟨⟨(R u74 Z507 74),(R (R Z4886 u8 8) u60 60),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1392 91),Z7022,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2429,Z3522⟩,⟨⟨Z724,(R (R Z5410 u20 20) u51 51),Z724,Z724⟩,⟨Z1545,(R Z7528 u98 98),Z1545,Z1545⟩,(R Z2805 u120 120),Z3879⟩,⟨⟨(R u91 Z977 91),(R Z6136 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z7774 u104 104),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u121 (R u91 Z3041 91) 121),Z4252⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4762 u8 8) u50 50),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u56 Z1216 56),(R Z6857 u104 104),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 (R Z2271 u100 100) 108),Z3297⟩,⟨⟨Z560,(R Z5074 u20 20),Z560,Z560⟩,⟨Z1446,(R (R Z7131 u71 71) u98 98),Z1446,Z1446⟩,(R u108 Z2467 108),Z3603⟩,⟨⟨(R u16 Z780 16),(R Z5579 u51 51),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1586 91),(R Z7646 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 Z2862 56),(R Z3998 u8 8)⟩,⟨⟨(R Z1040 u116 116),(R Z6362 u98 98),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 Z1897 101),(R u121 Z3150 121),(R Z4360 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4412 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6458,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 Z1903 101),Z3174⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4770 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1233,Z6869,Z1233,Z1233⟩,Z2276,Z3309⟩,⟨⟨(R u74 Z605 74),(R Z5086 u20 20),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1476,(R Z7140 u71 71),Z1476,Z1476⟩,(R u121 Z2525 121),Z3633⟩,⟨⟨(R u16 Z790 16),(R Z5688 u51 51),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1597 91),(R Z7652 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2868 56),(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4544 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R Z6546 u98 98),Z1106,Z1106⟩,(R u101 Z1996 101),Z3199⟩,⟨⟨(R Z326 u5 5),(R Z4799 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1307,(R Z6972 u98 98),Z1307,Z1307⟩,Z2329,Z3378⟩,⟨⟨Z660,Z5171,Z660,Z660⟩,⟨Z1507,(R Z7345 u104 104),Z1507,Z1507⟩,(R Z2645 u116 116),Z3742⟩,⟨⟨(R (R Z906 u20 20) u50 50),(R (R (R Z5854 u50 50) u51 51) u60 60),(R (R Z906 u20 20) u50 50),(R (R Z906 u20 20) u50 50)⟩,⟨Z1654,(R Z7696 u98 98),Z1654,Z1654⟩,(R u121 Z2934 121),(R Z4112 u60 60)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4666,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1139,Z6672,Z1139,Z1139⟩,(R u108 (R u74 Z2156 74) 108),Z3236⟩,⟨⟨(R u65 Z450 65),(R (R Z4846 u8 8) u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),(R Z6996 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2388,Z3470⟩,⟨⟨(R u74 Z702 74),(R Z5301 u50 50),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1531,Z7385,Z1531,Z1531⟩,(R (R Z2778 u38 38) u50 50),Z3824⟩,⟨⟨Z930,Z6058,Z930,Z930⟩,⟨(R Z1814 u100 100),(R (R Z7747 u98 98) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2977 121),Z4207⟩⟩,⟨⟨⟨Z141,Z4732,Z141,Z141⟩,⟨Z1183,(R Z6829 u98 98),Z1183,Z1183⟩,(R u108 Z2250 108),(R u56 Z3272 56)⟩,⟨⟨(R u27 Z522 27),(R (R Z4896 u8 8) u51 51),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),(R (R Z7060 u71 71) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2434,Z3547⟩,⟨⟨(R u16 Z733 16),Z5432,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1551,(R Z7543 u104 104),Z1551,Z1551⟩,(R Z2832 u51 51),(R Z3974 u8 8)⟩,⟨⟨Z1016,(R Z6146 u71 71),Z1016,Z1016⟩,⟨(R u37 Z1883 37),(R Z7806 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z3106 57),(R (R Z4290 u20 20) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4460 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6491,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u101 Z1941 101),Z3182⟩,⟨⟨Z287,(R Z4777 u8 8),Z287,Z287⟩,⟨Z1241,Z6921,Z1241,Z1241⟩,(R u37 Z2294 37),(R Z3314 u120 120)⟩,⟨⟨Z618,(R Z5096 u50 50),Z618,Z618⟩,⟨(R Z1494 u85 85),(R (R Z7150 u71 71) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2574,Z3642⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5737,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1620 16),(R Z7662 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u56 Z2873 56),(R (R Z4030 u8 8) u51 51)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4598 u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,(R Z6570 u104 104),Z1111,Z1111⟩,(R u121 Z2096 121),Z3203⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4806 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1344,Z6979,Z1344,Z1344⟩,Z2348,Z3385⟩,⟨⟨Z670,(R Z5181 u50 50),Z670,Z670⟩,⟨Z1511,(R (R Z7354 u98 98) u104 104),Z1511,Z1511⟩,(R u37 Z2706 37),Z3750⟩,⟨⟨Z910,Z5966,Z910,Z910⟩,⟨(R Z1658 u80 80),(R Z7709 u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 Z2941 121),Z4142⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4682 u50 50) u60 60),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1143 u85 85),(R (R Z6740 u71 71) u104 104),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2193 u44 44),Z3246⟩,⟨⟨(R u74 Z492 74),(R Z4857 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1384 91),(R Z7001 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2404,Z3488⟩,⟨⟨Z706,(R Z5354 u20 20),Z706,Z706⟩,⟨Z1538,(R Z7512 u98 98),Z1538,Z1538⟩,Z2798,Z3854⟩,⟨⟨Z934,(R Z6072 u104 104),Z934,Z934⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z7760 u98 98),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u121 Z2981 121),Z4226⟩⟩,⟨⟨⟨Z175,(R Z4754 u8 8),Z175,Z175⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z6843 u98 98),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R u108 Z2256 108),(R u56 Z3279 56)⟩,⟨⟨(R u91 Z546 91),Z5059,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),(R (R Z7110 u71 71) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u16 Z2444 16),Z3570⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5462,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u27 Z1559 27),Z7565,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2854 u120 120),(R Z3983 u8 8)⟩,⟨⟨Z1027,Z6250,Z1027,Z1027⟩,⟨(R u101 Z1890 101),(R Z7811 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3136 121),(R (R Z4304 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4490 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1098 21),(R Z6503 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u37 Z1962 37),Z3188⟩,⟨⟨Z295,(R Z4783 u8 8),Z295,Z295⟩,⟨(R Z1251 u120 120),Z6927,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u101 Z2310 101),Z3326⟩,⟨⟨(R Z639 u5 5),Z5115,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1499 u85 85),Z7314,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2591 u98 98) u116 116),Z3668⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5796 u50 50),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1634,Z7675,Z1634,Z1634⟩,(R u56 (R u52 Z2877 52) 56),(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4624,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R Z6608 u104 104),Z1115,Z1115⟩,Z2112,Z3208⟩,⟨⟨Z406,(R Z4815 u8 8),Z406,Z406⟩,⟨(R u74 Z1350 74),Z6983,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2371,Z3432⟩,⟨⟨(R u16 Z675 16),Z5210,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1515,(R Z7361 u98 98),Z1515,Z1515⟩,(R u101 Z2729 101),Z3757⟩,⟨⟨Z918,Z5994,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7733 u98 98) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2945 121),(R Z4166 u50 50)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4690 u50 50),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z6794,Z1148,Z1148⟩,(R u108 Z2200 108),Z3257⟩,⟨⟨(R u74 Z501 74),(R Z4876 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1389 91),(R Z7013 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2417,Z3517⟩,⟨⟨(R u74 Z716 74),(R (R (R Z5403 u20 20) u50 50) u51 51),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1542,(R (R Z7523 u98 98) u104 104),Z1542,Z1542⟩,(R Z2802 u120 120),Z3873⟩,⟨⟨(R u91 Z970 91),(R Z6114 u71 71),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z7770 u104 104),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4244 u60 60)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4759 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1203,(R Z6848 u104 104),Z1203,Z1203⟩,(R u108 Z2265 108),Z3293⟩,⟨⟨(R u91 Z555 91),(R Z5067 u50 50),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R (R Z7120 u71 71) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u16 Z2455 16),Z3591⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z5497 u50 50),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1580 91),Z7642,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2858,(R Z3992 u8 8)⟩,⟨⟨(R Z1037 u116 116),Z6270,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1894 101),Z7836,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3143 121),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4526,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1102 21),(R Z6534 u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 Z1972 37),Z3195⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4788 u8 8) u20 20),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6949 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2317 101),Z3372⟩,⟨⟨(R Z644 u5 5),(R Z5135 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1503,Z7337,Z1503,Z1503⟩,Z2639,Z3716⟩,⟨⟨(R Z878 u85 85),(R Z5841 u50 50),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1645,(R (R Z7689 u98 98) u104 104),Z1645,Z1645⟩,(R u57 Z2929 57),Z4078⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4650 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,(R Z6624 u104 104),Z1135,Z1135⟩,(R u108 Z2144 108),Z3219⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4831 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1365 27),Z6991,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2379,Z3446⟩,⟨⟨(R u16 Z685 16),Z5221,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1524,(R Z7374 u104 104),Z1524,Z1524⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨Z925,Z6010,Z925,Z925⟩,⟨(R Z1791 u51 51),(R (R Z7742 u98 98) u104 104),(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u121 Z2973 121),Z4194⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4708 u51 51),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1160 21),Z6801,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2207,Z3264⟩,⟨⟨(R u74 Z508 74),(R Z4887 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1393 91),Z7035,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2430,Z3524⟩,⟨⟨(R u16 Z725 16),(R (R Z5415 u20 20) u60 60),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1546,(R Z7529 u98 98),Z1546,Z1546⟩,Z2806,Z3880⟩,⟨⟨(R u91 Z979 91),(R (R Z6137 u71 71) u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z7775 u104 104),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u108 Z3090 108),(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z4765 u8 8) u60 60),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z6858 u104 104),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u108 Z2272 108),Z3300⟩,⟨⟨Z565,(R Z5076 u20 20),Z565,Z565⟩,⟨Z1447,(R (R Z7132 u71 71) u98 98),Z1447,Z1447⟩,(R u108 Z2473 108),Z3613⟩,⟨⟨(R u16 Z781 16),Z5587,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1590 91),(R Z7647 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 Z2863 56),(R Z4002 u8 8)⟩,⟨⟨(R Z1041 u116 116),(R Z6370 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u101 Z1898 101),Z3155,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6460,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z1904 101),Z3176⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4771 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1235,(R (R Z6891 u71 71) u98 98),Z1235,Z1235⟩,(R u37 Z2278 37),(R Z3311 u120 120)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z5089,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1477,(R (R Z7146 u71 71) u104 104),Z1477,Z1477⟩,(R u121 Z2529 121),Z3635⟩,⟨⟨(R u16 Z793 16),(R Z5705 u60 60),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1598 91),Z7654,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 (R u52 Z2870 52) 56),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R Z6548 u98 98),Z1107,Z1107⟩,(R u101 Z1998 101),Z3200⟩,⟨⟨Z391,(R Z4800 u8 8),Z391,Z391⟩,⟨Z1329,Z6973,Z1329,Z1329⟩,Z2341,Z3380⟩,⟨⟨Z665,(R Z5172 u50 50),Z665,Z665⟩,⟨Z1508,Z7347,Z1508,Z1508⟩,Z2646,Z3743⟩,⟨⟨(R (R Z907 u20 20) u50 50),(R Z5872 u60 60),(R (R Z907 u20 20) u50 50),(R (R Z907 u20 20) u50 50)⟩,⟨(R Z1655 u80 80),(R Z7697 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2935 121),(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z6678,Z1140,Z1140⟩,(R u108 (R u74 Z2159 74) 108),Z3239⟩,⟨⟨(R u74 Z486 74),(R Z4847 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1381 91),(R Z6998 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2389,Z3472⟩,⟨⟨(R u74 Z703 74),(R (R Z5321 u20 20) u50 50),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1533,(R Z7502 u98 98),Z1533,Z1533⟩,Z2784,Z3833⟩,⟨⟨Z931,(R Z6062 u98 98),Z931,Z931⟩,⟨(R Z1815 u100 100),(R Z7754 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2978 121),Z4210⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4751 u8 8),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z6831 u104 104),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R u108 Z2252 108),(R u56 Z3273 56)⟩,⟨⟨(R u27 Z531 27),(R (R Z4901 u8 8) u60 60),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R (R Z7085 u71 71) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2435,Z3550⟩,⟨⟨Z739,Z5441,Z739,Z739⟩,⟨Z1552,(R Z7544 u104 104),Z1552,Z1552⟩,Z2843,(R Z3978 u8 8)⟩,⟨⟨Z1018,(R Z6150 u71 71),Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R Z7807 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z3118 57),(R (R Z4292 u20 20) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,Z6498,Z1095,Z1095⟩,(R (R Z1957 u98 98) u104 104),Z3184⟩,⟨⟨Z288,(R (R Z4778 u8 8) u50 50),Z288,Z288⟩,⟨Z1244,(R Z6922 u98 98),Z1244,Z1244⟩,(R u37 Z2296 37),(R Z3315 u120 120)⟩,⟨⟨Z621,(R Z5097 u51 51),Z621,Z621⟩,⟨(R Z1495 u85 85),(R (R Z7151 u71 71) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2585,Z3661⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5741 u50 50),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1622 16),(R Z7664 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u56 Z2874 56),(R (R Z4032 u8 8) u51 51)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4612 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,(R Z6572 u104 104),Z1112,Z1112⟩,(R u121 Z2102 121),Z3204⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R (R Z4807 u8 8) u50 50),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u74 Z1345 74),Z6980,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2351 u38 38),Z3386⟩,⟨⟨Z671,(R (R Z5184 u51 51) u60 60),Z671,Z671⟩,⟨Z1512,(R Z7356 u98 98),Z1512,Z1512⟩,(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨⟨Z911,Z5982,Z911,Z911⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7710 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2942 121),Z4146⟩⟩,⟨⟨⟨Z88,(R (R Z4684 u50 50) u60 60),Z88,Z88⟩,⟨(R Z1144 u85 85),Z6765,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2194 u44 44),Z3247⟩,⟨⟨(R u74 Z496 74),(R Z4869 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1385 91),Z7007,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2406,Z3489⟩,⟨⟨Z707,(R (R Z5360 u20 20) u60 60),Z707,Z707⟩,⟨Z1539,(R Z7514 u104 104),Z1539,Z1539⟩,Z2799,Z3861⟩,⟨⟨Z935,Z6078,Z935,Z935⟩,⟨(R u36 Z1822 36),(R Z7762 u98 98),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2982 121),Z4228⟩⟩,⟨⟨⟨Z181,(R Z4755 u8 8),Z181,Z181⟩,⟨(R Z1199 u71 71),(R Z6845 u98 98),(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R u108 Z2259 108),Z3280⟩,⟨⟨(R u91 Z548 91),Z5061,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R Z7113 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u16 Z2445 16),Z3575⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5481,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u27 Z1560 27),(R Z7633 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2855 u120 120),(R Z3984 u8 8)⟩,⟨⟨Z1029,(R Z6254 u98 98),Z1029,Z1029⟩,⟨(R u101 Z1891 101),(R Z7815 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3137 121),(R Z4306 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4492 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1099 21),(R Z6504 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u37 Z1969 37),Z3192⟩,⟨⟨Z296,(R (R Z4784 u8 8) u20 20),Z296,Z296⟩,⟨(R Z1253 u120 120),Z6929,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u101 Z2311 101),Z3339⟩,⟨⟨(R Z640 u5 5),Z5116,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1500,(R Z7333 u98 98),Z1500,Z1500⟩,(R Z2592 u98 98),Z3670⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5805 u50 50),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1636,Z7677,Z1636,Z1636⟩,(R u56 (R u52 Z2878 52) 56),(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4626 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1132,(R Z6610 u104 104),Z1132,Z1132⟩,Z2117,Z3209⟩,⟨⟨(R u1 Z417 1),(R Z4824 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u74 Z1352 74),(R Z6984 u104 104),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2376,Z3441⟩,⟨⟨Z679,Z5214,Z679,Z679⟩,⟨Z1517,(R Z7362 u104 104),Z1517,Z1517⟩,(R u101 Z2732 101),Z3763⟩,⟨⟨Z920,(R Z5998 u104 104),Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7738 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2952 57),(R Z4168 u50 50)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4692 u50 50),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1151 21),Z6795,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2201 108),Z3258⟩,⟨⟨(R u74 Z504 74),(R Z4882 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1390 91),(R Z7014 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2418,Z3519⟩,⟨⟨Z717,(R (R (R Z5405 u20 20) u50 50) u60 60),Z717,Z717⟩,⟨Z1543,(R Z7525 u98 98),Z1543,Z1543⟩,(R Z2803 u120 120),Z3874⟩,⟨⟨(R u91 Z971 91),(R (R Z6130 u71 71) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z7771 u104 104),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u121 (R u91 Z3038 91) 121),Z4246⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4760 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u56 Z1205 56),Z6851,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u108 Z2268 108),Z3294⟩,⟨⟨(R u91 Z557 91),Z5072,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z7123 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2462 108),Z3596⟩,⟨⟨(R Z776 u71 71),(R Z5556 u60 60),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1584 91),(R Z7643 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 (R u52 Z2860 52) 56),(R Z3994 u8 8)⟩,⟨⟨(R Z1038 u116 116),Z6282,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z1895 101),(R u121 Z3144 121),(R Z4346 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4530 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1103 21),(R Z6536 u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u37 Z1973 37),Z3196⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4792 u8 8) u20 20),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6951 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2320 101),Z3373⟩,⟨⟨Z647,Z5146,Z647,Z647⟩,⟨Z1504,Z7338,Z1504,Z1504⟩,(R Z2641 u116 116),Z3718⟩,⟨⟨Z883,(R Z5845 u51 51),Z883,Z883⟩,⟨Z1647,(R Z7691 u98 98),Z1647,Z1647⟩,(R u121 Z2931 121),Z4094⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4652 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1136,(R Z6626 u104 104),Z1136,Z1136⟩,(R u108 (R u74 Z2147 74) 108),Z3232⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4836 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1377 27),(R Z6992 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2380,Z3447⟩,⟨⟨(R u16 Z686 16),(R Z5241 u50 50),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1527,(R Z7375 u104 104),Z1527,Z1527⟩,Z2753,Z3817⟩,⟨⟨Z926,Z6018,Z926,Z926⟩,⟨Z1811,(R (R Z7743 u98 98) u104 104),Z1811,Z1811⟩,(R u121 Z2974 121),Z4196⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4724 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1162 21),(R Z6819 u98 98),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2211,(R u56 Z3266 56)⟩,⟨⟨(R u74 Z509 74),(R Z4888 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1394,(R Z7056 u71 71),Z1394,Z1394⟩,Z2431,Z3525⟩,⟨⟨(R u16 Z726 16),(R (R Z5416 u20 20) u60 60),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1547,(R Z7531 u104 104),Z1547,Z1547⟩,(R u56 Z2808 56),Z3881⟩,⟨⟨(R u91 Z980 91),(R (R Z6138 u71 71) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z7782,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u108 Z3094 108),(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4766 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1229,(R Z6860 u104 104),Z1229,Z1229⟩,(R u108 (R Z2273 u100 100) 108),Z3302⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z5082 u20 20) u50 50),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u21 Z1455 21),(R (R Z7134 u71 71) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R (R Z2485 u80 80) u104 104),Z3614⟩,⟨⟨(R u16 Z783 16),Z5596,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1591 91),(R Z7649 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 (R u52 Z2864 52) 56),(R Z4006 u8 8)⟩,⟨⟨(R u21 Z1044 21),(R Z6372 u104 104),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1899 101),Z3158,(R Z4398 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4428,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z6462 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z1939 101),Z3178⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4772 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1238,(R (R Z6893 u71 71) u104 104),Z1238,Z1238⟩,(R u37 Z2285 37),(R Z3312 u120 120)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5090,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1483,(R (R Z7147 u71 71) u104 104),Z1483,Z1483⟩,(R u121 Z2532 121),Z3639⟩,⟨⟨(R u16 Z796 16),(R Z5735 u60 60),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1603,Z7655,Z1603,Z1603⟩,(R u56 (R u52 Z2871 52) 56),(R (R Z4026 u8 8) u50 50)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R Z6550 u98 98),Z1108,Z1108⟩,(R u56 (R u36 Z2028 36) 56),Z3201⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z4801 u8 8),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R Z1330 u10 10),(R Z6974 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2342,Z3382⟩,⟨⟨Z666,Z5176,Z666,Z666⟩,⟨Z1509,Z7350,Z1509,Z1509⟩,Z2700,Z3746⟩,⟨⟨(R Z908 u50 50),Z5954,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1656 u80 80),(R Z7706 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z2938 121),(R Z4128 u20 20)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4672,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1141,(R Z6721 u98 98),Z1141,Z1141⟩,(R u74 Z2162 74),Z3241⟩,⟨⟨(R u74 Z488 74),(R Z4852 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1382 91),(R Z6999 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2392,Z3473⟩,⟨⟨(R u74 Z704 74),(R (R Z5322 u20 20) u51 51),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1536,(R Z7504 u104 104),Z1536,Z1536⟩,Z2796,Z3835⟩,⟨⟨Z932,Z6066,Z932,Z932⟩,⟨Z1817,(R Z7756 u98 98),Z1817,Z1817⟩,(R u121 Z2979 121),Z4222⟩⟩,⟨⟨⟨Z172,(R (R Z4752 u8 8) u20 20),Z172,Z172⟩,⟨(R Z1196 u85 85),(R Z6839 u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2253 108),Z3274⟩,⟨⟨(R u91 Z541 91),(R (R Z4902 u8 8) u60 60),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),(R (R Z7087 u71 71) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2438,Z3564⟩,⟨⟨Z763,Z5443,Z763,Z763⟩,⟨(R u27 Z1554 27),(R Z7545 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2850,(R Z3980 u8 8)⟩,⟨⟨Z1021,(R Z6158 u71 71),Z1021,Z1021⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7809 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z3123 57),(R (R Z4296 u20 20) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1096 21),(R Z6501 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z1958,Z3186⟩,⟨⟨Z289,(R (R Z4781 u8 8) u60 60),Z289,Z289⟩,⟨(R Z1249 u120 120),(R Z6924 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u101 Z2304 101),(R Z3316 u120 120)⟩,⟨⟨Z624,Z5100,Z624,Z624⟩,⟨Z1496,(R Z7310 u98 98),Z1496,Z1496⟩,(R (R Z2588 u98 98) u116 116),Z3663⟩,⟨⟨Z830,(R Z5750 u60 60),Z830,Z830⟩,⟨(R u16 Z1626 16),(R Z7665 u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u56 Z2875 56),(R (R Z4038 u8 8) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z6578,Z1113,Z1113⟩,(R u121 Z2106 121),Z3206⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R (R Z4810 u8 8) u60 60),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u74 Z1347 74),Z6981,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R Z2353 u38 38),Z3388⟩,⟨⟨(R u16 Z673 16),(R (R Z5205 u20 20) u60 60),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1513,(R Z7357 u98 98),Z1513,Z1513⟩,(R u37 (R u21 Z2716 21) 37),Z3754⟩,⟨⟨Z913,Z5986,Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7711 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2943 121),Z4148⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4686 u50 50),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u85 85),(R Z6769 u98 98),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u108 Z2197 108),Z3251⟩,⟨⟨(R u74 Z497 74),(R (R Z4870 u8 8) u50 50),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1387 91),(R Z7010 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2408,Z3491⟩,⟨⟨(R u74 Z714 74),(R Z5361 u20 20),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1540,Z7519,Z1540,Z1540⟩,(R Z2800 u120 120),Z3866⟩,⟨⟨(R u91 Z964 91),Z6090,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z7766 u98 98),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4230 u50 50)⟩⟩,⟨⟨⟨Z184,(R Z4756 u8 8),Z184,Z184⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z6846 u98 98),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,(R u108 Z2261 108),(R u56 Z3284 56)⟩,⟨⟨(R u91 Z550 91),Z5065,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z7117 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u16 Z2450 16),Z3579⟩,⟨⟨(R Z773 u80 80),Z5487,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),(R Z7635 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2856 u120 120),(R (R Z3986 u8 8) u20 20)⟩,⟨⟨Z1032,Z6258,Z1032,Z1032⟩,⟨(R u101 Z1892 101),(R Z7816 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3138 121),(R Z4308 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4504 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1100 21),Z6514,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u37 Z1970 37),Z3193⟩,⟨⟨Z297,(R (R Z4785 u8 8) u20 20),Z297,Z297⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6930,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2313 101),Z3341⟩,⟨⟨(R Z642 u5 5),Z5127,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1501,Z7334,Z1501,Z1501⟩,(R (R Z2593 u98 98) u116 116),Z3708⟩,⟨⟨(R u65 Z859 65),(R (R Z5808 u51 51) u60 60),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z7679,Z1641,Z1641⟩,(R u57 Z2915 57),Z4052⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R Z6618 u104 104),Z1133,Z1133⟩,Z2134,Z3210⟩,⟨⟨(R u1 Z424 1),(R Z4826 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u74 Z1353 74),Z6986,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2377,Z3443⟩,⟨⟨Z680,Z5215,Z680,Z680⟩,⟨Z1518,(R Z7371 u104 104),Z1518,Z1518⟩,(R u101 Z2734 101),Z3810⟩,⟨⟨Z922,(R Z6000 u104 104),Z922,Z922⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z7739 u98 98),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,(R u57 Z2953 57),(R Z4180 u60 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4698 u51 51) u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1152 21),(R Z6796 u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2203 108),Z3259⟩,⟨⟨(R u74 Z506 74),(R (R Z4883 u8 8) u50 50),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1391 91),(R Z7015 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2427,Z3521⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5409 u20 20) u51 51) u60 60),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1544,(R Z7526 u98 98),Z1544,Z1544⟩,Z2804,Z3875⟩,⟨⟨(R u91 Z973 91),(R Z6134 u71 71),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1831 36),(R Z7773 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 (R u91 Z3040 91) 121),Z4250⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4761 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u56 Z1210 56),Z6853,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 (R Z2270 u100 100) 108),Z3296⟩,⟨⟨(R u91 Z558 91),(R Z5073 u20 20),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),(R (R (R Z7129 u71 71) u98 98) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2464,Z3598⟩,⟨⟨(R u16 Z778 16),Z5571,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1585 91),(R (R Z7644 u98 98) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2861 56),(R Z3995 u8 8)⟩,⟨⟨(R Z1039 u116 116),Z6358,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 Z1896 101),(R u121 Z3149 121),(R Z4348 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4532 u50 50),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1104 21),(R (R Z6538 u98 98) u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u37 Z1974 37),Z3197⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R Z4793 u8 8) u20 20) u50 50),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6953,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2322 101),Z3375⟩,⟨⟨Z648,(R Z5159 u50 50),Z648,Z648⟩,⟨Z1505,Z7342,Z1505,Z1505⟩,(R Z2642 u116 116),Z3719⟩,⟨⟨(R Z904 u20 20),(R Z5850 u60 60),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1650,(R Z7692 u98 98),Z1650,Z1650⟩,(R u121 Z2932 121),(R Z4098 u50 50)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4662 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R Z6628 u104 104),Z1137,Z1137⟩,(R u74 Z2150 74),Z3233⟩,⟨⟨(R u65 Z443 65),(R Z4838 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),(R (R Z6993 u98 98) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2381,Z3449⟩,⟨⟨(R u16 Z687 16),(R Z5252 u50 50),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1529,(R Z7376 u104 104),Z1529,Z1529⟩,(R u56 Z2755 56),Z3820⟩,⟨⟨Z927,(R Z6030 u71 71),Z927,Z927⟩,⟨(R Z1812 u100 100),(R (R Z7745 u98 98) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z2975 121),Z4198⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4726 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1164 21),(R Z6821 u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2214,Z3267⟩,⟨⟨(R u74 Z510 74),(R (R (R Z4891 u8 8) u50 50) u60 60),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1395 27),(R (R Z7058 u71 71) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2432,Z3545⟩,⟨⟨(R u16 Z727 16),Z5420,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1548,(R Z7540 u104 104),Z1548,Z1548⟩,(R u56 Z2810 56),Z3882⟩,⟨⟨(R u91 Z982 91),(R (R Z6139 u71 71) u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),(R Z7803 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u108 Z3097 108),(R Z4272 u20 20)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4768 u8 8) u20 20),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1230,(R Z6861 u104 104),Z1230,Z1230⟩,(R u108 (R Z2274 u100 100) 108),Z3303⟩,⟨⟨(R u74 Z593 74),(R (R Z5083 u20 20) u51 51),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1467 21),(R (R Z7135 u71 71) u98 98),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u121 Z2516 121),Z3615⟩,⟨⟨(R u16 Z784 16),Z5606,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1592 91),(R Z7650 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u56 (R u52 Z2865 52) 56),(R Z4014 u8 8)⟩,⟨⟨(R u21 Z1046 21),Z6390,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1901 101),Z3172,(R Z4400 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24059 ok24059)
